





















                            let passes = self.all_given(passes, (name.names, span))?;
                            self.group_mut().global_at(g, passes, span)
                        " — here `{m}` is the type; for the `{f}` of the block write `{f}`"
                        (Self::dotted_name(name), self.module_had(&block.table));
                        .map(|hint| Hint::OfPrim { hint })
                        .or_else(|| self.the_nearest_in(exports, head)),
                        constructor: Self::name_spelling(head),
                        false => {
                        hint: known.map(Box::new),
                        let met = (from_outside, self.all_given(passes, (name.names, span))?);
                        let of_is = self.a_data_type_that_lacks(head, f);
                        let s = self.globals.for_the_editor(c);
                        let s = self.globals.for_the_editor(head);
                        looks.file_of(of) == self.file || looks.has_derived(of, which)
                        name: self.named_by(head, &[]),
                        no_such(self, of_is)
                        None => why,
                        of_module: None,
                        Ok((self.group_mut()).constructor_written(vec![c], from_outside, span))
                        Ok(self.group_mut().derived_at(head, which, met, span))
                        part: Self::name_spelling(head),
                        refusal.message.append(covered);
                        self.one_of_two(&name.to_string(), &exports.module, head),
                        self.record(span, s, ResKind::Con);
                        self.record(span, s, ResKind::Def);
                        Some(a_module) => crate::message::Message::of(a_module),
                        span,
                        stood_in: Box::new(self.module_led_to(exports, name, rest)),
                        true => self.group_mut().global_from_outside(g, span),
                        written: Self::dotted_name(name),
                        written: Self::dotted_name(name),
                        |why| why.advise(advice),
                        || Some(crate::matter::Added::OfAWholePath { path }),
                        }
                    && let Some(a_module) = self.a_name_that_is_all_a_modules_path(name, led_to)
                    && let Some(path) = self.of_a_whole_path(m, f)
                    && looks.con_of(item, name) != Some(row.global))
                    && looks.field_of(item, name) != Some(row.global)
                    (refusal.message).append(format!(
                    ));
                    );
                    );
                    .all_of(exports)
                    .any(|s| s == head) =>
                    .asked
                    .find(|(_, e)| e.module == crate::session::AXIOM_MODULE_NAME)
                    .iter()
                    .map(|(q, _)| q);
                    .syntax()
                    // (in words, behind the finding)
                    [row] => row.global,
                    _ => return None,
                    crate::matter::scope::Finding::ConstructorHasNoMembers {
                    Err(None) => {
                    Err(Some(c)) => {
                    false => self.group_mut().global(g, span),
                    Finding::NoSuchNameBehindAModule {
                    if let Some(covered) = self.of_a_covered_library(span, name.names) {
                    known => known,
                    let (m, f) = (crate::names::shown(m), crate::names::shown(f));
                    let (written, module) =
                    let advice = crate::matter::Wording::said_by(&path);
                    let led_to = Some((&*exports.module, rest));
                    let module = Box::new(module);
                    let path = Box::new(path);
                    let s = self.globals.for_the_editor(g);
                    looks.file_of(item) == self.file || looks.has_derived(item, which)
                    match self.a_name_that_is_all_a_modules_path(name, led_to) {
                    module,
                    mounts: self.mounts.clone(),
                    None => (self.of_prim(alias, &exports.module, head))
                    None if begun.iter().any(|it| it.has_part(head)) => Some(Hint::ALaterPart {
                    Ok(match from_outside {
                    Ok(which) => {
                    operator: Self::name_spelling(it).into(),
                    refusal
                    return crate::message::Message::of(a_module);
                    return Ok(Named::Tactic(it));
                    return Ok(Named::Tactic(it));
                    return Ok(Named::Term(self.group_mut().global_from_outside(*g, span)));
                    return self.err(
                    return self.err(span, barred);
                    return self.finds(span, a_module);
                    return self.finds(span, Finding::NameIsAModule { written, module });
                    return self.goes_on_behind_a_member((*g, head), span, name);
                    return self.goes_on_behind_a_member((g, head), span, name);
                    said: crate::message::SaidOfAModule::ByItsName,
                    self.field_refused(g, crate::names::shown(&m), span)?;
                    self.record(span, s, ResKind::Field);
                    self.record(span, site, ResKind::Con);
                    span,
                    true => self.group_mut().global_from_outside(g, span),
                    why,
                    why.adding(
                    || (self.derived_named(of, name)).is_some_and(|which| {
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    })
                    }),
                    },
                "`{name}`: the module `{}` cannot be had here",
                "`{name}`: this term cannot reach its own module by a path. Bring the name in with a `use` line"
                (_, Visible::Global(g)) => *g,
                (OwnerKind::DataType, Behind::Constructor)
                (OwnerKind::DataType, Behind::DerivedName)
                (self.derived_named(item, name)).is_some_and(|which| {
                (self.one_of_two(&name.to_string(), module, next)).into()
                )
                .find_map(|at| Some((at.to_string(), self.held(at)?.err()?.clone())))
                .map_err(|mut refusal: ScopeError| {
                // (the same words whether or not something else in the file has had that table fetched)
                // (The same words whether or not something else in the file has had this table fetched. But where the table has a private item of that name, the author may have meant
                // (Where no open block declares it, the place shares no block with it, and the bare name's node says the same. A `ruleset` takes nothing of
                // its blocks.)
                // the item, and is told how it can be named.)
                _ => return None,
                _ => return None,
                Behind::Constructor => WrittenLikeAMember::AConstructor,
                Behind::DerivedName => WrittenLikeAMember::ADerivedName,
                Behind::Generated
                Behind::Generated => WrittenLikeAMember::Generated,
                Behind::Nothing
                Behind::Nothing => WrittenLikeAMember::NoMember,
                constructor: Self::name_spelling(head),
                crate::names::written(&self.mounts.written(module))
                declarations: cs.len(),
                for site in self.con_sites(&cs) {
                generated(looks.field_of(head, f).is_some()),
                if !hidden
                if f.contains('.') {
                if f.contains('.') {
                if let Some((m, f)) = path
                if let Some(a_module) = self.a_name_that_is_all_a_modules_path(name, None) {
                if let Some(barred) = self.barred_below(exports, rest, name) {
                if let Some(block) = row.filter(|it| it.table.block_in > 0) {
                if let Some(it) = self.tactic_at(*g, to.site, span)? {
                if let Some(it) = self.tactic_at(g, to.site, span)? {
                if passes.is_empty() && self.is_meant_from_outside(*g) && kind != ResKind::Ruleset {
                if self
                if self.sees_one_of_two(exports, head) {
                if this.is_bare_in_its_block(m, f) {
                item: s.item(g, crate::names::shown(head).into_owned()),
                let (to, kind) = (self.globals.for_the_editor(*g), self.global_res_kind(*g));
                let (to, kind) = (self.globals.for_the_editor(g), self.global_res_kind(g));
                let alias = (self.frames.qualifiers().into_iter())
                let begun = &self.qualified.0[self.qualified.1..];
                let below = format!("{}.{run}", exports.module);
                let con = || self.globals.looks().con_of(head, f);
                let cs = cs.to_vec();
                let hidden = self.asked.hides(exports, head);
                let known = match self.why_it_is_left_out(exports, head, span) {
                let led_to = Some((&*exports.module, rest));
                let member = self.dotted_member(of, head, f, span, name);
                let mut why = why;
                let n = match in_an_open_block && self.globals.get(g).kind != GlobalKind::Set {
                let named = self.group_mut().constructor_written(cs, outside, span);
                let not_had = crate::message::NotHad {
                let of = (*g, outside, passes);
                let of = (g, in_an_open_block, Passes::default());
                let outside = cs.iter().any(|c| self.is_meant_from_outside(*c));
                let outside = passes.is_empty() && self.is_meant_from_outside(*g);
                let passes = if wanted { passes } else { Passes::default() };
                let passes = self.all_given(passes, (name.names, span))?;
                let path = (name.names.rsplit_once('.')).filter(|_| self.mentioned.is_some());
                let row = self.asked.module_named(exports, &Unmarked::of(rest));
                let wanted = !(self.pattern_mode && exports.wants_its_terms());
                match self.asked.named(&exports, rest.rsplit_once('.')?.0)[..] {
                match self.derived_named(head, f).ok_or_else(con) {
                member: Box::new(Self::name_spelling(f)),
                module: Box::new(s.module_had(exports)),
                None => no_such(self, OwnerOfMembers::Record),
                None => NotDeclaredSoFar::NothingAbove,
                None => {
                of: Box::new(s.item(head, crate::names::shown(m).into_owned())),
                of_is,
                of_module: Some(Box::new(s.module_led_to(exports, name, rest))),
                Ok(Named::Term(named))
                Ok(Named::Term(self.group_mut().global_at(*g, passes, span)))
                OwnerKind::Record,
                refusal
                return member.map(Named::Term);
                return Ok(Named::Term(n));
                return self.finds_cold(span, |_| {
                self.dotted_member(of, head, f, span, name).map(Named::Term)
                self.err(span, self.syntax_is_no_term(head, &exports.module))
                self.fields_or_constructors(item).contains(name)
                self.fields_or_constructors(of).contains(name)
                self.finds(
                self.names_the_item(g, span);
                self.names_the_item(g, span);
                self.record(span, to, kind);
                self.record(span, to, kind);
                Self::barred(name, not_had)
                Some((run, self.held(&below)?.err()?))
                Some(barred) => barred,
                Some(g) => {
                Some(it) => NotDeclaredSoFar::PartOf {
                Some(Visible::Global(g)) => g,
                unreachable!("the module declares items alone")
                why
                written: Self::dotted_name(name),
                written: Self::dotted_name(name),
                written: Self::dotted_name(name),
                written: Self::dotted_name(name),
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
                })
                }) || (self.fields_or_constructors(item).contains(name)
                });
                },
                };
                };
                };
            ([], _) => {
            ([], None)
            ([g], None) if !is_con(g) => {
            ([g], Some(f)) if !is_con(g) => {
            (_, Some(_)) => self.finds_cold(span, |s| Finding::ConstructorHasNoMembers {
            (_, Some(_)) => {
            (c, None) => con_named(c).map(crate::ast::Derived::Ap),
            (c, Some(n)) => con_named(c).map(|g| crate::ast::Derived::Tail(g, n)),
            (cs, None) => self.finds_cold(span, |s| Finding::AmbiguousInAModule {
            (cs, None) if cs.iter().all(is_con) => {
            (home, self.module_name.as_deref()),
            (rest.match_indices('.').map(|(cut, _)| &rest[..cut])).find_map(|run| {
            (rows.iter().map(|g| bare(looks.get(*g).name).to_string())).collect();
            (self.asked.named(table, name).iter()).any(|row| self.covers(item, row))
            (Some(home), Some(here)) if ModuleExports::seen_whole_from(home, here)
            (Visible::Cons(cs), None) => cs,
            (Visible::Global(c), None) => vec![c],
            (Visible::Global(g), None) if !is_con(self, g) => {
            (Visible::Global(g), Some(f)) if !is_con(self, g) => {
            (Visible::Where(_) | Visible::Ambiguous(_) | Visible::Opened(_), None) => {
            )
            )
            ),
            ..
            .into(),
            .into(),
            .map_err(|mut refusal: ScopeError| {
            // (behind the whole path of the file's own module)
            _ => (self.fields_or_constructors(item).sorted().cloned()).collect(),
            _ => false,
            _ => false,
            _ => looks.cons_of(of),
            _ => match operators().find(has_the_part) {
            _ => match self.lookup_frames(m) {
            _ => no_such(self, OwnerOfMembers::SomethingElse),
            _ => None,
            _ => return None,
            _ if brought => NotDeclaredSoFar::BroughtIn,
            _ if name.rooted => return None,
            after,
            after,
            atoms::atoms(it).next() == Some(head) && self.frames.of_the_module(it).is_some()
            bars: Box::new(bars),
            Begins::Modules(exports, rest) => match self.barred_below(&exports, rest, name) {
            Begins::Modules(exports, rest) => {
            Begins::NotHad(module, rest) => self.not_had(&module, rest, name),
            Begins::Nothing => {
            Begins::Nothing if name.rooted => self.no_path_behind_package(name),
            Begins::Own(rest) => match self.frames.of_the_module(rest.rsplit_once('.')?.0)? {
            Begins::Type(..) | Begins::Own(_) => why,
            ByTheTree::Barred(why) => Some((format!("{module}.{next}"), why)),
            c,
            crate::matter::scope::Finding::PathGoesOnBehindAMember {
            field: s.item(field, f.to_string()),
            GlobalKind::Def => no_such(self, OwnerOfMembers::Definition),
            GlobalKind::Def | GlobalKind::Bundle => Vec::new(),
            GlobalKind::Record => (
            GlobalKind::Record => looks.fields_of(of),
            GlobalKind::Record => match self.globals.looks().field_of(head, f) {
            GlobalKind::Record => self.fields_or_constructors(of).contains(name),
            GlobalKind::Record => {
            GlobalKind::Sort => (OwnerKind::DataType, Behind::Nothing),
            GlobalKind::Sort => {
            GlobalKind::Sort => {
            GlobalKind::Sort => {
            GlobalKind::Sort if looks.con_of(head, f).is_some() => {
            GlobalKind::Sort if self.derived_named(head, f).is_some() => {
            if found {
            it_is: match what {
            item: head,
            kind,
            let constructors = self.fields_or_constructors(item);
            let name_of = |c| bare(looks.get(c).name).to_string();
            let tok = crate::names::NameRef::of_name_tok(tok);
            looks.again(of, rows);
            members.push(which.written(name_of, |name| constructors.contains(name)));
            module: format!("{}.{run}", exports.module),
            module: home.map(|home| Box::new(s.module_by_its_name(home))),
            mounts: self.mounts.clone(),
            name: Self::dotted_name(name),
            name: Self::dotted_name(name),
            name: Self::dotted_name(name),
            name: Self::name_spelling(head),
            None => (rest, None),
            None => (rest, None),
            None => format!(
            None if self.module_name.as_deref() == Some(module) => format!(
            None if self.stopped_at_one_of_two.get() => {
            of: Box::new(self.owner(&of)),
            public: false,
            record: Box::new(s.item(of, record.to_string())),
            record: of,
            return Arc::clone(names);
            return crate::message::Message::of(a_module);
            return None;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok((in_an_open_block, found.clone()));
            return Ok(Named::Term(self.group_mut().sibling(tok, span)));
            said: crate::message::SaidOfAModule::ByItsName,
            self.names_the_item(*c, span);
            self.names_the_item(*g, span);
            self.record(span, self.site(self.span(tok)), kind);
            self.record(span, site, ResKind::Con);
            self.refuse_hidden(head, name.names, span)?;
            Some((module, why)) => {
            Some((r, f)) => (r, Some(f)),
            Some((r, f)) => (r, Some(f)),
            Some(d.parse::<u32>().ok().filter(|n| n.to_string() == d)?),
            Some(it) if !brought || in_the_file(it.frame) => NotDeclaredSoFar::BeingDeclared,
            std::iter::successors(Some(module), |at| Some(at.rsplit_once('.')?.0))
            this.finds_cold(span, |s| crate::matter::scope::Finding::NoSuchMember {
            why,
            why: why.clone(),
            written,
            written: Self::dotted_name(name),
            {
            |s: &Self, g: GlobalId| matches!(s.globals.get(g).kind, GlobalKind::Con { .. });
            || matches!(self.lookup_blocks(head), Some(Visible::Opened(_)));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            }),
            }),
            })?;
            },
            },
            },
            },
            },
            },
        "below" => Some(crate::ast::Derived::Below),
        "Below" => Some(crate::ast::Derived::BelowTy),
        "diag" => Some(crate::ast::Derived::Diag),
        "discrete_by_fields" => Some(crate::ast::Derived::Discrete),
        "no_confusion" => Some(crate::ast::Derived::NoConfusionFn),
        "NoConfusion" => Some(crate::ast::Derived::NoConfusion),
        "rec_below" => Some(crate::ast::Derived::RecBelow),
        "set_by_fields" => Some(crate::ast::Derived::IsSet),
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (g, head): (GlobalId, &str),
        (head, from_outside, passes): (GlobalId, bool, Passes),
        (self.members_known.borrow_mut()).insert(of, (rows, Arc::clone(&names)));
        ))
        );
        _ => None,
        after: crate::matter::scope::UnfoldWord,
        after: crate::matter::scope::UnfoldWord,
        at: Span,
        bars: crate::message::NotHad,
        crate::message::Message::of(crate::matter::scope::Finding::ModuleBarsAPath {
        else {
        exports: &ModuleExports,
        exports: &ModuleExports,
        f: &str,
        field: GlobalId,
        for c in &constructors {
        for g in &hits {
        for site in self.con_sites(&constructors) {
        for which in looks.all_derived(item) {
        head: &str,
        head: GlobalId,
        if !name.rooted && self.lookup_local(name.names.split('.').next()?).is_some() {
        if below {
        if file == self.file {
        if let (Some((tok, kind)), None) = (self.being_declared_in(exports, head), member) {
        if let Some((in_an_open_block, found)) = self.frames.of_the_module(head) {
        if let Some((rows, names)) = self.members_known.borrow().get(&of) {
        if let Some(a_module) = self.a_name_that_is_all_a_modules_path(name, Some((module, rest))) {
        let (c, d) = word.strip_prefix("tail_")?.rsplit_once('_')?;
        let (e, file) = (self.globals.get(field), self.globals.file_of(field));
        let (head, member) = match rest.split_once('.') {
        let (head, member) = match rest.split_once('.') {
        let (in_an_open_block, found) = self.own_item(head, span, name)?;
        let (kind, what) = match self.globals.get(head).kind {
        let (m, f) = name.names.rsplit_once('.')?;
        let (of, what) = self.member_behind(name)?;
        let (run, why) =
        let above = || {
        let barred = match self.by_the_tree(module, next, false) {
        let below = matches!(
        let brought = self.frames.means(head).is_some_and(|it| !it.own)
        let con_named = |c: &str| self.globals.looks().con_of(head, c);
        let constructors = match (found, member) {
        let f = &*crate::names::before_it_gave_way(written);
        let f = crate::names::label(e.name);
        let finding = crate::matter::scope::Finding::NamedToUnfoldIsNoDefinitionOfItsModule {
        let finding = Finding::NamedToUnfoldIsWrittenLikeAMember {
        let generated = |found: bool| {
        let GlobalKind::Field {
        let has_the_part = |it: &&str| {
        let head = match self.path_begins(name) {
        let hits: Vec<GlobalId> = rows.iter().map(|i| i.global).collect();
        let home = self.module_of_the_file(file);
        let in_the_file = |frame| self.frames.scope_of(frame) == FILE;
        let is_con =
        let is_con = |g: &GlobalId| matches!(self.globals.get(*g).kind, GlobalKind::Con { .. });
        let looks = self.globals.looks();
        let looks = self.globals.looks();
        let looks = self.globals.looks();
        let looks = self.globals.looks();
        let looks = self.globals.looks();
        let mut members: Vec<String> = match looks.get(item).kind {
        let n = (self.group_mut()).constructor_written(constructors, in_an_open_block, span);
        let name = row.spelling.as_str();
        let names = Arc::new(names);
        let names: TextSet<String> =
        let next = next.characters();
        let next = next.first();
        let next = Unmarked::of(rest);
        let no_such = |this: &Self, of_is| {
        let not_had = crate::message::NotHad {
        let operators = || ops.with_part(head).into_iter().map(|op| ops.name(op));
        let ops = self.ops_at(usize::MAX);
        let owner = OwnerBehind {
        let passes = (rows.first()).map_or(Passes::default(), |row| exports.passes(row));
        let rows = match looks.get(of).kind {
        let rows = self.asked.named(exports, head);
        let which = derived_for_all(f).or_else(|| match derived_for_one(f)? {
        let why = match self.lookup_pending(head) {
        let why = why.into();
        let written = Dotted { names: m, ..name };
        m: &str,
        match (hits.as_slice(), member) {
        match (self.asked).for_what_only_a_refusal_tells(|| self.path_begins(name)) {
        match barred.or_else(above) {
        match looks.get(item).kind {
        match looks.get(of).kind {
        match self.globals.get(head).kind {
        members
        members.dedup();
        members.retain(|name| {
        members.sort();
        module: &str,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        name: Dotted<'_>,
        names
        Ok(Named::Term(n))
        record: impl std::fmt::Display,
        rest: &str,
        rest: &str,
        rest: &str,
        rest: &str,
        ScopeError::of(Span::default(), finding).message
        self.finds_cold(at, |s| crate::matter::scope::Finding::PrivateField {
        self.finds_cold(span, |_| Finding::OwnPathNamesNothingDeclared {
        self.finds_cold(span, |s| {
        Some((
        Some((owner, what))
        Some(ScopeError::of(Span::default(), finding).message)
        Some(Self::barred(name, not_had))
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        use crate::matter::scope::OwnerKind;
        use crate::matter::scope::OwnerOfMembers;
        use crate::matter::scope::{Finding, Hint};
        use crate::matter::scope::{Finding, NotDeclaredSoFar};
        use crate::matter::scope::{Finding, WrittenLikeAMember};
        use fixity::Operators;
        which.filter(|_| crate::names::given_way(f, |c| con_named(c).is_some()) == written)
        why: impl Into<crate::message::Message>,
        written: &str,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = e.kind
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
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    (word.strip_prefix("ap_").map(|c| (c, None))).or_else(tail)
    ) -> crate::message::Message {
    ) -> crate::message::Message {
    ) -> crate::message::Message {
    ) -> crate::message::Message {
    ) -> Option<crate::ast::Derived> {
    ) -> Option<crate::message::Message> {
    ) -> Option<crate::message::Message> {
    ) -> SResult<()> {
    ) -> SResult<(bool, Visible)> {
    ) -> SResult<Named> {
    ) -> SResult<Named> {
    ) -> SResult<Node> {
    ) -> SResult<T> {
    /// `f` (all constructors of that spelling together), or `R.f` for a member of an exported record or sort.
    /// `head` being the record or sort, however it was reached (this file, an import, a module
    /// `name` may be a path that a module bars, that finds no module or that is all a module's, what a term is told of such a path, in place of `why` or as advice behind it. A term that a
    /// `R.f` for a record `R` (its projection function `f`)
    /// `why`, the refusal of the dotted `name` on a line that wants a thing of one kind (`unfolding`, `unfold … in`, `open`, for its record and for its value) and finds none by it; or, if
    /// `Y.NoConfusion`, `Y.no_confusion`, `Y.diag`, `Y.ap_c`, `Y.tail_c_d`, `Y.Below`, `Y.below`,
    /// `Y.rec_below`, `Y.set_by_fields`, `Y.discrete_by_fields`; or its constructor `d`) —
    /// a member covers the module's name, and what the item does not have covers nothing.
    /// before the last dot of `name` names a record or a data type here: what that is ([`OwnerBehind`]), and
    /// both roads. Under the name of another constructor of the type, `pub use c.D.{T.a as b}`, it is covered like anything else.
    /// could not fetch, or that this file may not name. `rest`: what is left of `name` after the names that lead to `exports`.
    /// definition that antt has derived for the type. It is asked where a module shares the item's spelling:
    /// For the words of a refusal at a place that reads no member (after `unfolding` and `unfold`, the value of an `open`). If what stands
    /// front end hands over gets no such advice: nothing is fetched for one.
    /// marked `pub`, and this module is neither the record's nor below it. (A record's module is known by what the
    /// or `Y.d` for a data sort `Y` (a definition derived for it, §6.7:
    /// own path.
    /// path). `from_outside`: it was reached by the whole path of the file's own module, and a `module _` block that is still open declares it, so a
    /// projection function or a derived definition is meant as other modules see it. `m` and `name` are for messages.
    /// question ([`Looks::has_derived`]), which can be asked only of another module's type. None is named like a constructor of the type ([`crate::names::given_way`]).
    /// record the table is asked for each member's name, and for nothing else: the type's own row says which members it has. A definition has none.
    /// Refuses, at `at`, the field `field` of the record written `record` if this text cannot name it: the field is not
    /// row denotes: then `Q.x` is the member, and the module's `x` is covered. A data type's constructor under its own name is one thing by
    /// session says of its file, [`Self::with_homes`], or else by a line of this file that names the module. Where neither
    /// session's table, and `List.map` is asked for as often as it is written. Each call leaves the same marks: `of` and its members.
    /// so far, meant as other modules see it, or `R.f` for a member of such a record or data type. A private item too: the place is inside its module.
    /// spelled like it; and whether a `module _` block that is still open declares it ([`Frames::of_the_module`]). Or why there is none.
    /// tells, the field is refused.)
    /// the child of the next name, by the tree. Else the loader's reason for `module`, or for a module above it, where the walk came there through a row and the file cannot write the module's
    /// The item that the file's own module has declared so far under `head`, the first name behind the module's whole path in `name`, whatever nearer name is
    /// The message of the dotted `name` after `unfolding` or `unfold` (`after`), which leads into a module that has no definition under it.
    /// The names of the fields of the record `of`, or of the constructors of the data type `of`. They are gathered once: to find one takes a walk of the
    /// The names of the module whose table is `table` that a member of `item` covers where the two share a spelling ([`Self::covers`]), sorted. Of a data type or a
    /// The refusal of `name`, which has two names or more behind the item `g`, spelled `head`.
    /// The refusal of the dotted `name` if a module below that of `exports` stands in its way: one that the loader looked for because the text holds this path, and
    /// The refusal of the dotted `name`, whose walk stopped at the module `module` with `rest` left ([`Begins::NotHad`]). That `name` is all a module's path, if it is. Else why the file may not name
    /// The refusal of the dotted `name`: the module in `bars` stands in its way.
    /// what `name` is of it. `None` under a variable spelled like the first segment: in a term a member behind it is refused there too.
    /// What remains of a module path after its qualifier, and after the names that denote modules ([`Self::module_path`]): an export
    /// What remains of the whole path of the file's own module after the module's names: an item `f` that the module has declared
    /// What the dotted `name` is told after `unfolding` or `unfold` (`after`) if it is written like a member ([`Self::member_behind`]).
    /// Whether `item` has a member that is spelled like `row`, a row of the table of a module that shares the item's spelling, and is another thing than what the
    /// Whether `of`, another module's item, has a member `name`: a record's field, whether or not this file may name it; a data type's constructor, or a
    /// Which derived definition `f` names behind the name of the data sort `head` (§6.7), going by the name alone: whether the type has it is another
    fn barred_below(
    fn goes_on_behind_a_member<T>(
    let tail = || {
    match word {
    pub(super) fn barred(
    pub(super) fn covered_by(&self, item: GlobalId, table: &ModuleExports) -> Vec<String> {
    pub(super) fn covers(&self, item: GlobalId, row: &Import) -> bool {
    pub(super) fn derived_named(
    pub(super) fn dotted_member(
    pub(super) fn field_refused(
    pub(super) fn fields_or_constructors(&self, of: GlobalId) -> Arc<TextSet<String>> {
    pub(super) fn has_member(&self, of: GlobalId, name: &str) -> bool {
    pub(super) fn is_no_definition_of_its_module(
    pub(super) fn member_behind<'n>(&self, name: Dotted<'n>) -> Option<(OwnerBehind<'n>, Behind)> {
    pub(super) fn member_is_not_unfolded(
    pub(super) fn module_member(
    pub(super) fn not_had(
    pub(super) fn or_what_is_in_the_way(
    pub(super) fn own_item(
    pub(super) fn own_member(
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The members of a type, of a definition or of a module, behind a dot.
/// Of `ap_c` and `tail_c_d`: `c`, which may itself hold a `_`, and `d`, in canonical decimal only (`+0` and `00` are not spellings of it).
/// The derived definition that `word` names behind any data type's name.
impl<'a, 't> Scoper<'a, 't> {
pub(super) fn derived_for_all(word: &str) -> Option<crate::ast::Derived> {
pub(super) fn derived_for_one(word: &str) -> Option<(&str, Option<u32>)> {
use antt_text::names::bare;
use super::*;
}
}
}
