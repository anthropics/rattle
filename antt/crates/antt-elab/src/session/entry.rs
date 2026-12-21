






























































































































































































































































                                    "a call of the tactic `{}` gives its option number {which}, counted from 0; the tactic has {} option(s), and a call gives each at most once",
                                    crate::names::shown(&row.name),
                                    declared.options.len()
                                    self.labeled(labels, parts)?;
                                "`{}` is called as a tactic (`Group::tactic`), but it is not one",
                                "a call of the tactic `{}` names its shape number {shape}, counted from 0, and has {} argument(s); the tactic has {} shape(s), and a call has one argument for each place of its shape that is no word",
                                "an `open` brings the name `{}` twice",
                                "an `open` brings the name `{}` twice",
                                "constructor `{}` is declared twice in this data type",
                                "record `{}` has no field `{}`, which an `open` lists",
                                && e.name == name
                                ),
                                args.len(),
                                at,
                                at,
                                crate::names::label(field)
                                crate::names::shown(&opened.name),
                                crate::names::shown(&row.name)
                                crate::names::shown(&row.name),
                                crate::names::shown(name)
                                crate::names::shown(self.tk.text(*t))
                                crate::names::shown(self.tk.text(n.name))
                                fixity,
                                format_args!(
                                format_args!("`{}` is mentioned as a `where`-function in one clause, by the `NameRef` that declares it in another", crate::names::shown(self.tk.text(t))),
                                if let Some(labels) = labels {
                                index: k as u32,
                                let how = "a field of a record type with no name is no named, explicit binder with a type of its own";
                                opened: r.opened(k),
                                public: r.field_public.get(k).copied().unwrap_or(true),
                                record,
                                return Err(self.bad(at, how));
                                self.label(field.tok, "an implicit argument's name")?;
                                self.label(t.tok, "a named argument's name")?;
                                self.labeled(labels, ps)?;
                                self.tok(*name)?;
                                self.tuple_pats(parts)?;
                                self.tuple_pats(ps)?;
                                shapes.len()
                                todo.push(p);
                                }
                            "`{}` and `{}` stand in one candidate set and are both constructors of `{}`; a candidate set holds at most one constructor of a data type",
                            "`{}` heads a pattern and is not marked `pattern`",
                            "`{}` is given as the data type of a derived definition (`Group::derived`), and is not a data type",
                            "`{}` is named as the record type of an `open`, and is not a record type",
                            "`{}` is used as a `where`-function here, by a `NameRef` that declares no `where`-function in scope at this point (a `where`-function sees those before it in its block, and names itself by `Group::sibling`)",
                            "`{}` stands twice in one candidate set",
                            "a `mutual` block has a member that is neither a function nor a data declaration",
                            "a derived definition of `{}` is named for `{}`, which is not one of its constructors",
                            "it uses level parameter number {k}, counting from 0, and declares only {nlevels}"
                            "record `{}` has {} fields, and its list of the fields' fixities has {} (one entry per field is expected)",
                            "record `{}` has {} fields, and its list of which are public has {} (one entry per field is expected)",
                            "record `{}`: each field has one binder, and one entry for its `open` line, which is public only if the field is, and has one entry for a fixity with each name",
                            && it.names.first().is_some_and(|first| first.canonical() == q)
                            && matches!(it.means, Lent::Refused(_))
                            (d.cons.iter().flat_map(|c| c.names.iter())).map(|t| (*t, con, None)),
                            (self.table.entries.len() + rows.len() - 1) as u32,
                            ));
                            ));
                            ),
                            ),
                            ),
                            ),
                            ),
                            ),
                            *one == b.item && !crate::print::has_a_form_for(rest, filled)
                            ..of_form(LeafForm::Module)
                            _ = best.insert(b.item, (Arc::clone(&module), rest, b.fixity, b.unfold))
                            ArgPat::Explicit(p) => todo.push(p),
                            ArgPat::Named(t, p) => {
                            at,
                            at,
                            at,
                            clippy::disallowed_fields,
                            crate::matter::scope::Finding::ScopeOpensWhatNoOpenHasShown,
                            crate::names::shown(&con.name)
                            crate::names::shown(&of.name)
                            crate::names::shown(&of.name),
                            crate::names::shown(&opened.name)
                            crate::names::shown(&row.name)
                            crate::names::shown(&row.name)
                            crate::names::shown(&row.name),
                            crate::names::shown(&self.global(sort, at)?.name)
                            crate::names::shown(first),
                            crate::names::shown(self.tk.text(*t))
                            crate::names::shown(self.tk.text(r.name)),
                            crate::names::shown(self.tk.text(r.name)),
                            crate::names::shown(self.tk.text(r.name)),
                            format_args!(
                            format_args!(
                            format_args!(
                            format_args!(
                            format_args!(
                            format_args!(
                            format_args!("`{}` is a `where`-function, and is not in scope in the signature of the function under whose clause it stands", crate::names::shown(self.tk.text(t))),
                            kind: Default::default(),
                            l.public && !field || l.fixities.len() != l.names.len()
                            LamBinder::Annotated { labels, parts, .. } => {
                            LamBinder::Implicit { field, name } => {
                            LamBinder::Name(t) | LamBinder::Anon(t) => self.tok(*t)?,
                            LamBinder::Record(labels, ps) => {
                            LamBinder::Tuple(ps) => self.tuple_pats(ps)?,
                            LamBinder::Typed { name, .. } => self.tok(*name)?,
                            let fixity = r.field_fixities.get(k).copied().flatten();
                            let kind = GlobalKind::Field {
                            matches!(e.kind, GlobalKind::Field { record: r, .. } if r == *record)
                            message: "this module takes the parameters of another, as with `use a.b ..`, so it can declare nothing (a bug in the plug-in)".into(),
                            None => {
                            place,
                            r.field_fixities.len()
                            r.field_public.len()
                            r.fields.len(),
                            r.fields.len(),
                            reason = "the session of the tests that elaborates nothing, over a table of its own: no cache"
                            return Err(self.bad(
                            return Err(self.bad(
                            rows.push((*f, kind, None));
                            self.span(self.tk.span(t))?;
                            self.tk.span(*t),
                            self.tk.span(n.name),
                            self.tk.span(n.name),
                            self.tk.span(outermost),
                            Some(t) => self.tok(t)?,
                            span: Span::default(),
                            Span::at(0),
                            unfoldable: false,
                            }
                            }
                            }
                            }
                            }
                            };
                        "`{name}`: a module named `{module}.{name}`, or under it, was begun earlier or imported, so a record or a data type `{name}` in module `{module}` would give `{module}.{name}.…` two readings (and colliding kernel names); rename one of them", name = crate::names::shown(&name)
                        "`{}` is a constructor, and is named here the way a definition is; a constructor is named by its candidate set, of one if it is alone (`Group::constructor_ref`, `OpHead::Con`)",
                        "`{}` is a tactic, and is named here the way a definition is; a tactic is no term, and only a call of it is (`Group::tactic`)",
                        "`{}` stands in a constructor's candidate set and is not a constructor",
                        "a `mutual` block holds terms or module parameters itself, outside its members",
                        "a term refers to term number {}, and the group has {n} terms",
                        "bytes {}..{} are not a piece of the source text that starts and ends between characters",
                        "internal error: an import line names module `{}`, which was neither loaded nor refused. This is a bug in antt. Please report this.",
                        "module `{}` is to be filled by a plug-in, and the session has none for it",
                        "ticket {k} is none that the table has given out (`NameTable::place`)"
                        #[expect(
                        && label.instance
                        (!unfold, formless, *whole != *path, length, path)
                        (line.as_ref()).is_some_and(|l| {
                        )
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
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
                        )]
                        ..*open
                        ..ModuleExports::clone(it)
                        .behind((table, most), given.clone(), &[&sought])
                        .filter(|c| (c.0 as usize) < n)
                        .into());
                        .is_some_and(|block| block.is_empty() || block.ends_with('.'))
                        .is_some_and(|row| row.kernel == crate::elab::KernelRef::Unadmitted)
                        .map(|c| (c.0, false)),
                        .pop()?;
                        // (the record's id: the next row)
                        _ => {
                        admit.cx().fault_here(super::FaultAt::Printing, name);
                        at,
                        at,
                        at,
                        at,
                        at,
                        at,
                        at,
                        at.start, at.end
                        c.0
                        checked?;
                        continue;
                        continue;
                        continue;
                        crate::names::shown(&row.name)
                        crate::names::shown(&row.name)
                        crate::names::shown(&row.name)
                        false => at_given(&row.passes),
                        false => path.into_owned(),
                        for (k, (f, _)) in r.fields.iter().enumerate() {
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        format_args!(
                        given.push(tk.text(label.tok));
                        head_parts.iter().try_for_each(|p| self.span(*p))?;
                        held = printing.group(&rows, group, minted, (name, refused, said), how);
                        i.module
                        if !seen.contains(&t) {
                        if t.ix() < self.tk.tokens().end() as usize {
                        if twice || *which as usize >= declared.options.len() {
                        it.behind.is_none()
                        let (own, around) = (w.declared_names(), self.inside.borrow().len());
                        let checked = self.group(w, &seen);
                        let formless = (alone.iter()).any(|(one, filled)| {
                        let length = (names, rest.chars().count());
                        let names = rest.split('.').count();
                        let path = format!("{module}.{rest}");
                        let plain = b.kind == crate::ast::BinderKind::Explicit && !b.repeats;
                        let r = crate::ast::TmRef(k);
                        let record = crate::ast::GlobalId(
                        let refused = refused.map(|d| d.name.clone()).collect();
                        let refused = reports.iter().filter(|d| d.status.is_rejected());
                        let reports = &self.admit.decls[before..];
                        let twice = options[..k].iter().any(|(earlier, _)| earlier == which);
                        let under = Some(scoped.blocks());
                        let under = Some(scoped.blocks());
                        let was = self.in_a_where_block.replace(true);
                        match b {
                        match b.name.filter(|_| plain && labels.len() == bs.len()) {
                        match p {
                        next[nth] = How::Prefix;
                        of_form(LeafForm::Item),
                        return Err(bad);
                        return Err(ScopeError {
                        return Err(ScopeError::of(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(
                        return Err(self.bad(ast.span(r), "a term is part of itself"));
                        return Err(self.bad(at, "an operator's head is a hole with contents"));
                        return Err(self.bad(c.span, "a function has too many clauses"));
                        return Some(looked);
                        rows.extend(
                        rows.extend(super::declared_of(g));
                        rows.push((d.name, GlobalKind::Sort, None));
                        rows.push((r.name, GlobalKind::Record, None));
                        seen.extend(own);
                        self.global(*g, *at)?;
                        self.in_a_where_block.set(was);
                        self.inside.borrow_mut().extend(&own);
                        self.inside.borrow_mut().truncate(around);
                        self.label(*field, "a field's name in the list of an `open`")?;
                        self.label(*label, "a name in the list of an `open`")?;
                        self.labeled(labels, ps)?;
                        self.noted = noted;
                        self.noted.retain(|p| !of_telescopes.contains(p));
                        self.pat_head(&c.con, c.con_span)?;
                        self.pats(&c.pats)?;
                        self.pats(pats)?;
                        self.print(tk, scoped, &admitted.0, refused)
                        self.print_leaves_out(tk, &admitted.0, "it is malformed", under)
                        self.print_leaves_out(tk, &admitted.0, crate::print::OUT_OF_STACK, under)
                        self.span(*at)?;
                        self.span(c.con_span)?;
                        self.tk.span(first.name),
                        self.tk.span(r.name),
                        self.tk.span(r.name),
                        self.tk.span(r.name),
                        self.tuple_pats(ps)?;
                        Some((m, r, _, u)) if rank(m, r, *u) <= rank(&module, &rest, b.unfold) => {}
                        Span::at(0),
                        taken_at,
                        text.name
                        todo.push((*a, Vec::new()));
                        true => format!("{}{path}", crate::print::BEHIND_PACKAGE),
                        true => given.clone(),
                        UseLine {
                        using: open.using.iter().filter(free).cloned().collect(),
                        whole.push(said);
                        || !(b.passes.is_empty() || last && takes_nothing(&b.item))
                        || (self.table.from(*record)).any(|(_, e)| {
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
                        });
                        },
                     This is a bug in that front end, not in this file."
                    "`{}` is a `where`-function, and is mentioned as a sibling outside its own clauses; there it is mentioned by `Group::where_ref`, where it is in scope",
                    "`{}` is a field of the record that the group declares, and is mentioned as a sibling; in the types of the later fields it is a variable (`Group::local`)",
                    "`{}` is used as one of this group's own declarations, by a `NameRef` that declares nothing in the group; mention a member by the very `NameRef` that declares it",
                    "`{}`, a name generated for a binder, declares a function: generate one to declare by (`NameTable::generated`)",
                    "a fault in antt, not in your text: a module was opened, and its table is missing; please report this"
                    "antt's scope checker produced a malformed declaration ({what})"
                    "internal error: module `{}` was stated as an import and was neither loaded nor refused. This is a bug in antt. Please report this.",
                    "it cites `{}`, which is declared in no module that this module's plug-in stated as an import",
                    "it mentions a variable from outside this use of the syntax, the one {x}"
                    "it refers to global number {}, and the session has only {}",
                    "it refers to term number {}, and the group has {} terms",
                    "it uses name number {}, and the name table that came with it has only {} names",
                    "the `mod _` blocks around it declare {of_modules} level parameter(s) in all, and the group lists {} level name(s), its own and theirs together",
                    "the bound on level parameter number {k}, counting from 0, comes out of order, holds a blank, names no earlier parameter, or is too large"
                    "the front end that read this file handed antt a malformed declaration ({what}). \
                    "the generated name `{}` stands as {role}, which must be a written or a given name; a generated name can only name an explicit binder or declare a function or a `where`-function",
                    "the group of a `ruleset` or an `open` lists more level names than its `mod _` blocks declare; neither can have level parameters of its own",
                    "the name at {} of this text binds both an instance (in `⦃ ⦄` or by `let instance`) and an ordinary variable; give the ordinary one a name of its own: from another place, by `Var::given` or by `Var::generated` (a plug-in: `Scope::given_var`)",
                    && !(row.name == crate::scope::PARAMETERS && takes))
                    && !met.contains(&at)
                    && (last || its_block || row.table.taken_at.is_empty());
                    && is_new(&row.table, &mut seen, &mut blocks)
                    && l.nth.is_some_and(|nth| tried[nth] < 2)
                    && lacking.iter().any(on_the_way)
                    && met.len() < most
                    && table.item_beside(row).is_none()
                    &any,
                    &below,
                    &below,
                    &err,
                    &mut self.admit,
                    &mut self.scope_globals,
                    &|_, _| (),
                    &|_, _| (),
                    &|_, _| true,
                    &|_, _| true,
                    &|g| looked_for.contains(&g),
                    (&declared, group.scoped().sealing.marks()),
                    (&module, None),
                    (_, Kind::SomethingElse) => next[nth] = How::LeftOut,
                    (fs.iter()).try_for_each(|(t, _)| self.label(*t, "a field's name"))?
                    (How::Again | How::Prefix, _) => {}
                    (How::Written, _) => next[nth] = How::Refused(l.how.clone()),
                    (it.item, it.passes, format!("{name}.{}", it.path), None)
                    (it.item, it.path, name)
                    (it.strip_suffix(crate::scope::PARAMETERS))
                    (kids.iter())
                    (labels.iter()).try_for_each(|t| self.label(*t, "a field's name"))?;
                    (line, through)
                    (named.entry(word.to_string()).or_default()).push(blocks.clone());
                    (None, Some((false, true))) => vec![of_form(LeafForm::Item)],
                    (None, Some((true, false))) => vec![of_form(LeafForm::Module)],
                    (None, Some((true, true))) => vec![
                    (row.table.block_in > 0).then_some(&row.table)
                    (scope.paths.iter()).any(|it| {
                    (self.rows).is_some_and(|(_, rows)| rows.filled(*g).is_some_and(unadmitted));
                    (self.rows.and_then(|(_, rows)| rows.filled(*record)))
                    (table, false),
                    (table, true),
                    ))
                    ))
                    )),
                    )),
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ),
                    ).into(),
                    ..leaf.clone()
                    ..refusal
                    ..self.exports()
                    .and_then(|f| f.strip_prefix('.'))
                    .and_then(|g| Some((shelves.shelf(g)?, g)))
                    .any(|(_, leaf)| brings(leaf, it.spelling.characters()))
                    .any(|row| row.spelling == as_a_module)
                    .blamed(format_args!("built a malformed term ({what})"))
                    .chain(group.names_opened())
                    .collect(),
                    .collect();
                    .extend(used.into_iter().filter(|it| !begins(&it.name)));
                    .filter(given)
                    .filter(|_| !together.iter().any(|row| row.all.contains(g))),
                    .filter(|_| nlevels < g.levels.len()),
                    .find(|it| it.table.module == declared && joined(&it.table.taken_at) == given);
                    .header
                    .into(),
                    .iter()
                    .iter()
                    .map(|b| b.ty)
                    .map(|open| GuestOpen {
                    .map(|tok| toks.text(tok).to_string())
                    .modules
                    .shelved(p)
                    .unwrap_or(own);
                    .unwrap_or(Span::at(0)),
                    // (a declared name's anchor is a place too)
                    // (a module has no body to pass on: the word stays with the item's line)
                    // (a row that gives the right to unfold first: the name may stand on an `unfolding` line; then one whose name can write the item's sections)
                    // (an author can give a front end such a name, so the words are for the author)
                    // (an operator's head is walked by the elaborator too, and a hole's contents
                    // (Every other line has an edge ([`DepGraph::add_edges`]), and `Prim` and `Prim.Axiom` are always in the map. So this
                    // (it has its try in the next round)
                    // (it takes the parameters of its type)
                    // (the first thing that is said of it)
                    // (the one refusal of the session's check that finds no fault with the group)
                    // (whether the value's type has the fields is the session's to say)
                    // each where-group sees the clause's earlier ones; the body sees them all
                    // is a bug of antt's, and it panics because a reason here would end in an error that blames the host's text.)
                    // there are not among the parts `for_each_ref` lists)
                    1 => {
                    2 => continue,
                    == (names.split('.').count(), means, fields, None)
                    ],
                    _ => &[],
                    _ => &[],
                    _ => format!(
                    _ => self.sets.iter().any(|set| set == tk.text(*tok)),
                    _ => vec![leaf.clone()],
                    _ => {}
                    _ => {}
                    _ if !met.insert(t) => continue,
                    all
                    all.extend(c.where_.iter().flat_map(|w| w.declared_names()));
                    all.extend(its.map(|g| globals.file_of(g)).chain([row.table.file]));
                    all.insert(it.module.clone(), Ok(Arc::clone(&plain)));
                    all.sort_by_key(|it| it.item);
                    all: all.clone(),
                    applied: None,
                    Arc::new(Arc::unwrap_or_clone(so_far).and(&guest.told))
                    args,
                    asked.named(table, &row.spelling);
                    ast.len()
                    at,
                    at,
                    at,
                    at,
                    at,
                    at.map(|at| given.swap_remove(at)).is_none()
                    at: begun_at.get(module).copied().unwrap_or_default(),
                    at: line.at,
                    break;
                    brings: None,
                    by: crate::scope::Led::ByName,
                    checked = check(self);
                    clippy::disallowed_methods,
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    crate::elab::error::blaming_antt(format_args!(
                    crate::names::shown(&g.text)
                    crate::names::shown(&g.text)
                    crate::names::shown(&row.name)
                    crate::names::shown(self.tk.text(t))
                    crate::names::shown(self.tk.text(t))
                    crate::names::shown(self.tk.text(t))
                    crate::plugin::Refusal::from(e),
                    crate::span::Placed::Ticket(k) => format!(
                    dangling = Some(c);
                    dims.iter().try_for_each(|t| self.tok(*t))?;
                    Entry::printing(&mut printing, &mut caught, name, |printing| {
                    Err(ScopeError::of(bad.span, found))
                    Err(self.bad(
                    Err(self.bad(
                    false => afar[k].get_or_init(|| reached(&Vec::from_iter(&wanted))),
                    false => Err(self.bad(
                    false => self.told_of_telescopes.extend(of_telescopes),
                    false => sentences.insert(p.said.clone()),
                    fields,
                    file: FileId(u32::MAX),
                    fixity: row.fixity,
                    for (at, g) in unfolding {
                    for (at, t) in where_mentions(&g.ast, c.body, &mut walked, stamp) {
                    for (k, (which, _)) in options.iter().enumerate() {
                    for b in bs {
                    for b in bs {
                    for c in cases {
                    for field in n.under.iter().chain([&n.field]) {
                    for label in n.under.iter().chain([&n.field, &n.name]) {
                    for p in pats {
                    for t in m.declared_names() {
                    for w in &c.where_ {
                    format!("it does not parse: {}", e.message),
                    format_args!(
                    format_args!(
                    format_args!(
                    format_args!(
                    g.0,
                    g.levels.len()
                    GlobalKind::Field { .. } => false,
                    GlobalKind::Set => own.any(|row| row.spelling == tk.text(*tok)),
                    group,
                    head = *f;
                    Head::Con(all) => all,
                    Head::Derived(it) => std::slice::from_ref(&it.sort),
                    Head::Global(it, _) | Head::FromOutside(it) => std::slice::from_ref(it),
                    helpers.extend(w.declared_names());
                    if !brought.insert(name) {
                    if !cons.insert(self.tk.text(*t)) {
                    if !has_field(field) {
                    if !is_new(&row.table, &mut seen, &mut blocks) {
                    if !matches!(m.kind, ScopedKind::Function { .. } | ScopedKind::Data(_)) {
                    if !outer_where.contains(&t) {
                    if !self.opens.contains(&(open.record, open.value)) {
                    if covered(&module, &rest)
                    if it.header.levels_of_another.is_some() {
                    if l.kind != Kind::Lost {
                    if let Arg::Explicit(a) | Arg::Named(_, a) = arg {
                    if let Arg::Named(label, _) = arg
                    if let ClauseLhs::Patterns { pats, head_parts } = &c.lhs {
                    if let Some(n) = twice {
                    if matches!(op, crate::ast::Head::Hole { contents: Some(_), .. }) {
                    if matches!(self.maker, Maker::Antt) || self.by.borrow().is_some() {
                    if passes.is_empty() && takes(&self.global(*g, at)?.name))
                    if row.table.file == file {
                    if shapes.get(*shape as usize).map(|s| s.arity()) != Some(args.len()) {
                    if wants_a_line(l) && !whole.contains(&said) {
                    item: row.global,
                    kind: crate::scope::ScopeErrorKind::Internal,
                    kind: crate::scope::ScopeErrorKind::Scope,
                    known.push(one);
                    leaf: UseLine { applied, ..leaf }.of_form(LeafForm::Module),
                    let (field, name) = (self.tk.text(outermost), self.tk.text(n.name));
                    let (held_to, maker) = ((it.admit.may_cite.as_ref(), rows), Maker::FrontEnd);
                    let at = given.iter().position(|it| *it == x.name);
                    let bad = self.bad(at, what);
                    let bundle = super::words::found::spelled(name);
                    let fine = check_group(tk, &it.scope_globals, scoped, maker, held_to, stack)?;
                    let found = crate::matter::scope::Finding::BundleAsATerm { bundle };
                    let given = its.passes.given_for(takes, &passes)?;
                    let GlobalKind::Tactic(shapes, declared) = row.kind else {
                    let how = &ways[printed.len()];
                    let its = asked.has_asked_for(&row.table).into_iter();
                    let its = self
                    let joins = (ImportLine::new(module, Span::default()), found.clone());
                    let minted = (&minted[..], fields.as_deref().unwrap_or_default());
                    let module = (line.module.clone(), table.module.clone());
                    let mut all = self.all_behind((table, most), own, sought);
                    let mut brought = std::collections::BTreeSet::new();
                    let mut held = crate::print::Held::No;
                    let mut looked = looked.clone();
                    let mut rows = table.named(&row(g).name).into_iter();
                    let mut seen: Vec<crate::token::TokIx> = outer_where.to_vec();
                    let name = crate::names::shown(&row.name).into_owned();
                    let name = free(&it.path);
                    let name = rename.as_ref().or(u.path.last()).map(Name::canonical);
                    let of = (nth, name.as_str(), *held != Held::No);
                    let outermost = *n.under.first().unwrap_or(&n.field);
                    let path = mounts.written(module);
                    let place = if open.at.holds_in(src) { open.at } else { at };
                    let plain = Arc::new(ModuleExports {
                    let rank = |module: &str, rest: &str, unfold: bool| {
                    let rest = b.path[module.len() + 1..].to_string();
                    let row = self.asked.module_named(table, &Unmarked::of(name))?;
                    let row = self.global(*tactic, at)?;
                    let rows = Some((it.admit.privacy.as_ref(), &it.admit.table));
                    let said = said_of_the_whole(l);
                    let Some(stamp) = u32::try_from(k).ok().and_then(|k| k.checked_add(1)) else {
                    let stack = it.admit.globals.limits().stack;
                    let taken_at = Default::default();
                    let through = through.filter(|_| line.form == Some(LeafForm::Module));
                    let twice = (names.iter()).find(|n| !brought.insert(self.tk.text(n.name)));
                    let what = format!("`{name}` names definitions to unfold, and is no term");
                    let whole = row_of(b.item).whole;
                    let why = "the header of a `mod _` block names a level parameter that neither it nor a block around it declares";
                    let why = "the value of `LetBind::Arguments` does not apply `Entry::parameters_of` a module";
                    LetPat::Name(t) | LetPat::Instance(t) | LetPat::Arguments(t) => self.tok(*t)?,
                    LetPat::Record(labels, ps) => {
                    LetPat::Tuple(ps) => self.tuple_pats(ps)?,
                    limit,
                    line.module
                    line.or_else(|| self.imports.naming.get(above))
                    looked.push((Arc::clone(table), row.spelling.clone()));
                    looked.push((Arc::clone(table), row.spelling.to_string()));
                    ls.iter().try_for_each(|l| self.level(l, nlevels, at))?
                    match best.get(&b.item) {
                    message: crate::message::Message::of(antts_own),
                    message: format!(
                    met.push(at.clone());
                    minted,
                    minted.iter().map(move |(_, g)| (*g, of))
                    module: module.into(),
                    module: module.to_string(),
                    module: table.module.as_str().into(),
                    name,
                    name.and_then(|name| scoper.module_brought_as(name))
                    name.in_words()
                    name_at,
                    next.push((Arc::clone(&row.table), looked));
                    next[nth] = How::Again;
                    next[nth] = How::Written;
                    next[nth] = How::Written;
                    None => found.as_ref().ok()?.module.clone(),
                    None => panic!(
                    None => {
                    None if super::is_builtin_module(&i.module) => Err(no_extension_ships_it()),
                    None,
                    None,
                    of_telescopes.push(p.clone());
                    Ok(())
                    Ok(())
                    Ok(fine)
                    OpenedFrom::Lent
                    options,
                    own: _,
                    parts.iter().try_for_each(|p| self.span(*p))?;
                    passes: match self.looks().file_of(row.global) == table.file {
                    path: format!("{path}{}", row.spelling),
                    path: path.clone(),
                    printed.push(held);
                    printing.brings_applied(name, *g, row_of(*g).kind);
                    printing.matches(name, marked(*g));
                    printing.not_taken(under.as_deref(), (what, why), said)
                    r.0,
                    reach: crate::scope::Reach::new(stated.collect()),
                    reason = "asked at every submit, whether or not a record serves the group; a no is a refusal, and a yes decides nothing of what is elaborated"
                    refused,
                    rest: row[0].path[table.module.len() + 1..].to_string(),
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(
                    return Err(self.bad(at, why));
                    return Err(self.bad(at, why));
                    return it.spelling.to_string();
                    return line.name().to_string();
                    return match taken.contains(antt_text::show::first_name(&path)) {
                    return Ok(());
                    return self.arena(&g.ast, nlevels, outer_where);
                    return self.arena(&g.ast, nlevels, outer_where);
                    return Some(std::mem::take(looked));
                    row.kind == GlobalKind::Def && row.kernel == crate::elab::KernelRef::Unadmitted
                    row.len() == all.len() && row.iter().all(|it| all.contains(&it.item))
                    rows.any(|its| its.global == g && table.passes(its).is_empty())
                    said,
                    ScopedKind::Data(d) => {
                    ScopedKind::Function { .. }
                    ScopedKind::Mutual(ms) => todo.extend(ms.iter().rev()),
                    ScopedKind::Record(r) => {
                    scoper.guest_open(open, place, at)?;
                    scoper.waits_on().map(str::to_string),
                    self.admit.not_entered.is_some(),
                    self.declaring(*name)?;
                    self.dim(*r)?;
                    self.dim(*s)?;
                    self.faces(fs)?;
                    self.group(m, outer_where)?;
                    self.head(op, (at, nlevels), where_fns)?;
                    self.imports.push(joins);
                    self.label(*t, "a constructor's name")?;
                    self.label(n.name, "an opened name")?;
                    self.label(t.tok, "a named argument's name")?;
                    self.labeled(labels, ps)?;
                    self.labeled(labels, ps)?;
                    self.open_what_is_shut(None);
                    self.pat_head(con, *span)?;
                    self.span(*name_at)?;
                    self.span(*span)?;
                    self.span(*span)?;
                    self.span(c.span)?;
                    self.table.len()
                    self.tk.tokens().end() as usize
                    self.tok(*dim)?;
                    self.tok(*h)?;
                    self.tok(*t)?;
                    self.tok(*x)?;
                    self.tubes(tubes)?;
                    shape,
                    Some((_, module)) => module.clone(),
                    Some((module, (its.path, its.fixity, its.passes), given))
                    Some(_) => {
                    Some(crate::scope::ScopeErrorKind::ResourceLimit) => {
                    Some(found) => found,
                    sort: crate::ast::GlobalId(0),
                    span: crate::span::Span::at(0),
                    span: tk.span(*tok),
                    Span::at(0),
                    Span::default(),
                    stands: Stands::Module(declared.into()),
                    state[k as usize] = 2;
                    struck[nth] = spelled.get(nth).cloned().unwrap_or_default();
                    struck[nth].clear();
                    syntax: self.own_syntax.clone(),
                    t.0,
                    tactic,
                    tk,
                    Tm::App(_, Arg::Levels(ls)) => ls,
                    Tm::Type(l) => std::slice::from_ref(l),
                    todo.extend(clauses.iter().flat_map(|c| &c.where_));
                    todo.extend(ps);
                    todo.extend(ps);
                    todo.push((*f, given));
                    todo.push(Arc::clone(&row.table));
                    todo.push(body);
                    todo.push(p);
                    todo.push(plain);
                    todo.push(w);
                    todo.push_back((format!("{path}{}.", row.spelling), &row.table, at.1));
                    tried[nth] = 1;
                    tried[nth] = 2;
                    true => !std::mem::replace(&mut of_a_blank, true),
                    true => nearby.get_or_init(|| reached(&[&sought])),
                    true => Ok(()),
                    true => {
                    unfold: row.unfold,
                    verdict_is_wanted || !names.gives_back() || self.printing.is_some();
                    ways.push((it.item, it.passes, name.clone(), it.fixity));
                    {
                    {
                    | ScopedKind::Open { .. }
                    | ScopedKind::Ruleset { .. } => {
                    |_: &ModuleExports, row: &crate::scope::ModuleRow| Some(Arc::clone(&row.table));
                    |it: &str| it == ROOT_WORD || self.heads_a_whole_name(it) || mounts.hide(it);
                    || kept.applied.as_a_line.is_some()
                    || marks.any(|(line, field)| {
                    || r.field_binders.len() != r.fields.len()
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    },
                    };
                    };
                    };
                    };
                 about the input; inputs close to it may pass on one build and not another)",
                 the {} MiB the checker runs with (a limit of this build of the checker, not a judgment \
                !(its.iter().take_while(|its| its.item == it.0)).any(|its| its.passes == it.1)
                != crate::elab::KernelRef::Unadmitted
                !matches!(l.kind, Kind::NotRead | Kind::Lost)
                "",
                "a builder of another entry made it",
                "a builder of another entry made it, so its ids, its `mod _` block numbers and its nesting are not this entry's: make it with a builder of the entry that it is submitted to",
                "a group".to_string(),
                "a name brought in by an `open` was left as it was read, not rewritten to a projection of the opened value",
                "antt's built-in prelude failed to check, which is a bug in antt (please report this): {}",
                "antt's reading of the print stopped; the report lists that among what was caught";
                "deep nesting: checking this declaration's structure needs more stack than is left here of \
                "in a group that front end itself refused: {}",
                "it makes the name at {} of this text a binder twice, the second time inside the scope of the first; one `Var` may bind again only outside its own binder's scope",
                "it uses a variable whose binder, {}, is not among the binders around that use",
                "it uses the variable of a written `_` (`Blank::var`), which nothing can mention: bind a name there instead (`Var::named`, `Var::given`, `Var::generated`)"
                "module `{module}` is one that this entry's import lines reach, directly or through another import: give the module opened here another name"
                "module `{module}` is one this entry's import lines loaded, directly or through another import: give the module begun here another name"
                "module `{module}` was begun earlier in this entry: submit all of a module's declarations before beginning the next module"
                "module `{module}`: `{owner}` is a data type or a record this session already holds, and the names `{owner}.…` are its own; rename the module or the type",
                "module `{module}`: `{}` is a named block of a module that this session holds; rename the module",
                "one `NameRef` declares `{}` and a `where`-function in its group; mint a new `NameRef` for each declaration",
                "one `NameRef` declares the `where`-function `{}` more than once; mint a new `NameRef` for each declaration (at the same place, if one written function is built under several clauses)",
                "the fixity of `{name}` is given twice, or to a field (`Group::field_decl` takes that), or by a `NameRef` that this group neither declares nor opens"
                "{name} enters a `mod _` block again, after a group outside that block or under other blocks than before; in a text the groups of a block stand together under its header: submit the groups of one block one after another, or make a second block with `module_group` and `module_header` and apply the first part's names to the second block's variables"
                #[expect(
                && !(kept.uses.iter().enumerate().filter(below))
                && !in_two_lines.contains(k)
                && !passes.steps().contains(&antt_text::show::Step::Same)
                && (passes.levels().iter().flatten()).all(|l| l.params_below(nlevels as u32))
                && (passes.rows()).all(|row| self.is_a_row(crate::ast::GlobalId(row))))
                && it.begins_below(levels)
                && leaf.applied.as_ref().is_some_and(|it| it.0 < names)
                && let Some(own) = row_of(g).whole.strip_prefix(&*row_of(record).whole)
                && match kind {
                && row.is_some_and(|row| row.spelling == Unmarked::of(name))
                && told.says.spellings.binary_search(name).is_err()
                &bug,
                &mut self.admit,
                &mut self.scope_globals,
                &mut self.scope_globals,
                &self.table,
                &toks,
                &tree,
                (
                (!near || names_it()).then_some(())?;
                (&declared, group.scoped().sealing.marks()),
                (*how, struck[nth]) = (How::Written, Vec::new());
                ([], None) => Stands::Label,
                ([], Some(row)) => Stands::Module(row.table.module.as_str().into()),
                ([one], _) => Stands::Global(crate::print::name_in_a_place(&row_of, *one)),
                (_, Some((first, _))) if scoper.has_bound(first) => None,
                (how, e.kind == crate::scope::ScopeErrorKind::ResourceLimit)
                (i.clone(), found)
                (it.read, it.means, it.fields, it.a_member)
                (known.entry(sort)).or_insert_with(|| Entry::constructors_of(scope_globals, sort));
                (Lent::Global(_) | Lent::Refused(_), _) => None,
                (Lent::Global(_), Some((first, _))) if heads.contains_key(first) => {
                (Lent::Global(g), _) => OpenedFrom::Global(g),
                (Lent::Local(_), None) | (Lent::Refused(_), _) => return None,
                (Lent::Local(_), Some(_)) => OpenedFrom::Lent,
                (Lent::Local(var), _) => Some((var.id(), name.clone())),
                (minted, None)
                (None, None),
                (r.field_binders.iter()).try_for_each(|t| self.tok(*t))?;
                (r.fields.iter()).try_for_each(|(t, _)| self.label(*t, "a field's name"))?;
                (reached.iter().take_while(|its| its.item == g)).find_map(|its| {
                (several, _) => crate::print::one_of(&row_of, several),
                (told.names).retain(|it| it.0.split_once('.').is_none_or(|it| !begins(it.0)));
                (told.unlisted).retain(|it| !begins(antt_text::show::first_name(&it.text)));
                (written + at - names(&leaf.path), passes)
                )
                )
                ))
                ))),
                )),
                )),
                )),
                ));
                ));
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
                ),
                );
                );
                );
                );
                );
                )]
                )];
                *checks.by.borrow_mut() = plugin_around(group, name);
                *self.by.borrow_mut() = by.cloned();
                ..
                ..
                ..crate::plugin::Refusal::new(
                ..Default::default()
                ..UseLine::new(path, rename.flatten(), false, false, Span::default())
                .and_then(|line| shut.remove_entry(line))
                .any(|(one, filled)| one == g && crate::print::has_a_form_for(&rest, filled));
                .any(|it| if an_operator { bare(it) } else { has(it) })
                .any(|row| row.spelling == name && row.global == g)
                .applied
                .chain(brought.map(Name::canonical));
                .chain(self.begun.iter().map(String::as_str))
                .children
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect();
                .expect("it goes on");
                .filter(|_| k < self.header.by_line.len());
                .filter(|m| m.starts_with(&prefix))
                .filter(|row| row.spelling == name && leaf.form != Some(LeafForm::Module));
                .filter(|t| t.ix() < self.tk.tokens().end() as usize)
                .filter_map(|(_, found)| found.as_ref().ok())
                .find(|row| !covered(&row.module, &row.rest));
                .find(|row| row.spelling == plain && leaf.form != Some(LeafForm::Item));
                .find_map(|near| (0..imports.len()).find_map(|k| yields(k, near)));
                .flat_map(|(nth, ((_, minted, _, name), held))| {
                .fold(self.imports.naming.get(module), |line, above| {
                .for_each(|table| _ = self.asked.all_of(table));
                .imports
                .into_iter()
                .is_some_and(|(by, byte)| !(by.at.start..by.at.end).contains(&byte));
                .is_some_and(|own| !shared(own))
                .iter()
                .iter()
                .iter()
                .iter()
                .map(move |it| format!("{written}.{}", it.names))
                .map(Unmarked::to_string)
                .map(|(names, levels)| (names.saturating_sub(taken - 1), levels)),
                .map(|m| format!("{m}.").into())
                .map(|t| self.tk.span(*t));
                .map_or(0, |last| last + 1)],
                .map_or(Vec::new(), |supplied| supplied.syntax.clone()),
                .match_indices('.')
                .named(&self.module);
                .nth(names - 1)
                .operator_of_its_own(*g, filled)
                .path
                .rposition(Option::is_some)
                .settle_depends_on_holes(before, Some(rows_before));
                .skip(1)
                .split('.')
                .starts_with(prefix)
                .take()
                .then(|| (whole.len() - in_its_block(&row.name, row.kind).len()) as u32),
                .to_string(),
                .try_fold(table?, |table, name| {
                .unwrap_or_else(|limit| std::panic::resume_unwind(limit));
                .whole
                .with_given_children(given_children)
                .with_homes(told.homes)
                .with_loaded(Arc::clone(available))
                .with_mod_lines_for_the_leaves(told.mod_lines.clone())
                .with_mounts(self.admit.table.home.mounts.clone())
                .with_plugins(self.plugins.clone())
                .with_private_links(told.private_links)
                .zip(self.begun.iter().cloned())
                // (a field's row is named `R.f`, and `rest` already comes to the record, under whatever name a table gives it; a constructor's row is named `nil`)
                // (a module's name that begins a refused path is no way to write anything)
                // (a pattern headed by a refused definition is no fault here: its group is skipped, marked or not)
                // (a product's component is projected by its place, so its name is a binder and no label)
                // (A record's fields are entered after it. One that was not admitted may have none: the elaborator then skips the `open`.)
                // (an implicit argument is given and matched by its binder's name)
                // (an item may be spelled like a child of its module)
                // (behind a plain row nothing passes the terms that were given)
                // (Behind a row of this table that shares its spelling with an item that has members, nothing is taken: which names a member covers is known
                // (each is named, explicit and alone with its type, and has a label)
                // (every other stated import has an edge, and `Prim` and `Prim.Axiom` are always there)
                // (its sort: the one entered just before it, `enter_unscoped`)
                // (no names: the arguments of a `use` line)
                // (nor did the prefix form)
                // (nothing is said of a term that is refused, and it is no part of the module)
                // (one slot per node for the walks below, marked per clause: clause k marks k + 1)
                // (other names did not mend it)
                // (printed while its types are recorded: [`crate::elab::shows::Elab::for_a_print`])
                // (the elaborator finds the lemma by the constructor's number in its own type)
                // (the scope checker's transients: never reached from a finished group's roots)
                // (the session's own, made after this check)
                // (what the scope checker's `mutual` builds: functions and data declarations, the
                // (what yields is found before any of them is bound)
                // (With no report there was nowhere to say it: the next group's report says it, as in a file. What a telescope drew
                // a mention of a where-function anywhere in the arena must name one of SOME clause
                // and its where-groups reach
                // of the header's own pairs alone.)
                // of this function; which clause's is checked per clause below, on what its body
                // waits for the next group under its block, which has it in its own arena.)
                // wrapper with nothing of its own; a block of fixity lines alone is empty)
                0 => below,
                _ => &[],
                _ => Arc::clone(&guest.told),
                _ => How::Written,
                _ => None,
                _ => None,
                _ => Ok(()),
                _ => Vec::new(),
                _ => {}
                _ if !seen.insert(node) => continue,
                _ if hidden => private.extend(g.declared_names()),
                _ if through == Some(None) || !reads(&name, it.means, &it.fields) => None,
                a_module: true,
                admitted
                ahead.iter().for_each(|handle| _ = names.place(*handle));
                all.push((self.path_for_a_line(from, uses) + &rows, table));
                all.push(caught);
                alone_in_a_section,
                applied: (!given.is_empty()).then(|| (module.split('.').count(), given)),
                applied: noted.operators.contains(g),
                Arc::make_mut(&mut row.table).taken_at = taken_at;
                ArgPat::Explicit(p) => todo.push(p),
                ArgPat::Named(t, p) => {
                around = Some((len, by));
                asked.all_of(table);
                asked_for: true,
                assert!(
                ast.children(crate::ast::TmRef(k), &mut kids);
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at.filter(|at| self.tk.is_a_place(*at))
                available: Arc::clone(available),
                axiom_exports,
                beginnings.find(|b| available.get(*b).is_some()) == Some(self.module.as_str());
                behind_its_type,
                beneath,
                best.contains_key(&g) || owner(g).is_some_and(|it| best.contains_key(&it))
                best.push(it);
                binders
                binders.iter().flatten().filter(|x| x.instance).find(|x| {
                blocks: Default::default(),
                body: term,
                break;
                brings: Some((name.clone(), g, row(g).kind, fixity)),
                builders: 0,
                by.at.end - by.at.start,
                by.at.start <= at.start && at.end <= by.at.end,
                bytes => &below[..bytes],
                caught: caught.into_inner(),
                checked_file: super::CheckedFile::NotFound,
                checked_file_at: None,
                clippy::disallowed_methods,
                clippy::disallowed_methods,
                close: shape.close.into(),
                Cof::And(a, b) | Cof::Or(a, b) => todo.extend([&**a, &**b]),
                Cof::Eq(r, s) => {
                Cof::Forall(t, body) => {
                Cof::Var(x) => self.mention(*x, Span::at(0))?,
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                covers_a_library: false,
                crate::ast::Passes::by([step.clone()]),
                crate::ast::Tm::Head(crate::ast::Head::Global(..))
                crate::elab::error::blaming_antt(format_args!(
                crate::elab::named_bare_with_no_whole_name(&x.name).of_an_instance(true)
                crate::matter::scope::Finding::InstancesAroundImplicitBinders { left_out, calls };
                crate::matter::scope::Finding::TermIntoAGroupOfAnotherEntry,
                crate::names::shown(&block)
                crate::names::shown(tk.text(*both))
                crate::names::shown(tk.text(twice[0]))
                crate::scope::Admit::patterns_read(&mut self.admit, noted.clone());
                crate::scope::ScopedKind::Mutual(ms) => todo.extend(ms.iter().map(|m| (m, hidden))),
                debug_assert!(false, "admission does not refuse a group: {err:?}");
                declaration: THE_MODULE.to_string(),
                DeclaredKind::Con => GlobalKind::Con {
                DeclaredKind::Def => GlobalKind::Def,
                DeclaredKind::Record => GlobalKind::Record,
                DeclaredKind::Sort => GlobalKind::Sort,
                decls,
                defines,
                drop(by);
                during: crate::report::CaughtDuring::PrintingWhatWasBuilt,
                e.message.finding()
                end: at.end,
                entry.admit.lists_all_that_was_caught();
                entry.admit.settle(tk, &mut entry.scope_globals);
                err
                Err(self.bad(
                export: name.as_str().into(),
                exports: prim_exports,
                f,
                false => (row.table.module.as_str(), ""),
                false => first.to_string(),
                false => opened.seen_from_outside(&table),
                false => printing.brings_applied(&row.spelling, row.global, kind),
                fields,
                fields.push((std::mem::replace(&mut it.0, record), record, it.1.clone()));
                fields: fields.as_ref(),
                fields_opened: None,
                fields_opened: None,
                file,
                file,
                file_written: false,
                files.remove(&globals.file_of(g));
                filled
                fixity,
                fixity: (fixities.iter().find(|(t, _)| *t == tok)).map(|(_, f)| *f),
                fixity: d.fixity,
                for (at, t) in where_mentions(&g.ast, *ty, &mut walked, u32::MAX) {
                for (g, _, name) in items {
                for (k, c) in clauses.iter().enumerate() {
                for b in paths {
                for c in clauses {
                for m in ms {
                for n in names {
                for n in names {
                for n in r.listed() {
                for open in &opens {
                for row in &table.modules {
                for t in d.cons.iter().flat_map(|c| c.names.iter()) {
                for w in clauses.iter().flat_map(|c| &c.where_) {
                for word in crate::elab::parts_of(&name).chain([&*name]) {
                format!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                format_args!(
                found.push(crate::scope::Reached {
                from: Some(text.name.clone()),
                g,
                g.ast.children(t, &mut todo);
                g.ast.get(crate::ast::TmRef(*k)),
                g.made(from, crate::ast::Maker::Antt(at));
                g.returned(group);
                generated,
                generated,
                Gives::Items(named.collect())
                Gives::Module(name)
                global: id,
                global: id,
                globals,
                globals,
                goes.then(|| Arc::clone(&row.table))
                group,
                group,
                group.scoped().ast.get(*openee)
                group_records: group_reads.into_iter().map(|it| it.in_order()).collect(),
                GuestBrings::Item { rename } => rename.as_ref().or(u.path.last()),
                GuestBrings::Module { rename }
                GuestBrings::Module { rename } if available.get(&*plain).is_none() => {
                handles: names.toks().tokens().handles.clone(),
                header_warnings: Vec::new(),
                homes: Arc::clone(&told.homes),
                how,
                how: how.to_string(),
                How::Again => How::Again,
                How::LeftOut => How::LeftOut,
                How::Prefix => How::Prefix,
                identity: Default::default(),
                if !g.ast.is_empty() || !g.modules.is_empty() {
                if !matches!(ast.get(head), Tm::Head(crate::ast::Head::Global(g, passes))
                if !past_it && found.as_ref().is_ok_and(|table| table.module == module) {
                if !self.told_of_telescopes.contains(p) && !of_telescopes.contains(p) {
                if (!at.1.is_empty() || terms(&given).is_empty())
                if all.get(&it.module).is_none() && around.is_none_or(leads) {
                if asked.has_asked(&table, row.spelling.characters())
                if c.0 >= n {
                if checked.is_err() && !self.imports.shut.is_empty() {
                if con.kind == (GlobalKind::Con { sort: *sort }) {
                if entered {
                if given.is_empty() {
                if had.insert(module.to_string()) {
                if known.iter().all(|had| had.0 != it.means) && is_read(&one) {
                if l.kind == Kind::Lost && one_has_its_try {
                if let Some(it) = stated {
                if let Some(line) = lines.iter().find(gives) {
                if let Some(name) = defines {
                if let Some(row) = table.names.iter().find(|row| file_of(row.global) == file) {
                if levels.iter().any(|l| self.level(l, nlevels, at).is_err()) {
                if nlevels as u64 > of_modules && !self.in_a_where_block.get() =>
                if of.kind != GlobalKind::Sort {
                if opened.kind != GlobalKind::Record {
                if r.field_fixities.len() != r.fields.len() {
                if r.field_opened.len() != r.fields.len()
                if r.field_public.len() != r.fields.len() {
                if shown.remove(&file) {
                if tried[nth] == 0 && l.kind != Kind::Lost {
                if ways[nth] == How::Again && next[nth] == How::Again {
                if ways[nth] == How::Prefix && next[nth] == How::Prefix {
                if where_fns.contains(t) {
                in_a_section: noted.in_sections.contains(g),
                in_two_lines.push(k);
                installed: false,
                installed: false,
                instance: self.admit.table.whether_it_waits_or_not(*g).instance,
                it.fixity,
                it.global,
                it.levels().iter().flatten().all(|l| l.params_below(0))
                it.spelling.clone(),
                item: *g,
                item: None,
                item: u.rename_at.unwrap_or(place(0)),
                joined(&it.passes),
                kept.applied.written_plain.push(name.to_string());
                kids.clear();
                kind,
                kind: crate::scope::ScopeErrorKind::Internal,
                kind: crate::scope::ScopeErrorKind::Scope,
                kind: Kind::NotRead,
                kind: Kind::SomethingElse,
                kind: r.kind,
                kind: row.kind,
                Kind::Internal,
                Kind::Scope,
                leaf: leaf.of_form(LeafForm::Item),
                lent.0
                Lent::Global(g) => Some(OpenedFrom::Global(g)),
                Lent::Global(it) => g.global(it, at),
                Lent::Local(it) => g.local(it, at),
                Lent::Local(var) => g.parameter(var).map(OpenedFrom::Parameter),
                Lent::Refused(_) => continue,
                Lent::Refused(_) => None,
                let (at, any) = ((&*table.module, None), |_| true);
                let (binders, mut given) = (self.implicit_arguments(*row)?, given.clone());
                let (crate::ast::Derived::Ap(c) | crate::ast::Derived::Tail(c, _)) = which else {
                let (declared, _, _) = super::usable_rows(names.toks(), super::declared_of(g));
                let (declared, _, _) = usable_rows(tk, declared_of(group.scoped()));
                let (group, n) = scoper.guest_term(e, g.lent());
                let (line, table) = &imports[k];
                let (module, rest, ..) = best.get(&owner)?;
                let (most, takes) = (if near { 0 } else { MOST_ROWS }, table.takes);
                let (mut told, used) = scoper.told_of_a_guest();
                let (noted, of_telescopes) = self.noted_in(group.scoped());
                let (Some(nth), true) = (l.nth, l.kind != Kind::NotRead) else {
                let (sort, which) = (&it.sort, &it.which);
                let admitted = admit_checked(&mut self.admit, tk, table, scoped, checked);
                let after_the_owner = row.whole.strip_prefix(&*row_of(owner).whole);
                let applied = Some((module.split('.').count(), given));
                let at = (&row.table.module, at_given(&row.table.taken_at));
                let at = g.ast.span(t);
                let back = crate::names::Back::default();
                let begins =
                let begins = |q: &str| {
                let behind = |it: crate::scope::Reached| {
                let below =
                let busy = |word: &str| taken.contains(word) || near(word) || begins_a_path(word);
                let check = |it: &Self| {
                let con = self.global(*c, at)?;
                let elsewhere = admit.table.home.mounts.hide(&leaf.path);
                let err = super::BlocksSoFar::refusal(names.toks(), &declared);
                let filled = plugin.fill(&text.name, filling, names);
                let filling = crate::plugin::Filling::new(&mut entry, stretches, &text.src);
                let found = match super::had_by_name(|m| available.get(m), &i.module) {
                let free = |item: &&GuestItem| !outermost || !scoper.is_spoken_for(item);
                let gives = |it: &&Line| *it.leaf.path == *module && it.leaf.applied == applied;
                let goes = (into_plugins || self.plugins.leave_to_a_file(&row.table.module))
                let has_field = |name: &str| {
                let how = format!("{}{}", crate::print::REFUSES_IT, e.message.finding());
                let its = &here[here.partition_point(|its| its.item < it.0)..];
                let its_block = row.table.home() == from.home();
                let joins = (ImportLine::new(&*plain, Span::default()), Ok(table));
                let just_these = |row: &&[crate::scope::Reached]| {
                let last = leaf.path.rsplit('.').next().unwrap_or_default();
                let last = module.rsplit('.').next().unwrap_or_default();
                let last = path.rsplit('.').next().unwrap_or_default();
                let leads = |around: &Around| around.way_to(&format!("{}._", it.module)).is_none();
                let leaf = UseLine::new(module, rename.flatten(), false, false, Span::default());
                let levels = match g.ast.get(t) {
                let limit = e.kind == crate::error::SyntaxErrorKind::ResourceLimit;
                let line = ImportLine {
                let lines = match (leaf.form, self.header.by_line.get(k)) {
                let meets = |it: &Vec<_>| it.starts_with(&blocks) || blocks.starts_with(it);
                let minted = refuse(
                let module = match is_shut(line) {
                let module: Arc<str> = table.module.as_str().into();
                let mut all: Vec<crate::token::TokIx> = outer_where.to_vec();
                let mut brought = std::collections::BTreeSet::new();
                let mut checked = check(self);
                let mut cons = std::collections::BTreeSet::new();
                let mut lent = scope.written_behind(&scope.lent_paths(), (scoper, g), &prim);
                let mut marks = r.field_opened.iter().zip(&r.field_public);
                let mut names = NameTable::new(&text.src, brand);
                let mut walked = vec![0u32; g.ast.len()];
                let n = n?;
                let name = crate::print::first_free(last, &busy);
                let name = crate::print::first_free(last, &|it| taken.contains(it) || begins(it));
                let name = free(&path);
                let name = leaf.rename.as_ref().map_or(last, Name::canonical);
                let name = name_for((&module, &declared), given, (&mut lines, &mut taken));
                let name = tk.text(*tok);
                let name = tk.text(*tok);
                let named = found.into_iter().map(|it| {
                let named = |row: &&crate::scope::ModuleRow| row.spelling == Unmarked::of(name);
                let names_it = || table.named(&row(g).name).iter().any(|it| it.global == g);
                let near = |word: &str| named.get(word).is_some_and(|all| all.iter().any(meets));
                let nearby = std::cell::OnceCell::new();
                let of = self.global(*sort, at)?;
                let of_form = |form| leaf.clone().of_form(form);
                let on_the_way = |it: &&(_, _)| terms(&it.1).starts_with(&terms(&at.1));
                let one = (it.means, format!("{written}.{}", it.names));
                let opened = self.global(*record, self.tk.span(first.name))?;
                let opens: Vec<GuestOpen> = (opens.iter())
                let own = &row.whole[row.own? as usize..];
                let own = (0..takes).map(|k| Some(Level::param(LevelParam(k), 0)));
                let own = after_the_owner
                let own = crate::ast::Passes::new(own.collect());
                let own = scoper.guest_means(name.canonical(), *var)?;
                let owner = owner(*g)?;
                let past_it = an_item && module.len() == whole.len();
                let paths = crate::scope::written_behind(
                let paths = crate::scope::written_behind(
                let reached = &reached[reached.partition_point(|its| its.item < g)..];
                let reached = match near {
                let reached = |sought: &[&_]| {
                let refused =
                let rename = (name != last).then(|| Name::of_canonical(&name).ok());
                let rename = self.path.last().cloned();
                let row = self.global(*g, at)?;
                let row = |row: &[crate::scope::Reached]| crate::print::Together {
                let rows = paths.chunk_by(|a, b| a.path == b.path).filter(just_these);
                let scoped = group.scoped();
                let Some(first) = names.first() else {
                let Some(record) = record else {
                let sought = (g, passes.clone());
                let stated = (self.header.modules.iter().filter(as_stated))
                let table = &mut self.scope_globals;
                let table = table.as_ref().ok().filter(|it| it.taken_at.is_empty())?;
                let takes = |it: &str| {
                let text = format!("{}.{}", it.spelling.characters(), its.spelling);
                let through = kept.applied.through.iter().find(|it| it.0 == k);
                let tk = Toks::new(&text.src, &toks);
                let toks = back.lock().expect("no panic under this lock");
                let unadmitted = |row: &crate::elab::Global| {
                let under = Some(group.scoped().blocks());
                let why = "a line of this module is stated as `use a.b ..`, so no line may name a level parameter (a bug in the plug-in)";
                let why = "antt met a bug of its own while it read a term";
                let written = names(&admit.table.home.mounts.written(&leaf.path));
                Level::Max(a, b) => todo.extend([&**a, &**b]),
                Level::Num(_) | Level::Blank => {}
                Level::Param(k) => {
                Level::Param(k) if (*k as usize) < nlevels => {}
                Level::Plus(l, _) => todo.push(l),
                library: None,
                limit_felt: None,
                lines.into_iter().map(move |line| {
                lines.push(Line {
                looked_up: noted.looked_up.contains(g),
                made_by,
                Maker::FrontEnd,
                match &g.kind {
                match (&next[nth], l.kind) {
                match admitted.1.as_ref().map(|refusal| refusal.kind) {
                match at.placed() {
                match refused || self.table.is_a_pattern(*g) {
                match self.admit.decls.len() == before {
                match state[k as usize] {
                may_cite.take_in(table);
                mended[nth] = false;
                message: by
                message: r.message,
                minted,
                minted,
                minted,
                minted,
                mod_lines: told.mod_lines.clone(),
                module: (*module).into(),
                module: false,
                module: names.join(".").into(),
                module_at: place(1),
                mounts: admit.table.home.mounts.clone(),
                mounts: self.admit.table.home.mounts.clone(),
                mut table,
                name
                name
                name,
                name,
                name,
                name.in_words()
                name: group.map_or(THE_MODULE, |(_, name, _)| name).to_string(),
                name: module,
                name: name.to_string(),
                name: THE_MODULE.to_string(),
                Name::atom(&leaf.path).ok().filter(|_| elsewhere)
                named: noted.whole.contains(g),
                names,
                names.gives_back_to(&back);
                names.toks(),
                native_exports,
                node: row_of(row.global).whole,
                None => crate::plugin::Refusal {
                None => Err(WhyNot::whole(format!(
                None => placed(leaf),
                None => {}
                None => {}
                None if super::is_builtin_module(&line.module) => Err(no_extension_ships_it()),
                None if super::is_builtin_module(&line.module) => refusal,
                None,
                not_accepted: Vec::new(),
                nth,
                nth: group.map(|(nth, ..)| *nth),
                nth: None,
                of_a_module_that_is_built: true,
                of_the_whole.push(said);
                Ok(())
                Ok(())
                Ok((n, lent, told, scoper.take_patterns_read(), scoper.walked()))
                Ok(Arc::new(ModuleExports {
                op: Head::Where(t), ..
                open: shape.open.into(),
                openee,
                origin: ModuleOrigin::Source,
                others.push(name.clone());
                otherwise.push(of_the_whole(how, limit));
                over_a_file_in_part: false,
                own: Default::default(),
                own: Default::default(),
                owner = crate::names::shown(&owner)
                Part::EndsEarly => printing.ends_early(),
                Part::Group {
                Part::Group { group, .. } => (group.declared_names().into_iter())
                Part::LeftOut(what, why, under, said) => {
                Part::Said(said) => printing.says_after_all(said),
                passes: Default::default(),
                passes: Default::default(),
                pat: LetBind::Instance(Var::generated(names, &hint, BY, at)?),
                pat: LetPat::Arguments(_),
                Pat::Con { con, span, pats } => {
                Pat::Hyp(x, h) => {
                Pat::Record(span, labels, ps) => {
                Pat::Tuple(ps) => todo.extend(ps),
                Pat::Var(t) | Pat::Anon(t) => self.tok(*t)?,
                path.extend(
                path.push((k, true));
                path: crate::token::ImportPath::Given,
                path: module.clone(),
                path: None,
                place: crate::print::name_in_a_place(&row_of, *g),
                plugin: None,
                prefix: prefix.as_str().into(),
                prim,
                prim,
                print.read_otherwise = listed.into_iter().map(|l| (l.name, l.how)).collect();
                printing.brings(Source::Line, name, *g, *kind, *fixity);
                printing.matches(name, marked(*g));
                private_links: told.private_links.clone(),
                public: !d.private,
                public: !private.contains(&tok),
                reason = "the id stands in the group's tree or on its `unfolding` line, so the group has a read of the row, whose hash covers the mark; a no is a refusal. (No row yet: the group's own)"
                reason = "the rows that were just entered for the submitted group: the module's own"
                record,
                refused,
                refused: Box::new(refused.clone()),
                refused: Some(bug),
                refused: Vec::new(),
                reports: self.admit.decls[before..].to_vec(),
                reports: Vec::new(),
                rest,
                rests_on,
                return Err((crate::plugin::Refusal::new(u.at, why.to_string()), None));
                return Err(OpenError::Project(e.message.finding().to_string()));
                return Err(self.bad(
                return Err(self.bad(
                return Err(self.bad(at, why));
                return None;
                return self.mint(names, &[], Some(err));
                return self.mint(names, &super::declared_of(g), None);
                return self.mint(names, &super::declared_of(g), None);
                return self.mint(names, &super::declared_of(g), Some(err));
                return self.mint(names, &super::declared_of(g), Some(err));
                return Some(MadeARow::AUseLineBringsAModuleUnderIt);
                return Some(MadeARow::AUseLineBringsIt);
                return Some(print);
                return vec![of_the_whole(
                row if matches!(row.kind, GlobalKind::Con { .. }) => Err(self.bad(
                row if matches!(row.kind, GlobalKind::Tactic(..)) => Err(self.bad(
                row if row.kind == GlobalKind::Bundle => {
                rows.map(row).collect::<Vec<_>>()
                ScopedKind::Data(_)
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Mutual(members) => todo.extend(members),
                ScopeError {
                scoper.guest_global(i, at)?;
                scoper.guest_handed(key, *var, at)?;
                scoper.guest_local(name, *var, at)?;
                scoper.guest_path((it.behind, &it.names), (it.means, it.fields), at)?;
                self.admit.ahead.verdict_is_wanted =
                self.admit.caught.borrow_mut().extend(caught);
                self.admit.feels(crate::elab::error::Limit::Stack)
                self.admit.for_a_print = self.printing.is_some() && self.admit.note_types;
                self.admit.reads_missing.get_or_insert(why.into());
                self.arena(&g.ast, nlevels, &all)?;
                self.arena(&g.ast, nlevels, outer_where)
                self.arena(&g.ast, nlevels, outer_where)
                self.arena(&g.ast, nlevels, outer_where)
                self.arena(&g.ast, nlevels, outer_where)
                self.asked.all_of(&row.table);
                self.asked.all_of(table);
                self.at_rows += 1;
                self.binders(&d.params)?;
                self.binders(&r.params)?;
                self.constructors(std::slice::from_ref(c), at)?;
                self.declaring(*name)?;
                self.declaring(*name)?;
                self.imports.push((line, Ok(Arc::clone(table))));
                self.imports.push(joins);
                self.label(d.name, "a data type's name")?;
                self.label(r.name, "a record's name")?;
                self.module.clone(),
                self.namespaces.contains(&format!("{module}.{name}"))
                self.print_leaves_out(tk, &minted, "one of its names clashes", under);
                self.refused.push((Vec::new(), err));
                self.refused.push((Vec::new(), err.clone()));
                self.refused.push((Vec::new(), err.clone()));
                self.refused.push((Vec::new(), err.clone()));
                self.root(*list, &g.ast)?;
                self.root(*openee, &g.ast)?;
                self.root(*ty, &g.ast)?;
                self.root(d.ty, &g.ast)?;
                self.root(r.ty, &g.ast)?;
                self.roots(clauses.iter().map(|c| &c.body), &g.ast)?;
                self.roots(d.cons.iter().map(|c| &c.ty), &g.ast)?;
                self.roots(d.params.iter().map(|b| &b.ty), &g.ast)?;
                self.roots(r.fields.iter().map(|(_, t)| t), &g.ast)?;
                self.roots(r.params.iter().map(|b| &b.ty), &g.ast)?;
                self.sealed.insert(id);
                self.sets.push(row.name.clone());
                self.span(at)?;
                self.stack,
                self.stack,
                self.stack.bytes() >> 20
                self.tk.span(t),
                self.tk.span(t),
                self.tok(*t)?;
                shared.entry(*g).or_insert_with(|| name.clone());
                shared: (shared.get(g).cloned())
                shelves
                signatures,
                signatures,
                site: Site {
                Some(&table.modules.iter().find(named)?.table)
                Some((!own, *var, name.canonical().to_string()))
                Some((_, first)) => {
                Some((_, path, _)) => UseLine {
                Some((Arc::clone(module), format!("{rest}.{own}"), None, false))
                Some((first, _)) if first == c => {
                Some((line.module.clone(), Arc::clone(found.as_ref().ok()?)))
                Some(_) => refusal,
                Some(crate::scope::Walked {
                Some(found) => found,
                Some(so_far) if so_far != guest.told => {
                Some(t) => self.tok(t)?,
                Some(t) if b.kind.is_implicit() => self.label(t, "an implicit binder's name")?,
                sort: crate::ast::GlobalId(0),
                span,
                span: by.at,
                Span::at(0),
                Span::at(0),
                Span::at(0),
                Span::at(0),
                Span::at(0),
                Span::default(),
                spelling: row.name.clone(),
                spelling: tk.text(tok).to_string(),
                src: names.source().into(),
                stack,
                stands: Stands::Global(crate::print::name_in_a_place(&row_of, g)),
                start: at.start,
                state[k as usize] = 1;
                std::iter::successors(Some(&*plain), |b| Some(b.rsplit_once('.')?.0));
                stopped,
                submitted: Vec::new(),
                table,
                table: Default::default(),
                tactic_calls: None,
                taken.insert(name.clone());
                text: text.into(),
                tk,
                tk.described(id)
                tk.span(tok),
                tk.text(tok),
                Tm::App(_, Arg::Explicit(_)) => {}
                Tm::App(_, Arg::Levels(ls)) => {
                Tm::App(_, Arg::Named(t, _)) => self.label(t.tok, "a named argument's name")?,
                Tm::App(f, arg) => {
                Tm::Coe { dim, .. } => self.tok(*dim)?,
                Tm::Com { dim, tubes, .. } => {
                Tm::Dim(r) => self.dim(*r)?,
                Tm::Elim { cases, .. } => {
                Tm::Ext(dims, _, fs) => {
                Tm::Hcom { tubes, .. } => self.tubes(tubes)?,
                Tm::Head(h) => self.head(h, (at, nlevels), where_fns)?,
                Tm::Head(head) | Tm::OpApp { op: head, .. } => match head {
                Tm::Lam(bs, _) => {
                Tm::Let { pat, .. } => match pat {
                Tm::OpApp { op, parts, .. } => {
                Tm::Pi(bs, _) | Tm::Times(bs) => self.binders(bs)?,
                Tm::Prf(c) | Tm::Cof(c) => self.cof(c)?,
                Tm::Proj(_, t) => self.label(*t, "a field's name")?,
                Tm::ProjN(..)
                Tm::RecordLit(fs) | Tm::RecordUpdate(_, fs) => {
                Tm::RecTy(bs, labels) => {
                Tm::Sub(_, fs) | Tm::Sys(fs) => self.faces(fs)?,
                Tm::Tactic {
                Tm::Type(l) => self.level(l, nlevels, at)?,
                Tm::Unfold(unfolding, _) => {
                todo.extend(clauses.iter().flat_map(|c| &c.where_))
                todo.push_back((from, format!("{rows}.{}", row.spelling), &row.table));
                told.qualifiers.retain(|it| !begins(&it.0));
                told.taken.append(&mut lent.2);
                true => (row.table.module.as_str(), row.spelling.characters()),
                true => it.names.clone(),
                true => printing.brings(from, &row.spelling, row.global, kind, row.fixity),
                true => table,
                TuplePat::Name(t) | TuplePat::Anon(t) => self.tok(*t)?,
                TuplePat::Record(labels, ps) => {
                TuplePat::Tuple(ps) => todo.extend(ps),
                ty: None,
                unfold: true,
                unfold: true,
                unused: Vec::new(),
                val: mut head,
                value = g.proj(value, names.given(field, BY, at)?, at);
                value,
                Vec::from_iter(sought),
                walked,
                ways.extend(found.into_iter().map(behind));
                ways.push((g, its.1.clone(), format!("{}{own}", its.2), None));
                ways.push((g, passes, format!("{name}.{rest}"), None));
                ways.push((its.global, joined(&it.table.passes(its)), text, None));
                what,
                what.join("; and ")
                while let Tm::App(f, _) = ast.get(head) {
                whole: row.whole,
                why: crate::token::said_by_antt_text(&why),
                why: found.as_ref().err()?.clone(),
                with_fellows(g) || first.is_known_by_a_name_with_no_form_for(*g, filled)
                word: shape.word.map(Into::into),
                written: line.module.clone(),
                {
                {
                {
                {
                | ScopedKind::Open { .. }
                | ScopedKind::Record(_)
                | ScopedKind::Ruleset { .. } => {}
                | Tm::Back(_)
                | Tm::Brought { .. }
                | Tm::F
                | Tm::I
                | Tm::InS(_)
                | Tm::Numeral(_)
                | Tm::OutS(_)
                | Tm::PatAnon(_)
                | Tm::PatHyp(..)
                | Tm::PatNest(_) => {}
                | Tm::PatTuple(_)
                | Tm::PatVar(_)
                | Tm::Refused(_)
                | Tm::Text(_)
                | Tm::Tuple(_)
                | Tm::V(_)
                | Tm::Vin(_)
                | Tm::Vproj(_)
                |(names, it): &(usize, _)| *names == all && (in_the_header(it) || !leaf.public);
                |back: usize| (u.places.iter().rev().nth(back).copied()).unwrap_or_default();
                |it: &(_, _, String, _)| (it.0, &it.1) == (g, &passes) && !it.2.contains('.');
                |s: &&GuestUse| (&s.path, &s.brings, s.rooted) == (&u.path, &u.brings, u.rooted);
                || !in_view(&passes)
                || !tables.any(|table| {
                || (matches!(tk.origin(tok), crate::names::Origin::Generated { .. })
                || (paths.iter()).any(|it| antt_text::show::first_name(it) == word)
                || alone.iter().any(|(one, _)| one == g)
                || children.contains(&as_a_module)
                || it.is_same()
                || match p.is_of_a_printed_blank() {
                || noted.looked_up.contains(g)
                || noted.operators.contains(g)
                || noted.own.contains(name)
                || self
                || self.heads_a_whole_name(word)
                || shared.contains_key(g)
                || shelved().is_some_and(|(shelf, g)| shelf.is_a_record(g))
                || table.home.prefix.split('.').next() == Some(name))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                } else {
                } else {
                })
                })
                })
                })
                })
                })
                })
                })
                })),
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
             (lines, taken): (&mut Vec<Line>, &mut crate::hash::TextSet<String>)| {
             given: crate::ast::Passes,
            !marked(it.public, false)
            !matches!(tk.origin(*tok), crate::names::Origin::Generated { .. })
            !matches!(toks.origin(*tok), crate::names::Origin::Generated { .. })
            !self.admit.is_promised(g),
            "is_admitted: the declaration was submitted ahead; call settle first"
            "it uses the variable of `LetBind::Arguments` as a term, or `Var::gives` of another variable",
            "module `{}` cites `{}`, which is private to {home} and the modules below it: to be cited from here it wants `pub` where it is declared",
            "the place of its error is outside the text (reported at the start instead)"
            "{dropped} of the names it says the group declares {} not in the name table that came with the group (left out)",
            "{with_sort} constructor{} of a type whose name was left out {} left out with it",
            #[cfg(test)]
            #[cfg(test)]
            #[cfg(test)]
            #[cfg(test)]
            #[expect(
            #[expect(
            && !(passes.all_given()
            && !(self.not_asked_for(self.went_by.borrow().clone(), globals, asked)).is_empty()
            && !self.opens.contains(&(*record, *value))
            && (by.is_some() || matches!(self.maker, Maker::FrontEnd))
            && (self.by.borrow().as_ref().zip(x.place()))
            && (table.module_named(&self.admit.globals, name)
            && alone.is_empty()
            && let crate::ast::Tm::Head(crate::ast::Head::Global(value, _)) =
            && noted.looked_up.is_empty()
            && noted.operators.is_empty()
            && noted.shared_and_hidden.is_empty()
            && refused.is_none()
            && self.admit.decls.len() == before
            && self.admit.table.whether_it_waits_or_not(g).kernel
            && self.elaboration_from_cache().is_empty()
            && self.elaboration_from_cache().is_empty()
            && shared.is_empty()
            && super::kernel::is_clean(&super::trust_but_for_idle_axioms(&self.admit.globals))
            && super::kernel::is_clean(&super::trust_but_for_idle_axioms(&self.globals))
            && tk.tokens().generated(t).is_none_or(|(_, g)| g.given)
            &'t crate::scope::Import,
            &'t ModuleExports,
            &all[..all
            &builtins,
            &mut crate::hash::TextSet<String>,
            &mut crate::scope::Scoper<'_, 't>,
            &mut crate::scope::Scoper<'_, 't>,
            &mut graph,
            &mut scope_globals,
            &mut self,
            &mut self,
            &mut self.scope_globals,
            &mut self.scope_globals,
            &mut Vec<crate::print::Way>,
            &opts,
            &own,
            &self.admit.globals,
            &self.admit.table,
            &self.identity
            &super::TestFault::default(),
            &text.name,
            &toks,
            &tree,
            &tree,
            (!leaf.rooted(text, &toks)).then_some((toks.span(leaf.path), nearer))
            (!name.contains('.') && all.iter().any(no_row)) || noted.shared_and_hidden.contains(all)
            (d.name.tok(), kind, None)
            (declared.iter()).filter(|(_, kind, _)| !matches!(kind, GlobalKind::Field { .. }));
            (entry.admit.file, shut.collect()),
            (entry.namespaces).extend(dotted_prefixes(&m.name).map(str::to_string));
            (false, imported().collect()),
            (g.fixities.iter()).find(|(t, _)| !declared.contains(t) || !met.insert(*t))
            (groups.zip(held).enumerate())
            (header.given_children.clone(), Arc::clone(&header.homes));
            (imports.iter()).map(|i| (i.module.clone(), i.at)).collect();
            (its_own && all && takes == terms && (terms || levels > 0)).then_some(levels);
            (kept.applied.through).push((k, format!("{name}{rest}"), module.to_string()));
            (line, found)
            (locals.iter().map(|it| (it.2.clone(), it.1))).collect();
            (may_cite.tables, may_cite.has_all) = (tables.map(Arc::clone).collect(), true);
            (module, text(&passes), line.leaf.path.clone())
            (modules.into_iter()).partition(|m| graph.index.get(&m.name).is_some_and(|&k| idle[k]));
            (None, None) => Err(crate::plugin::Refusal {
            (None, Some(plugin)) => {
            (paths.iter().filter(|it| it.behind == Some(*head)))
            (plain, it.path.split('.').count(), it.path.clone())
            (print, caught, held) = self.walk_for_the_print(kept, &lines, &texts, again, how);
            (reads.iter()).map(|u| (u.whole(), matches!(u.brings, GuestBrings::Item { .. })));
            (row(g).module.take(passes)).then(|| row(g).level_names.len() - passes.levels().len())
            (self.admit.may_cite.as_mut()).filter(|_| self.imports.shut.is_empty())
            (self.header.children.iter().any(is_a_modules)).then_some(MadeARow::TheLibraryHasAChild)
            (self.imports.iter().map(|(line, _)| line.module.clone())).collect();
            (self.may_cite.iter()).for_each(|it| _ = it.lets_through(row.site.file, file_of));
            (self.tables.iter().map(|t| (Arc::clone(t), Vec::new()))).collect();
            (Some(refused), _) => Err(refused),
            (t.names.iter()).map(move |row| (&**t, row, globals.file_of(row.global)))
            (tables.filter_map(|(_, found)| found.as_ref().ok()))
            (told.given_children.iter().map(|c| c.name.clone())).collect();
            (true, brought),
            (true, imported().collect()),
            (ways, of_the_whole) = (next, whole);
            )
            )
            )
            )
            )
            ) {
            ))
            ))
            ))
            ))
            )));
            )),
            )),
            )),
            )),
            )),
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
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
            ).into(),
            );
            );
            );
            );
            );
            );
            );
            )]
            )]
            ..
            ..
            ..
            ..
            ..*self
            ..admit.table.home.clone()
            ..crate::incr::reuse::PackFile::open(Default::default(), module, "").0
            ..err
            ..it.clone()
            ..leaf.clone()
            ..opts
            ..opts
            ..self
            .bring(uses, &[], available, told)
            .chain((d.cons.iter().flat_map(|c| c.names.iter())).map(|t| (*t, con, None)))
            .chain(alone.iter().map(|(g, _)| g))
            .chain(applied.iter().map(|it| (&it.0, it.1)))
            .chain(module.rmatch_indices('.').map(|it| it.0));
            .chain(noted.looked_up.sorted())
            .chain(noted.operators.sorted())
            .chain(refused)
            .chain(shared.sorted().map(|(g, _)| g))
            .chain(shut.iter().copied())
            .chain(tables.iter().map(|t| t.file))
            .collect()
            .collect(),
            .collect(),
            .collect(),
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
            .collect::<Result<Vec<_>, _>>()
            .count();
            .expect("the test asked for a print");
            .extend(dotted_prefixes(module).map(str::to_string));
            .filter(|(_, (_, held))| **held != Held::No)
            .filter(|(_, kind, _)| matches!(kind, GlobalKind::Sort | GlobalKind::Record))
            .filter(|(g, filled)| !own(*g) && !has_its_own(g, filled))
            .filter(|(g, filled)| {
            .filter(|it| !matches!(it.means, Lent::Refused(_)));
            .filter(|name| met.insert(name.clone())))
            .filter_map(|(_, found)| found.as_ref().ok())
            .filter_map(|(_, found)| found.as_ref().ok());
            .filter_map(|(_, found)| Some(&*found.as_ref().ok()?.module))
            .filter_map(|(lent, name)| match (lent, name.split_once('.')) {
            .filter_map(|(line, found)| {
            .filter_map(|(name, var)| {
            .find(|(tok, _, _)| {
            .first()
            .flat_map(|(k, leaf)| {
            .flat_map(|(of, (&from, upto))| super::ListedAxiom::among(of, &all[from..upto]))
            .flat_map(|m| m.caught.iter().map(|c| (m.name.as_str(), c)))
            .flat_map(|u| beginnings(&u.path).map(|b| (b, u.at)))
            .imports
            .imports
            .into());
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .lay_over(&mut print, &self.admit.info);
            .map(|(leaf, stands)| (leaf, stands.clone()))
            .map(|(leaf, through)| match through {
            .map(|(m, found)| (m.clone(), found.clone()))
            .map(|(nth, ((group, minted, fields, name), _))| AsBuilt {
            .map(|(t, _)| crate::names::shown(tk.text(*t)).to_string());
            .map(|(tok, _, _)| {
            .map(|e| {
            .map(|i| (Lent::Global(i.global), i.spelling.clone()));
            .map(|i| {
            .map(|name| (*name, GlobalKind::Def, None))
            .map(|row| (Source::Prelude, row));
            .map(|row| match is_plain(row) {
            .map(|u| u.by_names(mounts, |path| scoper.by_the_mounts(path), &self.module))
            .map_err(|(refusal, _)| refusal);
            .map_err(|refused| (refused, None))?;
            .named(&self.module);
            .names
            .or_else(|| Some(&uses.iter().find(brings_it)?.path));
            .partition(|file| self.showing(&[*file], file_of).next().is_some());
            .prim_exports
            .print_what_was_kept()
            .take_while(|(a, b)| a == b)
            .unzip();
            .with_loaded(Arc::clone(&available))
            .with_mod_lines_for_the_leaves(mod_lines.clone())
            .with_mounts(self.admit.table.home.mounts.clone())
            .with_plugins(self.plugins.clone())
            .zip(&through)
            // (a `mutual` block that the real session refuses on its syntax: the other order; and an
            // (a field's fixity comes with the field)
            // (A group that the reading went past is lost for another's sake, so other names of its own would mend nothing: it starts no try. While any group has its try, it
            // (a line in braces would bring an instance's mark too)
            // (a line in braces would bring the mark too)
            // (a line would bring it under a name of its row's shape, which serves only if that can write the section)
            // (A module that lends syntax lends it to its own terms too, and a leaf may name the module itself for that, or for what an earlier group declares ([`Entry::term`]). Such a leaf is
            // (a name that is no pair is refused with its leaf: `Scoper::guest_use`)
            // (A place outside the text is moved to its start. So is a ticket that the entry has not heard of: one that was asked for after
            // (a private row is for the modules below this one, as a text's is: a plug-in's `P.c.X` stands below its `P`)
            // (a tactic may look up for a set's members, and takes the `let`s as hypotheses)
            // (admission reports a rejection under `Ok`; an `Err` must come before any row of the
            // (an `open` line of a `where` block stands under its function's levels)
            // (and its own table, whose rows for modules hold those modules' tables. What they lack counts when the plug-in takes a table: `Scope::exports`)
            // (and, of a path that goes through rows, the modules that have the rows)
            // (at levels alone an operator keeps its name, or is written as a call)
            // (at no path: nothing saves it)
            // (behind the record's parameters, which are all implicit there, and the record)
            // (each round reads anew, and stops at the same place)
            // (first by an import's own row of the item's name)
            // (first: a global or a field under a refused name is the host's error)
            // (lines in blocks that do not nest may bring the same name)
            // (not of a line that was refused, or not read)
            // (nothing that a filled module declares is spelled like a child of it)
            // (of a named block, its file)
            // (rejected whole, as the text's mistake: `Submitted::refused` stays `None`, as in the
            // (the elaborator reads a constructor only as a candidate set, of one or more)
            // (the first name for a field is the one that is written)
            // (the one reason above that is antt's own)
            // (the path as the header read it: a host may write `«in»` for `in`)
            // (the places of the module's last name, and of the syntax's)
            // (the scope checker rewrites every one before a group is finished)
            // (the stated lines' tickets are given out before the plug-in is handed the table)
            // (the text's mistake, not the front end's: rejected, and `refused` stays `None`)
            // (with the module for want of which the fill stops, if the loader had none to give)
            // `open`, which declares nothing)
            // admits or rejects it: each declaration's own names, a record's fields after the
            // group is entered, since `refuse` enters them)
            // read only with a term: what the module has is known as it is filled. Of any other module a leaf that leads into itself is refused, here as with a term.)
            // real session, which asks this first too)
            // record, member by member
            // the plug-in's last call with its table.)
            // waits as it is.)
            // what the next round is to do otherwise: what is left out stays so, what is written under other names too, and each refusal is heard anew
            // what the real session enters for a group it goes on to elaborate, whether it then
            0 | 1 => Vec::new(),
            [antt_text::show::ROOT_WORD, super::PRIM_MODULE_NAME].contains(&word)
            _ => (self.begun_from.iter().copied())
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => OfTheWhole::Still(l.name.clone(), l.how.clone()),
            _ => Ok(()),
            _ => Ok(row),
            _ => self.path.len(),
            _ => Vec::new(),
            _ => {}
            _ => {}
            _ => {}
            _ => {}
            _ if l.name == THE_MODULE => OfTheWhole::Refused(l.how.clone()),
            accepted,
            accepted,
            accepted: Default::default(),
            admit,
            admit,
            admit,
            admit: entry.admit,
            alike.push(u);
            all = all.splitn(2, Option::is_none).nth(1).unwrap_or_default();
            all.extend(own.iter().cloned());
            applied: (leaf.applied.clone()).map(|(at, passes)| {
            applied: (self.applied.clone())
            applied: None,
            applied: None,
            Arc::clone(&header_homes),
            around,
            around,
            asked.named(&table, &spelling);
            asked: Default::default(),
            asked: Default::default(),
            asked: entry.asked.taken(),
            ast.children(node, &mut parts);
            at
            at,
            at,
            at,
            at,
            at,
            at_hand.contains(&file) && around.is_none_or(|it| it.leads_down(above, below))
            at_rows: 0,
            at_rows: 0,
            available.insert(
            available.insert(line.module.clone(), found.clone());
            available.insert(line.module.clone(), found.clone());
            axiom: axiom_exports,
            bare.into_iter().chain([behind]).map(|text| Start {
            begun: Vec::new(),
            begun: Vec::new(),
            begun_from: Vec::new(),
            begun_from: Vec::new(),
            behind: it.behind,
            beside_a_child: Vec::new(),
            block_in: 0,
            blocks: BlocksSoFar::default(),
            blocks: BlocksSoFar::default(),
            bound_in_the_group: false,
            brings => brings.clone(),
            brings,
            brings,
            brought,
            builders: Default::default(),
            builders: Default::default(),
            built_in_from_cache: table.built_in_from_cache.clone(),
            bytes: pf.pack.of_this_run(),
            cache: None,
            cache_unwritten,
            cache_unwritten,
            cache_unwritten: None,
            cache_unwritten: packs_unwritten,
            calls |= matches!(ast.get(node), Tm::Tactic { .. });
            caught,
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            clippy::disallowed_methods,
            continue;
            continue;
            crate::ast::Dim::Var(x) => self.mention(x, Span::at(0)),
            crate::ast::Dim::Zero | crate::ast::Dim::One => Ok(()),
            crate::ast::PatHead::Con(cs) => self.constructors(cs, at),
            crate::ast::PatHead::Def(g) | crate::ast::PatHead::As(g, _) => {
            crate::ast::PatHead::Rest => Ok(()),
            crate::ast::PatHead::Sibling(t) => self.member(*t, at),
            crate::build::Builder::nth(self.stack, nth, self.identity.clone())
            crate::carried::mark(&globals)[0],
            crate::cst::ExprId,
            crate::cst::ExprId,
            crate::elab::KernelRef::Con(c) => admit.globals.items().con_name_shared(c),
            crate::hash::TextMap::<_, Vec<Vec<_>>>::default(),
            crate::names::shown(&row.name)
            crate::names::shown(&self.here),
            crate::scope::FileId,
            crate::scope::ScopedKind::Function { .. } | crate::scope::ScopedKind::Mutual(_)
            crate::scope::Scoper::new("", &toks, &tree, file, &mut self.scope_globals, self.stack)
            dead_code,
            declaration: declaration.to_string(),
            declared: &[Declared<'t>],
            declared_private || matches!(row.kind, GlobalKind::Field { public: false, .. });
            done,
            drop(scoper);
            dropped: pf.stats.dropped,
            during: crate::report::CaughtDuring::PrintingWhatWasBuilt,
            early.absorb_copies(&print.noted().in_the_way);
            ElabError::from(ScopeError {
            entry,
            entry.admit.file,
            entry.open_what_is_shut(None);
            entry.open_what_is_shut(None);
            Entry::row_for_the_print(&self.admit, &self.scope_globals, g)
            EntryTables {
            Err(checks.bad(
            Err(e) => {
            Err(err) => {
            Err(PreludeError::Bug(e)) => return Err(OpenError::Prelude(e)),
            Err(PreludeError::Project(e)) => {
            Err(PreludeError::Refused(r)) => return Err(OpenError::Refused(r)),
            Err(self.bad(
            Err(self.bad(
            Err(self.bad(
            err: ScopeError,
            exports,
            exports,
            exports: Vec::new(),
            exports: Vec::new(),
            false => crate::print::tables_differ(&as_built, &as_read, &counts, of_the_header),
            false => Ok(()),
            false => Ok(n),
            field: None,
            fields(Some(*owner)).map(move |it| (format!("{written}.{}", it.names), it))
            fields: (it.fields.iter().map(|f| f.canonical().to_string())).collect(),
            fields_opened: None,
            fields_opened: None,
            fields_opened: self.admit.fields_opened.take(),
            file,
            file,
            file: self.admit.file,
            files.iter().any(shows)
            first
            first.get_or_insert(by);
            first.has(name)
            first.map_or("a group".to_string(), |name| format!("`{name}`")),
            first.shares_its_operator(*g) || noted.shared.sorted().any(|(_, all)| all.contains(g))
            fixities.extend(g.fixities.iter().copied());
            fixity: None,
            fixity_of_a_field: &|_| None,
            fixity_of_a_field: &|field| Entry::fixity_for_the_print(scope_globals, field),
            for (key, var) in &scope.handed {
            for (module, found) in beginnings(&whole).filter_map(|b| Some((b, available.get(b)?))) {
            for (name, var) in &scope.locals {
            for (opens, outermost) in [(&scope.opened, false), (&scope.opened_outermost, true)] {
            for (table, looked) in &level {
            for (table, looked) in &mut next {
            for (table, row, file) in MayCite::rows(std::slice::from_ref(table), globals) {
            for field in fields {
            for g in all.iter().filter(|g| !means(name, **g) && !own(**g)) {
            for g in asked.has_asked_for(table) {
            for i in &scope.globals {
            for it in scope.lent_paths() {
            for it in tables.filter(|it| !it.taken_at.is_empty()) {
            for it in things(Some(owner)) {
            for its in rows.filter(|rows| rows.len() == 1).flatten() {
            for l in &listed {
            for p in above {
            for row in &self.header.modules {
            for row in &table.modules {
            for row in alone.filter(|row| items.contains(&row.global)) {
            for row in plain.filter(|row| met.insert(&*row.table.module)) {
            for row in table.modules.iter() {
            for table in self
            for table in tables {
            form: None,
            form: Some(form),
            format!("`{}`", crate::names::shown(home))
            format!("`{}`", crate::names::shown(tk.text(row.0)))
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            found.as_ref().is_ok_and(|table| table.module == module)
            generated,
            generated,
            generated: Vec::new(),
            given_children: children.clone(),
            GlobalKind::Con { sort } => Some(sort),
            GlobalKind::Field { fixity, .. } => fixity,
            GlobalKind::Field { record, .. } => Some(record),
            globals,
            globals,
            globals,
            globals,
            group,
            group.kind,
            group_reads,
            GuestBrings::Item { .. } => self.path.len().saturating_sub(1),
            GuestBrings::Module { rename: None } if taken == self.path.len() => {
            handles: ahead.to_vec(),
            handles: entry.handles,
            handles: Vec::new(),
            has_all: shut.is_empty(),
            has_constructor: &has_constructor,
            has_constructor: &|_, _| false,
            head,
            Head::Con(cs) => self.constructors(cs, at),
            Head::Derived(it) => {
            Head::Global(g, _) | Head::FromOutside(g) => match self.global(*g, at)? {
            Head::Hole { name, .. } => name.map_or(Ok(()), |t| self.label(t, "a hole's name")),
            Head::Local(x) => self.mention(*x, at),
            Head::Opened { .. } => Err(self.bad(
            Head::Placeholder => Ok(()),
            Head::ProjOf { field, .. } => self.label(*field, "a field's name"),
            Head::Sibling(t) => self.member(*t, at),
            Head::Where(t) => {
            header: Default::default(),
            header: Default::default(),
            heads.extend(names.filter_map(|it| Some((scoper.lent_as(it)?.means, it.to_string()))));
            heads_a_whole_name: &|name| self.heads_a_whole_name(name),
            held_upto: None,
            held_upto: Some(held_upto),
            here.sort_by_key(|its| its.item);
            here: here.to_string(),
            hidden: Default::default(),
            homes,
            homes: Default::default(),
            how,
            id == first
            identity: Identity::new(),
            identity: Identity::new(),
            identity: String::new(),
            if !(best.iter()).any(|one| (one.item, &one.passes) == (it.item, &it.passes)) {
            if !all.contains(&caught) {
            if !new && early.len() == before {
            if !otherwise.iter().any(|l| l.how == how) {
            if !super::super::declares_ahead(names.toks(), g) {
            if (self.header.modules.iter()).any(|row| is_a_modules(&row.spelling)) {
            if (table.named(crate::scope::PARAMETERS).iter()).any(|it| it.global == takes) {
            if a_module && leaf.applied.as_ref().is_some_and(goes_on) {
            if alike.iter().any(same) {
            if an_operator && !terms && name != last {
            if dropped == 1 { "is" } else { "are" }
            if had.insert(module.to_string()) {
            if holds && around.is_none_or(|(least, _)| len < least) {
            if id == first && name != shown && !name.contains('.') {
            if into_itself && !self.own_syntax.is_empty() {
            if let &Tm::Let {
            if let crate::print::Gives::Items(items) = &line.gives {
            if let Err(err) = super::check_group(
            if let GlobalKind::Field { record, .. } = row_of(it.0).kind {
            if let Maker::Antt = maker {
            if let Some((name, g, kind, fixity)) = &line.brings {
            if let Some(at) = b.marker {
            if let Some(by) = makers.get(k as usize) {
            if let Some(c) = dangling {
            if let Some(err) = group.of_another(&self.identity) {
            if let Some(err) = super::level_sign(names.toks(), g) {
            if let Some(its) = ways.iter().find(|it| (it.0, &it.1) == (record, &passes))
            if let Some(may_cite) = &mut self.admit.may_cite {
            if let Some(table) = at_a_row {
            if let Some(u) = uses.iter().find(|u| u.applied.iter().any(amiss)) {
            if let Some(why) = privacy.refuses(row, declared_private, exporter) {
            if looked_for.is_empty() {
            if matches!(how, How::Again | How::Prefix) && !mended[nth] {
            if matches!(row.kind, GlobalKind::Field { .. })
            if MayCite::reached_by(table).any(|file| reached.contains(&file)) {
            if next == ways && whole == of_the_whole {
            if row(g).instance || row(g).pattern {
            if row.kind == GlobalKind::Set {
            if sealed.contains(&tok) {
            if self.blocks.entered_again_by(g) {
            if self.header.names.iter().any(|row| row.spelling == name) {
            if state[root] != 0 {
            if taken_at != row.table.taken_at {
            if wants_a_line(l) && !l.nth.is_some_and(above) && !of_the_whole.contains(&said) {
            if ways
            if with_sort == 1 { "" } else { "s" },
            if with_sort == 1 { "was" } else { "were" }
            imported,
            imported,
            imported: modules,
            imported: Vec::new(),
            imports,
            imports.push((line, found));
            imports: imports.into_iter().collect(),
            installed: (self.admit.group_reads[groups_before..].iter()).any(|g| g.installed),
            installed: false,
            installed: false,
            installed: pf.stats.installed,
            it.behind.is_none() && matches!(it.means, Lent::Refused(_)) && read(it)
            its.iter().any(|it| it == name)
            kept.applied.parameters = kept.parameters_first(&so_named);
            kept.ends_early();
            kept.group(tk, group, minted, super::group_name(tk, group), refused);
            kept.headed(&children, uses);
            kept.headed(&children, uses);
            kept.left_out(
            kept.says(words);
            kept.told = Some(crate::print::Told {
            kind,
            kind: crate::scope::ScopeErrorKind::ResourceLimit,
            kind: crate::scope::ScopeErrorKind::Scope,
            kind: if limit { Kind::NotRead } else { Kind::Refused },
            kind: scope_globals.get(g).kind,
            Kind::NotRead => OfTheWhole::NotRead,
            labels,
            lacking.retain(|it| {
            leading_nowhere: Vec::new(),
            leads_down: &leads_down,
            leads_down: &leads_down,
            leaf.applied = applied.filter(|it| in_view(&it.1));
            leaf.form != Some(LeafForm::Item)
            left_out = rows.iter().find_map(|row| {
            lent: true,
            let (.., module) = through.find(|it| it.1 == leaf.whole(text, &toks))?;
            let (begun, passed_on) = (&self.begun, self.admit.items_passed_on(&exports, None).0);
            let (declared, _, _) = usable_rows(tk, declared_of(group.scoped()));
            let (holds, len) = (
            let (minted, generated) = by_origin(names, minted);
            let (minted, generated) = super::by_origin(names, minted);
            let (module, rest) = leaf.path.split_at(dot.0);
            let (module, rest, fixity, _) = best.get(g).cloned().or_else(behind_its_owner)?;
            let (mut print, caught, held) = self.write_what_was_kept(&kept, how);
            let (mut todo, mut met) = (Vec::new(), crate::hash::Set::new());
            let (names, given) = leaf.applied.clone().expect("it is applied");
            let (names, passes) = line.leaf.applied.clone().unwrap_or_default();
            let (own, above) = g.ast.noted();
            let (rows, err, refused) = super::refused_inputs(names.toks(), declared, err);
            let (sought, given) = (
            let (usable, _, _) = super::usable_rows(tk, rows.to_vec());
            let a_module = matches!(self.header.by_line.get(k), Some((true, _)));
            let above = |nth: usize| ways[nth] == How::Refused(l.how.clone());
            let again = Some((&early, print.noted()));
            let alike = read.entry(whole.clone()).or_default();
            let all = all.map(|it| (self.behind((it.1, MOST_ROWS), given.clone(), &sought), it));
            let all = leaf.path.split('.').count();
            let all = self.modules_that_take(to, &kept.uses).into_iter();
            let all_struck = all_that_is_struck(&struck);
            let alone = rows.filter(|rows| rows.len() == 1).flatten();
            let alone_in_a_section = (alone.iter())
            let amiss = |(_, it): &(usize, crate::ast::Passes)| !it.begins_below(0);
            let an_operator = antt_text::atoms::has_a_hole(&row(g).name);
            let antts_own = crate::matter::internal::Finding::StatedImportNeitherLoadedNorRefused {
            let applied = at.as_ref().map(|it| (it.0, joined(&it.1)));
            let as_a_module = Unmarked::of(name);
            let at = (g.declared_names().first())
            let at = ast.span(r);
            let at = leaf
            let at_a_row = match &u.brings {
            let at_given = |passes: &crate::ast::Passes| passes.at(table.takes_in_all(), &given);
            let bare =
            let bare = (!a_line_brings(row.global)).then(|| row.spelling.clone());
            let before = early.len();
            let before = found.len();
            let behind = format!("{}{}", super::PRIM_PREFIX, row.spelling);
            let behind_its_owner = || {
            let behind_its_type = !best.contains_key(g);
            let below = |from: &ModuleExports, row: &crate::scope::ModuleRow| {
            let beneath = (self.imported.iter().map(|m| m.name.as_str()))
            let brought = self.uses.iter().filter_map(|u| match &u.brings {
            let bug = BlocksSoFar::refusal(tk, &declared);
            let calls = calls && !scope.under_instances_always;
            let caught = crate::report::Caught {
            let con = GlobalKind::Con {
            let declared_private = rows.filled(g).is_some_and(|row| row.private);
            let dot = leaf
            let exporter = by.as_ref().map(|by| by.module.as_str());
            let file = match around.map_or(0, |it| it.block_in(below)) {
            let file = self.admit.file;
            let first = antt_text::show::first_name(&it.names);
            let first = heads.get(antt_text::show::first_name(&name));
            let first = rows.next();
            let found =
            let found = ([true, false].into_iter())
            let found = crate::matter::scope::Finding::CommentThatNoPrintCouldHold {
            let found = crate::matter::scope::Finding::NoPlaceToReadATerm {
            let found = match super::had_by_name(|m| available.get(m), &line.module) {
            let free = (first.clone().into_iter().chain(rows))
            let g = group.scoped();
            let gives = if found.is_empty() || found.iter().any(|it| marked(it.item)) {
            let GlobalKind::Con { sort } = row.kind else {
            let globals = crate::scope::Looks::new(scope_globals, &entry.admit.looked_at);
            let goes_on = |(names, it): &(usize, _)| (1..all).contains(names) && in_the_header(it);
            let group = of.and_then(|g| declared_by.get(&g));
            let GuestBrings::Syntax { name, rename } = &u.brings else {
            let has = |it: &(_, _, String, _)| (it.0, &it.1) == (g, &passes);
            let has_a_way = |g: GlobalId| {
            let has_its_try = |l: &Listed| {
            let head = head.filter(|_| named.insert((it.means, &it.fields)));
            let head = head.unwrap_or(OpenedFrom::Lent);
            let head = match (*lent, name.split_once('.')) {
            let head = match it.means {
            let held = self.led_to(globals, asked);
            let hidden = outer || g.private;
            let how =
            let how = "a record's pattern has not as many labels as parts";
            let how = "as it is printed the module takes another number of levels";
            let how = (&ways[..], &of_the_whole[..], &all_struck);
            let import = self.imports.iter().find(|it| it.0.module == path[..cut])?;
            let in_scope = |k: usize| through.get(k).is_some_and(Option::is_some);
            let in_the_header = |it: &crate::ast::Passes| {
            let into_itself =
            let is_a_modules = |module: &Unmarked<'_>| crate::scope::takes_the_name(name, module);
            let its =
            let kind = match d.kind {
            let kind = row_of(row.global).kind;
            let known = r.at.is_a_place_of(&text.src, entry.handles.len());
            let lacks = |g: &GlobalId| !has_a_way(*g) && (!last || noted.shut.contains(g));
            let last = it.path.rsplit('.').next().unwrap_or_default();
            let last = line.path.rsplit('.').next().unwrap_or(&line.path);
            let last = path.rsplit('.').next().unwrap_or(&path);
            let last = rest.rsplit('.').next().unwrap_or_default();
            let leaf = &kept.uses[k];
            let leaf = UseLine {
            let left_out = left_out.map(named);
            let line = ImportLine::new(&**module, *at);
            let listed = self.read_and_put_back(&kept, &held, &print.text);
            let marked = |g| self.admit.table.whether_it_waits_or_not(g).instance;
            let minted = (minted, self.admit.fields_opened.clone());
            let minted = crate::scope::enter_unscoped(tk, &mut self.table, FileId(0), &usable);
            let minted = refuse(
            let module = (self.header.modules.iter())
            let module = (table.module.as_str().into(), path);
            let module = kept.uses.iter().find(stated).map_or(module, |it| &it.path);
            let module = module.characters();
            let module = Vec::from_iter(line.leaf.path.split('.').take(names)).join(".");
            let mut all = self.admit.caught.borrow_mut();
            let mut beginnings =
            let mut dangling = None;
            let mut free = |path: &str| {
            let mut here = Vec::from_iter(&found[before..]);
            let mut known = constructors.borrow_mut();
            let mut looked_for: crate::hash::Set<GlobalId> = Default::default();
            let mut next = Vec::new();
            let mut next: Vec<How> = ways.iter().map(stays).collect();
            let mut own = (self.exports.iter().rev()).take_while(|row| row.global.0 >= from);
            let mut print = print.done();
            let mut rows = path[cut..].split('.').skip(1);
            let mut rows = turns[1..].iter().flat_map(|it| &it.1).flat_map(|table| {
            let mut rows = Vec::new();
            let mut scoper = crate::scope::Scoper::new(
            let mut tables = imports.iter().filter_map(|it| it.1.as_ref().ok());
            let mut texts = names.map(|row| format!("{}.{rest}", row.spelling.characters()));
            let mut through = kept.applied.through.iter();
            let mut todo = vec![g];
            let mut value = match *lent {
            let mut whole = Vec::new();
            let name = crate::names::shown(self.tk.text(*t));
            let name = crate::names::shown(self.tk.text(*t));
            let name = crate::print::first_free(last, &|it| taken.contains(it));
            let name = leaf.rename.as_ref().map_or(last, |name| name.canonical());
            let name = line.rename.as_ref().map_or(last, Name::canonical);
            let name = name_for(named, given, (&mut lines, &mut taken));
            let name = row.spelling.characters();
            let named = (module, self.module_at(module).unwrap_or(module));
            let named = (self.header.names.iter())
            let named = |x: &ImplicitBinder| {
            let names = (self.globals.iter().map(|i| i.spelling.as_str()))
            let names = (self.header.modules.iter()).filter(|row| row.table.module == module);
            let names = leaf.path.split('.').count();
            let names: Vec<_> = (u.path.iter()).map(|n| n.canonical()).collect();
            let nearer = super::tree::Nearer {
            let noting = |path: &str| scoper.by_the_mounts(path);
            let nth = self.builders;
            let one_has_its_try = listed.iter().any(has_its_try);
            let opened = &self.admit.opened_late;
            let own = |of: &str| begun.iter().any(|m| m == of);
            let parsed = crate::parse::parse_term(src, &toks, stream.end(), self.stack)?;
            let parts = Let {
            let path = crate::token::name_spelled(&leaf.path);
            let path = format!("{module}.{rest}");
            let place =
            let plain = !crate::print::in_force(last, it.fixity);
            let plain = (table.modules.iter()).filter(|row| row.table.taken_at.is_empty());
            let plain = antt_text::atoms::canonical(&whole);
            let plain = Unmarked::of(name);
            let r = crate::ast::TmRef(k);
            let read = scoper.guest_use(u, Span::default()).map_err(|e| {
            let refusal = crate::plugin::Refusal::new(line.at, refused);
            let refusal = match available.get(&line.module) {
            let refused = crate::message::ImportRefused {
            let refused = crate::message::ImportRefused::new(first, Some(from), why);
            let rename = (name != last).then(|| Name::of_canonical(&name).ok());
            let row = row_of(*g);
            let row = self.global(*c, at)?;
            let rows = (self.begun.iter()).map(|m| (format!("{m}."), self.admit.decls.as_slice()));
            let rows = it.table.names.chunk_by(|a, b| a.spelling == b.spelling);
            let rows = match ast.get(node) {
            let rows = self.prim_exports.names.iter().chain(&self.header.names);
            let rows = table.names.chunk_by(|a, b| a.spelling == b.spelling);
            let said = said_of_the_whole(l);
            let same =
            let shape = crate::plugin::shape(rename.as_ref().unwrap_or(name))?;
            let shared = |own: &str| noted.shared.sorted().any(|(name, _)| name == own);
            let shelved = || {
            let shelves = &self.admit.table.common;
            let shows = |file| table.other_files(&file_of).binary_search(file).is_ok();
            let so_named = |g| row(g).name == crate::scope::PARAMETERS;
            let Some(((module, declared), (rest, fixity, passes), given)) = found else {
            let Some((found, (path, table))) = all.rev().max_by_key(|it| it.0.len()) else {
            let Some(d) = declared.iter().find(|d| d.name.tok() == tok) else {
            let Some(row) = self.scope_globals.entry(id) else {
            let Some(table) = opened.views.held().whole.get(&k).cloned().flatten() else {
            let sought = (wanted.iter()).filter(|it| it.1.steps().first() == Some(&step));
            let span = if known { r.at } else { Span::at(0) };
            let spelled = print.spelled_by_group();
            let stated = (self.imports.iter()).filter_map(|(line, found)| {
            let stated = |it: &&UseLine| it.form != Some(LeafForm::Item) && brings(it, &name);
            let stays =
            let stays = |how: &How| match how {
            let step = antt_text::show::Step::Terms(by.0);
            let steps = it.steps().iter().cloned();
            let table = match ModuleExports::seen_whole_from(&table.module, &self.module) {
            let table = rows.try_fold(import.1.as_ref().ok()?, |table, name| {
            let tables = self.imports.iter().filter(|_| !syntax.is_empty());
            let tables = self.imports.iter().filter_map(|(_, it)| it.as_ref().ok());
            let tables = table.modules.iter().map(|row| &row.table).chain([&table]);
            let taken_at = crate::ast::over_bounds(&row.table.taken_at, &bounds);
            let terms = passes.rows().next().is_some();
            let through = first.map(|var| g.parameter(*var));
            let tk = names.toks();
            let tm = ast.get(r);
            let toks = crate::layout::layout_term(src, toks)?;
            let toks = crate::token::lex_stretch(src, at, &syntax, lines, guests)?;
            let u = u.by_names(&self.admit.table.home.mounts, noting, &self.module)?;
            let wanting = matches!(available.get(&line.module), Some(Err(_)));
            let what = super::bug_sentence(payload)
            let whole = antt_text::atoms::canonical(&whole);
            let whole = u.whole();
            let why = "a bundle lists nothing (`Group::unfold`), or has levels or a fixity";
            let why = "a name is given a level that is missing, or that names a level parameter which this group lacks";
            let why = "a name takes its arguments from a `let` behind another step";
            let why = format_args!(
            let why = format_args!("two level parameters are named `{name}`");
            let why = WhyNot::no_such_beginning(first, antt_text::show::first_name(from), true);
            let yields = |k: usize, near: bool| {
            level = next;
            line.form != Some(LeafForm::Item)
            lines.push(crate::print::Giving { by, module, gives });
            lines.push(Line {
            listed.push(here(name, head, it.fields.clone(), through.flatten()));
            looked_for.extend(sought.sorted().copied().filter(lacks));
            made: pf.stats.made,
            Maker::Antt => (
            Maker::FrontEnd => (
            Maker::FrontEnd.malformed(
            match &g.kind {
            match &g.kind {
            match (&named.map(|row| row.global).collect::<Vec<_>>()[..], module) {
            match b.name {
            match c {
            match l {
            match of_sort.insert(sort, (c, &row.name)) {
            match p {
            match p {
            match p {
            match part {
            match part {
            match row.passes.is_empty() {
            match scoper.lent_as(first).is_some() || scoper.is_lent_alone(first) {
            match tm {
            matches!(
            matches!(&group.kind, crate::scope::ScopedKind::Open { names, .. } if names.is_empty());
            matches!(it.steps().first(), Some(antt_text::show::Step::Levels(_)))
            may_cite.write_down(globals, &entry.asked);
            means: &means,
            means: it.means,
            mended.fill(true);
            message: format!(
            message: message.into(),
            message: why,
            minted,
            minted,
            minted: Vec::new(),
            mod_lines: None,
            module,
            module,
            module: false,
            module: it.module.clone(),
            module: module.into(),
            module: module.to_string(),
            module: pf.pack.module().to_string(),
            module: self.module.clone(),
            module: text.name.clone(),
            module: true,
            module[end..]
            modules,
            modules: crate::scope::ModuleRows::new(modules),
            ms.iter().for_each(|m| levels(m, out));
            mut decls,
            mut table,
            name,
            name,
            name: it.name.clone(),
            name: THE_MODULE.to_string(),
            name_at: None,
            named_with_no_line: super::prelude::named_with_no_line(&available),
            named_with_no_line: super::prelude::named_with_no_line(available),
            names,
            names: &NameTable<'_, 't>,
            names: &NameTable<'_, 't>,
            names: dotted(&it.names),
            namespaces,
            namespaces: Default::default(),
            namespaces: Default::default(),
            natives: native_exports,
            new = false;
            next += 1;
            nlevels += *own as usize;
            node: row.table.module.as_str().into(),
            node: row_of(row.global).whole,
            nodes.keep(module, None, Vec::new(), std::iter::empty());
            nodes: None,
            nodes: Some(loaded),
            NoKey::Unbound(_, at)
            None => leaf.path.rsplit('.').next() == Some(name),
            None => of_the_header && !own.contains(&g),
            None => Ok(()),
            None => std::mem::take(shut).into_iter().collect(),
            None => written.push((names.of_token(tok), g)),
            None => {
            None => {}
            None,
            noted.whole.contains(g)
            noted: Vec::new(),
            noted: Vec::new(),
            nth: None,
            of_prim: &of_prim,
            of_prim: &of_prim,
            Ok(())
            Ok(())
            Ok((toks, parsed))
            Ok(Arc::clone(&self.prim_exports)),
            Ok(Arc::clone(&self.prim_exports)),
            Ok(minted) => return (minted, None),
            Ok(p) => p,
            Ok(parsed) => parsed,
            Ok(spellings.iter().map(|it| !scoper.spoken_for(it)).collect())
            opened_for_nothing,
            opened_for_nothing,
            opened_for_nothing,
            opened_for_nothing: Vec::new(),
            openee,
            OpenError::Name(why) => write!(f, "cannot open the module: {why}"),
            OpenError::Prelude(e) => write!(
            OpenError::Project(why) => f.write_str(why),
            OpenError::Refused(r) => r.fmt(f),
            opens: Vec::new(),
            opens: Vec::new(),
            operator: false,
            opts,
            otherwise.push(Listed {
            out.push(row);
            own += 1;
            own,
            own: (whole.ends_with(&row.name))
            own_axioms,
            own_syntax: (text.plugin.as_ref())
            own_syntax: Vec::new(),
            p.there_only
            pack: pool.take(module),
            packs_unwritten,
            Part::Group {
            Part::Group { group, minted, .. } => Some((&**group, &minted[..])),
            Part::LeftOut(..) | Part::Said(_) | Part::EndsEarly => None,
            passes: crate::ast::over_bounds(&it.passes, &bounds),
            path,
            path.clear();
            path.push((root as u32, false));
            path: &|module| self.path_for_a_line(module, uses),
            path: (std::iter::once(library).chain(self.path[taken..].iter().cloned())).collect(),
            path: admit.table.home.mounts.written(&leaf.path).into_owned(),
            path: path.into(),
            path: vec![name],
            pattern: row.pattern,
            places: self.places.iter().skip(taken - 1).copied().collect(),
            places: Vec::new(),
            plugins: plugins.clone(),
            plugins: resolve.plugins(),
            Prelude {
            prim,
            prim: Arc::clone(&prim_exports),
            prim_exports,
            prim_exports: Arc::clone(prim_exports),
            printed,
            printing.again(early, last);
            printing.brings_applied(name, *g, *kind);
            printing.header(&rows, &kept.children, &uses, &in_scope, &own);
            printing.matches(&row.spelling, marked(row.global));
            printing.module_line(&rows, first);
            printing.the_whole_does_not_read_back(said);
            printing.writes(*g, text);
            printing: None,
            printing: printer.then(Default::default),
            private_links: Vec::new(),
            public,
            reach: Default::default(),
            reached: tables.iter().flat_map(|t| MayCite::reached_by(t)).collect(),
            read?;
            reason = "asked between modules or groups, never inside a group's elaboration"
            reason = "it decides how an own item is written, which Recorder::written lists with its answer"
            reason = "of the rows of the module's own table: each is its own, or came out of another module's table by a `use` line, which asked for it"
            reason = "read by the tests' driver, which is antt's scope checker"
            reason = "the build's own table: it goes with the build, which every cached file states"
            reason = "the build's own table: it goes with the build, which every cached file states"
            reason = "the module's own table, in the making"
            reason = "the prelude's table, which moves only with the build"
            reason = "the session of the tests that elaborates nothing, over a table of its own: no cache"
            record: Some(record),
            record_info: false,
            recording,
            recording: None,
            recording: None,
            RecordingSession {
            records: recording.map_or(Vec::new(), |(_, done)| done),
            refused,
            refused,
            refused: Option<ScopeError>,
            refused: Some(bug),
            rename,
            rename: (leaf.rename.clone()).or_else(|| {
            rename: None,
            rename_at: None,
            rename_at: None,
            report: ModuleReport {
            reports,
            reports: self.admit.decls[before..].to_vec(),
            reports: self.admit.decls[before..].to_vec(),
            reports: self.admit.decls[before..].to_vec(),
            reports_from: Vec::new(),
            reports_from: Vec::new(),
            resolve,
            rests_on = (self.admit).axioms_under_its_own(from.1, &own, &passed_on);
            return Default::default();
            return Err(crate::plugin::Refusal::new(at, refused));
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(OpenError::Name(format!(
            return Err(ScopeError::of(
            return Err(ScopeError::of(at, found));
            return Err(ScopeError::of(Span::default(), found).into());
            return Err(ScopeError::of(Span::default(), found).into());
            return Err(self.bad(
            return Err(self.bad(
            return Err(self.bad(
            return Err(self.bad(
            return Err(self.bad(
            return Err(self.bad(at, "a constructor's candidate set is empty"));
            return Err(self.bad(at, why));
            return Err(self.bad(at, why));
            return Err(self.bad(self.tk.span(*t), why));
            return Err(self.bad(self.tk.span(*t), why));
            return Err(self.bad(Span::at(0), how));
            return Err(self.bad(Span::at(0), why));
            return Err(self.too_deep(
            return false;
            return false;
            return None;
            return None;
            return Ok(());
            return Ok(false);
            return Ok(false);
            return Ok(self.clone());
            return ScopeError {
            return self.refused_whole(bug);
            return Some(crate::scope::a_declaration_wants_a_name_that_is_a_row(
            return Some(crate::scope::declared_already(tk.text(*tok), tk.span(*tok)));
            return Some(err);
            return Submitted {
            return true;
            return true;
            return true;
            return true;
            return;
            return;
            return;
            return;
            return;
            return;
            rooted,
            row(g).pattern
            row.table.taken_at.is_empty() || plain.iter().any(|it| it == name)
            row: &row_of,
            row: &row_of,
            rows.into_iter()
            rows.push((None, how.to_string()));
            rows: &[(crate::token::TokIx, GlobalKind, Option<crate::span::Span>)],
            scope_globals,
            scope_globals: std::mem::take(scope_globals),
            ScopedKind::Data(d) => {
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Function { name, ty, clauses } => {
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Mutual(members) => todo.extend(members),
            ScopedKind::Mutual(ms) => {
            ScopedKind::Open {
            ScopedKind::Open { names, .. } => declared.extend(names.iter().map(|it| it.name)),
            ScopedKind::Record(r) => declared = vec![r.name],
            ScopedKind::Record(r) => r.fields.iter().map(|(t, _)| *t).collect(),
            ScopedKind::Record(r) => {
            ScopedKind::Ruleset { .. } | ScopedKind::Open { .. }
            ScopedKind::Ruleset { name, list } => {
            scoper.brings_nothing = true;
            scoper.guest_use(&u, at).map_err(Refusal::from)
            scoper.lent_as(names).is_some_and(|it| {
            sealed.extend(group.declared_names());
            sealed: Default::default(),
            sealed: Default::default(),
            sealed: self.sealed.filtered(|_| true),
            self.admit
            self.admit.file,
            self.admit.file,
            self.admit.globals.lookup_data(p).is_some()
            self.admit.looked_at.absorb(scoper.looked_at());
            self.admit.table.declares_by_now(name)
            self.admit.table.home = antt_text::show::Home {
            self.as_a_text_would_have_it(g)?;
            self.asked.absorb(scoper.asked());
            self.asked.hands_over(&row.table);
            self.asked.hands_over(table);
            self.asked.hands_over(table);
            self.bad(
            self.binders(bs)?;
            self.builders = nth.saturating_add(1);
            self.cof(&f.cof)
            self.cof(&t.cof)?;
            self.export(tk, group.scoped(), &minted);
            self.exports.iter().map(|row| row.global).collect();
            self.exports.push(crate::scope::Import {
            self.exports.push(crate::scope::Import {
            self.global(*unfolded, *at)?;
            self.header
            self.hears_of_tickets(names.toks());
            self.imports.in_words[line].1 = Ok(Arc::clone(&table));
            self.imports.lines[line].1 = Ok(Arc::clone(&table));
            self.in_the_scope(names, at, scope, |scoper, e| {
            self.lines_of_the_prints_own(&first, (&kept.uses, &kept.applied.written_plain));
            self.mention(crate::ast::BinderId::unpacked(x), at)?;
            self.mint(names, &rows, None)
            self.mint(names, &rows, refused)
            self.naming.entry(name.clone()).or_insert(self.lines.len());
            self.opens.push((*record, *value));
            self.print_leaves_out(tk, &minted, "it enters a `mod _` block again", None);
            self.refused.push((declared.to_vec(), err));
            self.roots(bs.iter().map(|b| &b.ty), &g.ast)?;
            self.span(*at)?;
            self.span(at)?;
            self.span(f.cof_span)?;
            self.span(self.tk.span(t))
            self.span(t.cof_span)?;
            self.stack,
            self.stack,
            self.submitted.push(group.clone());
            self.table.entries.get(g.0 as usize)
            self.table.push(GlobalEntry {
            self.tok(t.dim)
            self.walk_for_the_print(kept, &[], &Default::default(), None, how);
            self.went_by.borrow_mut().insert(file);
            sets: Vec::new(),
            sets: Vec::new(),
            shared: &noted.shared.sorted().collect::<Vec<_>>(),
            shares_its_name: &shares_its_name,
            shares_its_name: &|_| false,
            shut: Default::default(),
            Some(&*table.module)
            Some((_, g)) => Err(self.bad(
            Some((_, g)) if !g.given && g.hint_len as usize == g.text.len() => Err(self.bad(
            Some((nth, _, printed)) => *printed && !listed.contains(nth),
            Some((refusal, wanting.then(|| line.module.clone())))
            Some(_) => {
            Some(crate::print::Wanted {
            Some(crate::token::SyntaxImport {
            Some(err) => {
            Some(here(name.clone(), head, Vec::new(), None))
            Some(it) if it.kind == crate::scope::ScopeErrorKind::ResourceLimit => {
            Some(may_cite) if !may_cite.lets_through(row.site.file, file_of) => Err(self.bad(
            Some(module) => (module.rmatch_indices('.').map(|it| &module[..it.0]))
            Some(n) => generated.push((n, g)),
            Some(rename) => rename.canonical() == name,
            sort_dropped = !usable(row.0);
            sought.extend(owner(*g));
            sought.insert(*g);
            span,
            span: at,
            span: Span::at(0),
            span: tk.span(t),
            Span::at(0)
            Span::at(0),
            Span::at(0),
            src,
            stack,
            stack,
            stack: self.stack,
            stack: self.stack,
            start_over,
            stated,
            stated: &stated,
            std::iter::successors(Some(path), |b| Some(b.rsplit_once('.')?.0))
            stopped,
            stream,
            struck.iter().flatten().cloned().collect()
            Submitted {
            super::bug_sentence(payload).unwrap_or_else(|limit| std::panic::resume_unwind(limit));
            super::hold_the_rows_to_the_kernel(&self.admit.globals, from.0, rows);
            super::import_prelude(&mut scoper, &self.prim_exports);
            super::PRIM_MODULE_NAME.to_string(),
            super::PRIM_MODULE_NAME.to_string(),
            super::Road::Alone,
            syntax: Vec::new(),
            table,
            table,
            table.items_so_far(&globals),
            table: std::marker::PhantomData,
            table: std::marker::PhantomData,
            table: std::marker::PhantomData,
            tables,
            tables.map(Arc::clone).collect(),
            taken.extend(crate::elab::parts_of(&name).map(str::to_string));
            taken.insert(name.clone());
            taken: &taken,
            taken_at: Default::default(),
            takes: self.levels_of_the_line(),
            term = g.let_(parts, at);
            TestFault::default(),
            text,
            text: row.spelling.as_str().into(),
            text: row.spelling.characters().into(),
            texts.any(|text| admit.covered.contains(&text))
            then(&mut scoper, e)
            through,
            tk.span(*both),
            tk.span(twice[0]),
            tk: kept.toks(),
            tk: Toks::new("", &none),
            tm.for_each_ref(&mut |c| {
            Tm::Head(Head::Where(t))
            todo.extend(
            todo.extend(parts.drain(..).map(|part| (part, Vec::new())));
            together.extend(free.or(first));
            told = Some(match told {
            told_of_telescopes: Vec::new(),
            told_of_telescopes: Vec::new(),
            true => Err(self.bad(
            true => scope.around(names, g, n, at),
            true => Vec::new(),
            under,
            under: 0,
            unfoldable,
            use crate::matter::scope::MadeARow;
            vec![Listed {
            Vec::from_iter(steps.filter(|it| matches!(it, antt_text::show::Step::Terms(_))))
            Vec::new(),
            waits_on: waits_on.flatten(),
            walked,
            ways.push((
            ways.push((g, passes, name, fixity));
            ways: Ways::new(items.chain(modules).chain(of_the_prelude).collect()),
            went_by.retain(|file| !held.contains(file));
            went_by: Default::default(),
            went_down.retain(|file, _| !held.contains(file));
            went_down: Default::default(),
            what,
            while let Some((k, entered)) = path.pop() {
            while let Some(g) = todo.pop() {
            while let Some(t) = todo.pop().filter(|t| (t.0 as usize) < g.ast.len()) {
            whole.unwrap_or_else(|| format!("{}{}", row.home.as_deref().unwrap_or(""), row.name));
            whole: true,
            whole: whole.into(),
            whole_types: None,
            why,
            with_sort += 1;
            {
            {
            {
            {
            {
            {
            | NoKey::BoundUnderItself(at),
            | NoKey::NoListOfArguments(at)
            | NoKey::UsesABlank(at)
            | Tm::OpApp {
            |(module, declared): (&str, &str),
            |b: &crate::scope::ModuleId| self.left.contains(b) || self.open[shared..].contains(b);
            |it: &&Path<'t>| (scoper.lent_as(&it.names)).is_some_and(|so| so.means == it.means);
            |of| (usable.clone()).filter(move |it| it.fields.is_empty() && it.behind == of);
            |public: bool, unfold: bool| (public || unfold) && kept.applied.as_a_line.is_none();
            |viewer: &str| home.is_some_and(|home| ModuleExports::seen_whole_from(home, viewer));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = tm
            } => out.push((ast.span(r), *t)),
            } => Some((group, minted, fields, name)),
            } => {
            } else if a_module && at.is_some() && !leaf.applied.as_ref().is_some_and(stays) {
            } else {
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
            })
            })
            })
            }),
            }),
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
            })?;
            })?;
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
            };
            };
            };
            };
            }]
        !self.has_all
        !table.home.mounts.hide(name)
        #[cfg(test)]
        #[cfg(test)]
        #[cfg(test)]
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(
        #[expect(clippy::disallowed_methods, reason = "this is the print")]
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
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.admit.key_prefix
        &self.group
        &self.identity
        &self.imports.in_words
        &self.lines
        &self.prim_exports
        &self.scope_globals
        (all, of_telescopes)
        (at, nlevels): (Span, usize),
        (behind
        (declared, marked): (&[Declared<'t>], bool),
        (declared.iter())
        (first.filter(|it| it.0.module == crate::scope::ModuleId::OF_THE_LINE)).map_or(0, |it| it.1)
        (g.fixities.iter()).try_for_each(|(t, _)| self.label(*t, "the name in a fixity"))?;
        (g.levels.iter()).try_for_each(|t| self.label(*t, "a level parameter's name"))?;
        (imports.iter())
        (imports.iter().filter(|it| is_shut(&it.0).is_none())).find_map(|(line, found)| {
        (kept.applied.ways, kept.applied.lines) = (ways, lines);
        (labels.iter()).try_for_each(|label| self.label(*label, "a field's name"))
        (lines.iter().flat_map(|u| &u.applied)).any(|it| it.1.is_same())
        (listed, variables, others)
        (own, shut): (crate::scope::FileId, Vec<crate::scope::FileId>),
        (path.iter().map(Name::canonical).collect::<Vec<_>>()).join(".")
        (print, caught, held)
        (printing, caught, printed)
        (scoper, g): (&crate::scope::Scoper<'_, 't>, &crate::build::Group<'t>),
        (self.admit).fields_ahead(names.toks(), &mut self.scope_globals, so_far)
        (self.admit).open_late(modules, &mut self.scope_globals);
        (self.admit.cx()).fault_here(super::FaultAt::Printing, THE_MODULE);
        (self.entry.as_ref().is_some_and(|made| made != entry)).then(|| {
        (self.handles).extend_from_slice(&all[self.handles.len().min(all.len())..]);
        (self.header.names, self.header.modules) = (names, modules);
        (self.imported.iter().chain([&self.report]))
        (self.imports[line].1.as_ref().err()).filter(|_| !self.imports.shut.contains_key(&line))
        (self.path.iter().map(Name::canonical).collect::<Vec<_>>()).join(".")
        (table, most): (&ModuleExports, usize),
        (term, at): (&crate::build::Node, Span),
        (uses, plain): (&[UseLine], &[String]),
        (ways, of_the_whole, struck): HowToWrite<'_>,
        (ways, taken): (
        )
        )
        )
        )
        )
        )
        )
        )
        ) -> Result<R, crate::plugin::Refusal>,
        ) -> Result<R, crate::plugin::Refusal>,
        ) -> Submitted<'t> {
        ) -> Submitted<'t> {
        ) = match prelude_over(&mut scope_globals, (&opts, Some("")), resolve) {
        ))
        )),
        )),
        )),
        )),
        ));
        ));
        ));
        ));
        ));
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
        )]
        )]
        )]
        )]
        )]
        )]
        )]
        )]
        *checks.by.borrow_mut() = plugin_around(group, at);
        *scope_globals = entry.scope_globals;
        ..Default::default()
        .chain([module])
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .expect("the test's group mentions a global");
        .filter(|(_, c)| *c == '.')
        .filter(|m| m.ix() < n && tk.is_a_place(tk.span(*m)))
        .find(|k| {
        .find_map(|t| Some((*t, crate::names::no_level_name(tk.text(*t))?)))
        .map(std::sync::Arc::clone)
        .map(|(_, by)| by)
        .map(|(i, _)| &module[..i])
        .map(|(module, at)| {
        .map(|(t, why)| ScopeError {
        .map(|d| {
        .map(|g| g.name.as_str())
        .named(&self.module);
        .named(self.begun.last().unwrap_or(&self.module))
        .or(first)
        .read_once_with(told.and_then(|t| t.mod_lines.clone()).unwrap_or_default())
        .with_given_children(
        .with_heads(heads)
        .with_homes(told.map_or_else(Default::default, |t| Arc::clone(&t.homes)))
        .with_lines(lines)
        .with_loaded(Arc::new(available))
        .with_loaded(Arc::new(available))
        .with_mentioned(mentioned)
        .with_modules_begun(begun)
        .with_mounts(self.admit.table.home.mounts.clone())
        .with_mounts(self.admit.table.home.mounts.clone());
        .with_plugins(self.plugins.clone())
        .with_plugins(self.plugins.clone())
        .with_private_links(told.map_or(Vec::new(), |t| t.private_links.clone()))
        // (a `mutual` block of none declares nothing, and `mutual` with nothing under it is no text)
        // (a binder of the text hides the paths behind its name; a path is then given up in the whole term)
        // (a built-in module's file)
        // (a field that passes terms stands behind its record)
        // (a group that the session did not take has its rows too, and no print)
        // (A group whose try no reading has borne out is written as it was at first, and what was struck for it is free again.)
        // (a group, and whether a block round it is private)
        // (A header that was refused as it was built is refused as it is read, maybe in the loader's words, which are no part of a print. Such a print is the header
        // (A line has brought in the module's own syntax. A use of it hands the plug-in the tables of the stated imports, as what the
        // (A line that does not say its form is written in the form of what that very line brought. It may have brought a module and an item, and a text needs a line for
        // (A module of an import graph has its home from the graph. For any other, beneath it are what the import
        // (A module that a plug-in fills lends its own syntax to the terms of its own text: a leaf may
        // (A name that passes levels cannot write the module's items at other levels. It is left empty, so they get the whole path; a plain name sorts last and wins.)
        // (a name under which the tree has several is to be brought for them all, so it is nobody's own)
        // (a note that is told only beside a refusal at its own place is kept for each place)
        // (A refusal may rest on a plug-in's word on where a use of its syntax ends. The leaves that hold this module to the exporter's table are read later, so every import's table counts.)
        // (a refusal that names no declaration is told to no admitter: a fixity line's, say)
        // (a row does not say which of the entry's modules it is of: it counts for each)
        // (a term inside a body is lexed with the same syntax in force: `Scoper::syntax_term`)
        // (A text cannot apply a module and bring one below it in the same line. In a block such a line is written with no levels, so the names behind it pass none.)
        // (a work list, not a recursion: patterns nest as deep as the program writes them)
        // (a work list: a front end may nest `+` and `⊔` as deep as it likes)
        // (after the table is made: making it may look at rows)
        // (an `open` that is found wrong, or has a hole, is reported; one that is right is not)
        // (an imported module's name is one that no type here may have, as a begun module's is; so is
        // (an operator's name first, which can write every form)
        // (and of those that only this module and the modules below it may unfold)
        // (as [`super::print_modules`] does when its session is over)
        // (as `Scoper::check_fresh` does for a text, except that a built module's constructor does not share a name with its header's)
        // (At other levels an item behind a row that applies its module is written by its whole path, and a loader fetches the module if that path leads to it,
        // (by import: what lies behind it, at its own levels)
        // (by the mounts; a library's own line brings it under its name)
        // (each module has a text of its own)
        // (each node with the names that are given to it in `⦃ ⦄`)
        // (else by the stated line that brings it)
        // (for an item with no way, the first walk did not look for a path through another module: `Pen::by_the_best_way`)
        // (from the last node down: the scope checker pushes a term after its parts, so one walk
        // (how a path through `module` at `given` begins: a stated name, else the module's path, else a new line's name)
        // (if a module's name begins it, that is given up: the print goes another way, or behind `package`)
        // (in a block a line takes no mark, so such a line is written with no levels)
        // (Into a plug-in's modules only for what has no other way: they can be very many. Last, from the modules that the stated lines bring, which a line may have reached through a row.)
        // (its names are declared all the same, as the scope checker declares a refused group's)
        // (its names: a row that waits for its kernel item has them)
        // (level by level; a module is gone into once, by the first way that leads to it. The first kind has said no to the stated files)
        // (no editor's products for a module made this way, nor for its imports' loading)
        // (node, whether its parts were pushed already)
        // (nothing of a module made this way goes to the cache directory: the session's options with
        // (of one module the name below says all)
        // (Of the lines too: a leaf may come with a term unstated, and go the way that a line went.)
        // (one that gave way to the same sentence of the group's own is not told yet)
        // (only the expected data type tells candidates apart, so of two of one type the second could never
        // (recurses once for each level of `where`-block nesting)
        // (Respelling one name may bring another in the way. The group of what is still hidden after the last walk is left out.)
        // (so that what antt shows of the module writes an item as a text with this header would)
        // (the `unfolding` line, a function's or a `mutual` block's: what it names is cited as what a term names is)
        // (the elaborator finds a member by its token, whatever other token has its text)
        // (the kernel refuses a second item of one name, but it holds no rule set)
        // (The last two turns also go through applied modules. A name that passes arguments serves only for unfolding, or before a constructor.)
        // (The list also serves the prints outside this term, where the variable may be missing: so no declaration is written behind one, and a field only behind a parameter of the blocks.)
        // (the module, the rest of the path, the fixity that the row gives, whether it gives the right to unfold), the best so far for each item
        // (the names that the module's groups declare or open, but for generated ones, which the print spells as it likes)
        // (the place itself may be what is wrong: report at the start of the text then)
        // (the print goes through all their tables)
        // (the table is gone through once for a type)
        // (What antt's own scope checker made of a text was held to privacy there, through the tables.)
        // (What is recorded of a spelling says which module or global its rows denote, and whether they are `pub`. A look that was asked
        // (what the kernel holds no name for: as it would have named it)
        // (what was looked at on the way is no group's read, whether or not the term uses it, and whether or not it was refused)
        // (what was told to the net as a group's refusal is among these too)
        // (whatever came of it: the table's owner goes on to mint names of its own)
        // (where the first line stands whose path begins so)
        // (where the scope has nothing under a name of the prelude, the term means the prelude's item, also if the module declares that name)
        // 0: not seen; 1: being walked (on the path from a root); 2: done
        // a constructor or a field may have no row where its type has one
        // A group that does not read back as it was built may owe that to a name that the print chose. So it is tried once more ([`How::Again`]): what it spelled is struck, and
        // all is written and read again under the next names of the supply. If that does not mend it, what was struck for it is free again, so
        // already, as by a term that antt read for the plug-in, adds nothing.)
        // and the line that says that the module stopped; why is in the module's report.)
        // be meant; no text puts two under one spelling: `crate::scope::enter_unscoped`)
        // block's `Sealing` stands on the block and speaks for its members, whose own is the default and says nothing.)
        // bring it for several), or it has no form for the section. Not an item with another name of its own that can write the section, and not the module's own, which no line can bring.
        // Constructors that the tree has under one name, for which the walk found no path, and of which one has no row to itself, or whose name is hidden at some place: the
        // each.)
        // everywhere, and then it is kept from nobody's line: the name is idle there, and a note says so. (A `mutual`
        // first row that denotes just these. One that a member covers comes last, and is written by its whole path.
        // for which `way_to` says `None`.)
        // from a late node covers its whole tree)
        // it when a term comes with the leaf. No table is asked anything here.
        // lines loaded and the modules begun before it, whose items it can name.)
        // module reaches, and the session holds no module to its own table.)
        // module's may hide a name of the prelude's, which [`Home::ways`] does not reckon with: the print asks at each place, `Pen::a_row_hides`.)
        // name the module itself, and finds there its syntax and what it exports so far. A use of
        // no cache of the module's own; its imports were loaded above, under the caller's cache)
        // of the groups, in their order: what came of writing it
        // prelude's bare one. (`Prim` is no start for a module: no path leads through it to `Prim.Axiom` or to a native extension's module. A declaration of the
        // said of the whole.)
        // so, gets one at the end: no `--` line moves a reading, so the list holds of the text with those lines.
        // stated imports declare)
        // struck for it; how many tries it has had; and whether a reading has found it as it was built since.
        // that nothing is respelled for its sake, and it has a second try, with its operators in prefix form ([`How::Prefix`]); after that it is left out, or written under a line ([`How::LeftOut`], [`How::Refused`]). For each group: what is
        // the constructors that share a name in the tree, but those of the module's own, and those for which the prelude or the stated header brings the name
        // the declaring tokens of the private members, and every member's fixities, each paired
        // The items of which the tree has a section by itself that their name cannot write: the name also means a constructor's fellows (the tree has them together elsewhere, or stated lines
        // The module's table. (Not where the reading stopped. A group that the print does not hold, or that is listed already, has no say; nor has the header where something is
        // the name of one that failed to load, as for antt's scope checker, which asks the library)
        // The rounds are up. What the last reading asked for is done, and the outcome is read once more. What is still read otherwise, and has no line that says
        // the syntax may cite what it may cite in an importer's text: that, and what the module's
        // what each leaf brought: the rows under the name that it gives
        // What is stated for the terms: the longest beginning of each leaf's path that the loader made available, found or refused, as [`crate::scope::Scoper::words_of_a_leaf`] takes
        // What the prelude brings, a tactic too, can be written bare, and behind `Prim`. An item that a stated line brings goes by that line's name and not by the
        // Whether other modules may name the group's definitions on a line: it is marked `unfoldable`, or it unfolds
        // which group of those that were kept declares each of the module's own items, and whether the print holds it
        // with its declaring token (`Scoper::fixities_for`)
        /// (tests) What tells it from every entry, for [`Built::from_scoper`].
        /// [`super::Entry::builder`] gives one. What it makes is for this session alone: an
        /// [`super::Entry`] refuses it, as this session refuses what an entry's builder made.
        /// A builder with block numbers of its own among this session's, as
        /// A row of the session's own before any group: a prelude's or an import's name for the
        /// all the same. (For one rejected whole [`Submitted::refused`] is `None`, as it is from the
        /// An empty session. `stack`: the budget under which it checks the groups and its builders
        /// as the real session's ([`Entry::submit`])
        /// build them, as the real session's.
        /// how many builders it has made
        /// real session: the mistake is the text's.)
        /// test's export sets, so that ids the lowering resolves to are rows here.
        /// the budget of the thread that it is used on, as an entry has one
        /// the checks refused or rejected whole has an empty list here; its names are in the table
        /// the groups that the checks passed, in order
        /// the groups turned away, in order: what each would have declared, and why. A group that
        /// what tells it from every entry and every other recording session
        [path.len()].into_iter().chain(cuts).find_map(|cut| {
        ];
        _ => &group.opened,
        _begun: &crate::build::Group<'t>,
        admit.admit(tk, table, group)
        admit.next_walked = Some(walked);
        admit.table.header_back(header);
        admit.table.home.ways = left;
        admit: &Elaborating,
        again: Option<(&crate::hash::Set<crate::print::Early>, &crate::print::Noted)>,
        all
        all
        all
        all
        all
        all.extend(of_telescopes.iter().cloned());
        all.extend_from_slice(&self.own_axioms);
        all.retain(|p| {
        asked: &crate::scope::Asked,
        asked: &crate::scope::Asked,
        assert!(
        ast.children(r, &mut kids);
        ast: &crate::ast::Ast,
        ast: &crate::ast::Ast,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        available.extend(self.named_with_no_line.iter().cloned());
        available.insert(
        available.insert(
        available: &Arc<crate::scope::LoadedModules>,
        available: &Arc<crate::scope::LoadedModules>,
        begun: &crate::build::Group<'t>,
        begun: &crate::build::Group<'t>,
        begun: &crate::build::Group<'t>,
        best
        best.sort_by(|a, b| a.path.cmp(&b.path));
        blocks: super::BlocksSoFar,
        Brings::Item {
        builders: u32,
        Built {
        Built::from_builder(group, Some(entry.clone()))
        Built::from_builder(self.group, self.entry)
        by: Default::default(),
        by_leaves.collect()
        caught.push(crate::report::Caught {
        caught: &mut Vec<crate::report::Caught>,
        children.retain(|child| !header.leading_nowhere.contains(&child.name));
        children: Vec<super::Child>,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        const BY: &str = "the host's list of instances";
        crate::ast::Tm::Head(crate::ast::Head::global(crate::ast::GlobalId(u32::MAX - 7))),
        crate::ast::TmRef(k),
        crate::build::Builder::nth(self.stack, nth, self.identity.clone())
        crate::items::KernelItems::of(&self.admit.globals)
        crate::items::KernelItems::of(&self.globals)
        crate::plugin::behind(&self.imported)
        crate::plugin::behind(&self.imported)
        crate::plugin::Filling::global(self, g)
        crate::plugin::Filling::submit(self, names, group)
        crate::plugin::Filling::submit_refused(self, names, declared, err)
        crate::plugin::Filling::submit_refused_group(self, names, begun, declared, err)
        crate::print::Items::new(globals, table, own.into_iter(), self.stack, None)
        crate::print::lines(wanted.collect(), &together, &header)
        crate::print::Printing,
        crate::print::Printing,
        crate::print::Row {
        crate::project::check_module_name(module).map_err(OpenError::Name)?;
        crate::project::check_module_name(module)?;
        crate::report::DeclKind::None,
        crate::report::kernel_views_of(
        crate::scope::Looks::new(&self.scope_globals, &self.admit.looked_at)
        crate::scope::ScopedKind::Mutual(members) if !members.is_empty() => &members[0].opened,
        declaration: &str,
        declared.extend(names.iter().map(|o| o.name));
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared: &[Declared<'t>],
        declared_private: bool,
        decls.sort_by_key(|d| d.span.start);
        done.extend(self.admit.pack.take().map(|pf| ModuleRecords {
        drop(by);
        drop(scoper);
        drop(scoper);
        drop(scoper);
        entry.admit.may_cite = Some(may_cite);
        entry.admit.privacy = Some(Privacy::new(
        entry.admit.recorder = crate::incr::Recorder::enabled();
        entry.admit.table.home.mounts = graph.tree.mod_lines().mounts_for(module, resolve);
        entry.begin(&text.name);
        entry.begin(module);
        entry.change_packs(Some(module));
        entry.may_begin(module).map_err(OpenError::Name)?;
        entry.recording = Some((crate::records::Pool::of(records.earlier), Vec::new()));
        Entry::global(self, g)
        Entry::printing(&mut printing, &mut caught, "(module)", |printing| {
        Entry::printing(&mut printing, &mut caught, "(module)", |printing| {
        Entry::submit(self, names, group)
        Entry::submit_refused(self, names, declared, err)
        Entry::submit_refused_group(self, names, begun, declared, err)
        err
        Err(err) => err,
        err.span,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        err: ScopeError,
        expect(
        exporter: Option<&str>,
        false
        field: crate::ast::GlobalId,
        fields: match &group.kind {
        file: crate::scope::FileId,
        file: crate::scope::FileId,
        file_of: impl Fn(crate::ast::GlobalId) -> crate::scope::FileId,
        file_of: impl Fn(crate::ast::GlobalId) -> crate::scope::FileId,
        file_of: impl Fn(crate::ast::GlobalId) -> crate::scope::FileId,
        files
        files: &[crate::scope::FileId],
        Filled {
        finished
        finished.report.not_accepted = accepted.lacks(finished.axioms_rested_on());
        first: &crate::print::Printing,
        fn beginnings(path: &str) -> impl Iterator<Item = &str> {
        fn global(&self, g: crate::ast::GlobalId) -> Option<&GlobalEntry> {
        fn mint(
        fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
        fn submit_refused(
        for &(tok, id) in &minted {
        for &(tok, id) in minted {
        for &k in &in_two_lines {
        for ((into_plugins, tables), last) in plainly.into_iter().chain(by_any_name) {
        for (_, all) in (noted.shared.sorted()).filter(|(name, all)| {
        for (_, binders, own) in &g.modules {
        for (_, bs, _) in &g.modules {
        for (at, unfolded) in &g.sealing.unfolding {
        for (by, blocks, to) in kept.terms_given() {
        for (from, row) in prelude.chain(stated) {
        for (g, passes) in wanted.iter().cloned() {
        for (g, record, passes) in fields {
        for (g, text) in &texts.0 {
        for (how, limit) in loose {
        for (k, leaf) in kept.uses.iter_mut().enumerate() {
        for (lent, fields) in self.instances.iter().rev() {
        for (line, found) in &self.imports[..self.imports.len() - self.at_rows] {
        for (line, found) in self.imports.iter() {
        for (line, k) in wanted {
        for (module, table) in scoper.taken_from() {
        for (name, all) in noted.shared.sorted() {
        for (name, g, kind, _) in kept.applied.lines.iter().flat_map(|it| &it.brings) {
        for (name, it) in behind.chain(fields(None).map(|it| (it.names.clone(), it))) {
        for (nth, how) in ways.iter_mut().enumerate() {
        for (of, how) in rows {
        for (table, spelling) in went_down.into_values().flatten() {
        for (whole, an_item) in of_lines.chain(of_reads) {
        for _ in 0..crate::print::MOST_FURTHER_WALKS {
        for _ in 0..crate::print::most_rounds() {
        for b in bs {
        for by in g.ast.plugins() {
        for c in cs {
        for g in (noted.whole.sorted())
        for guest in g.ast.guests() {
        for it in (self.header.names.iter()).filter(|it| !marked(it.public, it.unfold)) {
        for it in found {
        for it in self.header.modules.iter().filter(as_stated) {
        for it in wanted.iter_mut().filter(|it| it.1.rows().next().is_some()) {
        for k in 0..n {
        for l in &listed {
        for line in &kept.applied.giving {
        for line in lines {
        for m in &entry.imported {
        for name in std::iter::once(&line.module).chain(loaded) {
        for p in ps {
        for part in &kept.parts {
        for root in (0..n).rev() {
        for row in &self.header.modules {
        for row in modules.iter_mut().filter(|_| !bounds.is_empty()) {
        for said in of_the_whole {
        for table in &self.tables {
        for table in self
        for table in self.showing(&all, |g| globals.file_of(g)) {
        for table in self.showing(&left, file_of) {
        for u in reads {
        found
        found.retain(|its| (sought.iter()).any(|it| (its.item, &its.passes) == (it.0, &it.1)));
        found.sort_by_cached_key(|it| {
        from: &str,
        fs.iter().try_for_each(|f| {
        g.made_for_no_text(from);
        g.note(noted);
        g.read_for_a_host((from, at, aside), lent.1, (lent.0, Arc::new(told)));
        g: &crate::build::Group<'t>,
        g: &mut crate::build::Group<'t>,
        g: &mut crate::build::Group<'t>,
        g: crate::ast::GlobalId,
        given: crate::ast::Passes,
        given: crate::ast::Passes,
        globals: crate::scope::Looks<'_>,
        globals: crate::scope::Looks<'_>,
        globals: crate::scope::Looks<'t>,
        goes_on: true,
        graph.add_imports(&lines, module, resolve, opts.cache.as_ref());
        graph.lies_over((&lower, false), opts.cache.as_ref(), resolve);
        graph.no_two_tie().map_err(OpenError::Refused)?;
        group: &Built<'t>,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        GroupKey::scoping_fault_and_binders(tk, &name_of, group, stack);
        GuestItem {
        GuestUse {
        h: &crate::ast::Head,
        header = tell_of_its_terms(admit, tk, group);
        held: &[crate::print::Held],
        held: &[crate::print::Held],
        helpers: &helpers,
        here: &str,
        homes: Arc<crate::hash::Map<crate::scope::FileId, String>>,
        how: HowToWrite<'_>,
        identity: Identity,
        if !(group.sealing.unfoldable || (speaks && group.sealing.everywhere())) {
        if !(went_by.is_empty() && went_down.is_empty()) {
        if !hidden || row.site.file == self.own {
        if !kept.a_name_passes() && kept.terms_given().is_empty() && in_two_lines.is_empty() {
        if !names.holds(at) {
        if !scope.under_instances_always && (bare || left_out.is_none() && !calls) {
        if !self.admit.has_just_promised() {
        if !self.members.contains(&t) {
        if !self.own_syntax.is_empty() {
        if !usable(row.0) {
        if (asked.get(&self.module)).is_some_and(|views| views.iter().any(|view| view.walked)) {
        if (entry.admit.may_cite.as_ref()).is_some_and(|it| it.wants_all(globals, &entry.asked)) {
        if (paths.iter()).any(|it| matches!(it.behind, Some(Lent::Global(_)))) {
        if (r.0 as usize) < ast.len() {
        if (scope.instances.iter()).all(|it| matches!(it.0, Lent::Refused(_))) {
        if *g.entry() != self.identity {
        if *self.admit.table.home.prefix != *prefix {
        if a_field {
        if all && terms {
        if ast.binds_an_implicit(root) || matches!(ast.get(root), Tm::Lam(bs, _) if begins_so(bs)) {
        if cs.is_empty() {
        if g.sealing.bundle && (g.sealing.unfolding.is_empty() || !plain) {
        if graph.back_to_entry {
        if h.passes().is_some_and(|it| !it.has_no_later_let()) {
        if labels.len() != parts.len() {
        if let (Some(_), Some(kept)) = (&stopped, &mut entry.printing) {
        if let crate::scope::ScopedKind::Mutual(ms) = &group.kind {
        if let crate::scope::ScopedKind::Open {
        if let Err(k) = g.ast.levels_at_least(g.levels.len()) {
        if let Ok(table) = found {
        if let Some(&at) = (self.places.first()).filter(|_| mounted.is_none() && mounts.hide(first))
        if let Some((early, last)) = again {
        if let Some((Some(privacy), rows)) = self.rows
        if let Some((t, _)) =
        if let Some((tok, ..)) = declared.iter().find(again) {
        if let Some((tok, made_by)) = rows.find_map(|(tok, ..)| Some((*tok, taken(tk.text(*tok))?)))
        if let Some(block) = dotted_prefixes(module).find(is_a_block) {
        if let Some(bug) = group.of_another(&self.identity) {
        if let Some(by) = &*self.by.borrow() {
        if let Some(err) = level_sign(tk, group) {
        if let Some(from) = self.held_upto {
        if let Some(kept) = &mut entry.printing {
        if let Some(kept) = &mut self.printing {
        if let Some(kept) = &mut self.printing {
        if let Some(kept) = &mut self.printing {
        if let Some(kept) = &mut self.printing {
        if let Some(kept) = &mut self.printing {
        if let Some(may_cite) =
        if let Some(may_cite) = entry.admit.may_cite.take() {
        if let Some(nodes) = &self.nodes {
        if let Some(owner) = dotted_prefixes(module).find(|p| is_a_types(p)) {
        if let Some(passes) = h.passes()
        if let Some(t) = g.levels.iter().find(|t| !met.insert(self.tk.text(**t))) {
        if let Some(why) = words.chars().find_map(antt_text::lexer::forbidden) {
        if let Some(x) = h.passes().and_then(|it| it.binder()) {
        if matches!(&group.kind, crate::scope::ScopedKind::Mutual(members) if members.is_empty()) {
        if matches!(&group.kind, crate::scope::ScopedKind::Mutual(members) if members.is_empty()) {
        if matches!(row.1, GlobalKind::Sort) {
        if matches!(self.maker, Maker::FrontEnd) {
        if noted.whole.is_empty()
        if of_modules > g.levels.len() as u64 {
        if of_the_header && !stopped && as_built.takes_in_all().0 != as_read.takes_in_all().0 {
        if printer {
        if reads.is_empty() {
        if sees_all(&self.here) || exporter.is_some_and(sees_all) {
        if self.begun.iter().any(|m| m == module) {
        if self.blocks.entered_again_by(group.scoped()) {
        if self.fields.contains(&t) {
        if self.helpers.binary_search(&t).is_ok() && !self.inside.borrow().contains(&t) {
        if self.imported.iter().any(|m| m.name == module) {
        if self.reached.contains(&file) || self.showing(&[file], &file_of).next().is_some() {
        if self.stack.exhausted() {
        if self.stated.contains(&file) {
        if self.tk.is_a_place(at) {
        if self.went_by.borrow().contains(&file) || self.went_down.borrow().contains_key(&file) {
        if std::mem::replace(&mut seen[r.0 as usize], stamp) == stamp {
        if t.ix() < self.tk.tokens().end() as usize {
        if under[shared..].iter().any(left) {
        if UseLine::one_has_two_dots(uses) {
        if wanted.is_empty() {
        ImportLine {
        imports.naming.entry(module.clone()).or_insert(at);
        imports.push((line, Err(WhyNot::whole(why))));
        imports.shut.insert(at, *k);
        imports: &[ImportLine],
        imports: &[ImportLine],
        in_a_where_block: Default::default(),
        inside: Default::default(),
        installed_groups(&self.admit.group_reads)
        installed_groups(&self.report.group_records)
        Item = (
        its.map(|(_, e)| e.name.to_string()).collect()
        kept.applied.as_a_line =
        kept.applied.giving = self.lines_that_give_terms(kept, &wanted, (&mut ways, &mut taken));
        kept.ends();
        kept.join_with_the_bounds();
        kept.left_out(
        kept.write_out_what_names_pass(&own, &|g| row(g).pattern);
        kept: &crate::print::Kept,
        kept: &crate::print::Kept,
        kept: &crate::print::Kept,
        kept: &crate::print::Kept,
        kept: &crate::print::Kept,
        kids.clear();
        known: &[(Lent<'t>, String)],
        leave_out_what_it_takes(admit, tk, group);
        let (
        let (_, found) = &self.imports.in_words[*self.imports.naming.get(module)?];
        let (admit, scope_globals) = (&self.admit, &self.scope_globals);
        let (admit, scope_globals) = (&self.admit, &self.scope_globals);
        let (all, from) = (&self.admit.decls, &self.reports_from);
        let (ast, root) = (g.raw_ast_ref(), g.raw_ref(term));
        let (declared, _, _) = usable_rows(tk, declared_of(group));
        let (failed, waits_on) = failed.unzip();
        let (first, caught, mut held) =
        let (first, mounted) = (names.first().copied(), whole(&names.join(".")));
        let (from, hint) = (g.nodes(), Name::atom("instance").expect("a name"));
        let (globals, table) = (&self.admit.globals, &self.admit.table);
        let (levels, terms) = line.unwrap_or_else(|| (self.levels_of_the_line(), false));
        let (line, all) = kept.under_the_line();
        let (lines, texts) =
        let (message, kind) = match self {
        let (minted, generated) = by_origin(names, minted);
        let (minted, generated) = by_origin(names, minted);
        let (minted, refused) = match self.clash(tk, group.scoped()) {
        let (mut all, mut blocks) = (crate::hash::Set::new(), crate::hash::TextSet::default());
        let (mut all, mut of_telescopes) = (std::mem::take(&mut self.noted), Vec::new());
        let (mut children, header_homes) =
        let (mut declared, mut met) = (g.declared_names(), std::collections::BTreeSet::new());
        let (mut found, mut met, mut lacking) = (Vec::new(), Vec::new(), sought.to_vec());
        let (mut lines, mut named) = (
        let (mut met, mut all) = (crate::hash::TextSet::default(), Vec::new());
        let (mut print, mut caught) = (first, caught);
        let (mut printing, mut caught) = (crate::print::Printing::default(), Vec::new());
        let (mut seen, mut blocks) = (self.stated.clone(), crate::hash::TextSet::default());
        let (mut seen, mut left_out, mut calls) = (crate::hash::Set::new(), None, false);
        let (mut seen, mut todo) = (self.stated.clone(), self.tables.clone());
        let (mut sentences, mut of_a_blank) = (crate::hash::TextSet::default(), false);
        let (mut todo, mut parts) = (vec![(root, Vec::new())], Vec::new());
        let (mut tried, mut mended) = (vec![0u8; ways.len()], vec![false; ways.len()]);
        let (mut went_by, mut went_down) = (self.went_by.take(), self.went_down.take());
        let (n, lent, mut told, noted, walked) =
        let (names, modules) = (table.names.to_vec(), table.modules.to_vec());
        let (opened_for_nothing, modules): (Vec<ModuleReport>, Vec<ModuleReport>) =
        let (print, _, held) = self.write_what_was_kept(&kept, how);
        let (print, caught, _) = self.write_what_was_kept(&kept, how);
        let (rows, err, refused) = refused_inputs(tk, declared, err);
        let (shown, reached): (std::collections::BTreeSet<_>, _) = (went_by.into_iter())
        let (stated, through): (Vec<UseLine>, Vec<_>) = (kept.uses.iter().enumerate())
        let (stream, lines) = names.tokens_and_lines();
        let (table, globals) = (&self.admit.table, &self.admit.globals);
        let (toks, (tree, e)) = parsed().inspect_err(|_| {
        let (toks, tree) = crate::parse_file("", self.stack).map_err(|e| (e.into(), None))?;
        let (toks, tree) = crate::parse_file("", self.stack).map_err(|e| (e.into(), None))?;
        let (toks, tree) = match crate::parse_file(text, self.stack) {
        let (told, available) = (kept.told.as_ref(), self.at_hand_for_the_print(kept));
        let a_field = matches!(self.global(g)?.kind, GlobalKind::Field { .. });
        let a_header_alone = stopped && ways.is_empty();
        let a_line_brings = |g| self.header.names.iter().any(|row| row.global == g);
        let accepted = opts.axioms.clone();
        let admit = Elaborating::for_entry(
        let afar = Vec::from_iter(imports.iter().map(|_| std::cell::OnceCell::new()));
        let again = |(tok, kind, _): &&Row| {
        let all = &tk.tokens().handles;
        let all = own.chain(self.report.rests_on.iter().cloned());
        let all = Vec::from_iter(files.iter().copied());
        let all_struck = all_that_is_struck(&struck);
        let all_that_is_struck = |struck: &[Vec<String>]| -> crate::hash::TextSet<String> {
        let alone = things(None).map(|it| (it.means, it.names.clone()));
        let alone: Vec<&(GlobalId, Vec<bool>)> = (noted.alone_in_sections.sorted())
        let applied = (kept.applied.lines.iter()).map(|it| (placed(&it.leaf), &it.stands));
        let applied = Vec::from_iter(applied);
        let around = (self.admit.table.around.as_ref()).or(around_an_entry.as_ref());
        let around = admit.table.around.as_ref().or(around_an_entry.as_ref());
        let around_an_entry = self.around_for_the_print();
        let around_an_entry = self.around_for_the_print();
        let as_built = self.exports();
        let as_read = scoper.module_exports(self.module.clone());
        let as_stated = |it: &&crate::scope::ModuleRow| {
        let aside = !wraps && !scope.instances.is_empty();
        let asked = scoper.asked();
        let asked_for = |g: &GlobalId| {
        let at = if self.tk.is_a_place(at) {
        let at_hand = at_hand.map(|it| (&it.module, String::new(), it));
        let at_hand = imported.chain(self.header.modules.iter().map(|it| &it.table));
        let at_hand = self.at_hand_for_the_print(kept);
        let at_hand: crate::hash::TextSet<&str> = (at_hand.sorted())
        let available = Arc::new(available);
        let available = graph.entry_available(module, &done, &builtins);
        let bare = matches!(ast.get(root), Tm::Head(_)) && !calls;
        let before = self.admit.decls.len();
        let before = self.admit.decls.len();
        let before = self.admit.decls.len();
        let begins_a_path = |word: &str| {
        let begins_so = |bs: &[LamBinder]| matches!(bs, [LamBinder::Implicit { .. }, ..]);
        let begun = match self.begun.len() {
        let begun_at = &self.imports[..self.imports.len() - self.at_rows];
        let begun_at = begun_at.iter().map(|(l, found)| (&l.module, found));
        let begun_at: crate::hash::TextMap<&str, Span> = (uses.iter().rev())
        let behind = heads.iter().flat_map(|(head, written)| {
        let behind = known.iter().flat_map(|(owner, written)| {
        let below = |(k, leaf): &(usize, &UseLine)| {
        let blocks = |_| &self.admit.table.whether_it_waits_or_not(g).module.blocks;
        let bounds = bounds.unwrap_or_default();
        let bounds = its_own.then(|| self.identity.bounds_of_the_line());
        let bounds = self.identity.bounds_of_the_line();
        let brings = match &self.brings {
        let brings = |leaf: &UseLine, name: &str| match &leaf.rename {
        let Brings::Item { path, .. } = self;
        let brings_it = |line: &&UseLine| {
        let brought = self.header.modules.iter().map(|row| &row.table).collect();
        let brought = self.prim_exports.names.iter().chain(&self.header.names);
        let brought = |leaf: &UseLine| {
        let built: Vec<AsBuilt<'_>> = (groups.clone().zip(held).enumerate())
        let builtins = Builtins {
        let by = self.by.borrow();
        let by_any_name = [turns[1].clone(), turns[2].clone()].map(|turn| (turn, true));
        let by_leaves = self.uses.iter().filter_map(|u| {
        let children = &self.header.children;
        let constructors: std::cell::RefCell<crate::hash::Map<_, Vec<String>>> = Default::default();
        let counts = |g: crate::ast::GlobalId| match declared_by.get(&g) {
        let covered = |module: &str, rest: &str| {
        let cuts = path.rmatch_indices('.').map(|it| it.0);
        let declared_by: crate::hash::Map<crate::ast::GlobalId, (usize, &str, bool)> =
        let Elaborated {
        let Elaborating {
        let ends = [module.len()]
        let Entry {
        let Err(payload) = std::panic::catch_unwind(printed) else {
        let exports = entry.exports();
        let exports = self.exports();
        let failed = failed.or_else(|| entry.bring(uses, reads, available, header).err());
        let far = |g| {
        let fields = |of| (paths.iter()).filter(move |it| !it.fields.is_empty() && it.behind == of);
        let file = self.admit.file;
        let file = self.admit.file;
        let file_of = |g: crate::ast::GlobalId| self.table.file_of(g);
        let file_of = |g: crate::ast::GlobalId| self.table.file_of(g);
        let file_of = |g| globals.file_of(g);
        let filled = match (failed, plugins.of_module(&text.name)) {
        let first = first.unwrap_or_default();
        let first = kept.parts.iter().find_map(|part| match part {
        let first = minted
        let first = self.global(g).map(blocks).and_then(|all| all.first());
        let free = |text: &str| !taken.contains(antt_text::show::first_name(text));
        let from = g.nodes();
        let from = self.begun_from.last().copied().unwrap_or(0);
        let given = |tok: &crate::token::TokIx| {
        let given_children: Vec<String> =
        let globals = crate::scope::Looks::new(&entry.scope_globals, &entry.admit.looked_at);
        let groups = (kept.parts.iter()).filter(|part| matches!(part, Part::Group { .. }));
        let groups = kept.parts.iter().filter_map(|part| match part {
        let groups_before = self.admit.group_reads.len();
        let guests = crate::token::Guests::new(&self.plugins, self.stack);
        let has_constructor = |sort, name: &str| {
        let has_its_own = |g: &GlobalId, filled: &[bool]| {
        let header = crate::print::Header {
        let heads = Arc::new(heads.collect());
        let heads = leaves.filter_map(|leaf| {
        let heads: crate::hash::TextMap<String, _> =
        let held_as = |g| super::admit::held_as(table, globals, g);
        let held_upto = (
        let here = |name, head, labels, through| crate::scope::OpenedHere {
        let hidden =
        let home = Home {
        let home = home.map_or("another module".to_string(), |home| {
        let home = self.homes.get(&row.site.file);
        let how = (&ways[..], &of_the_whole[..], &all_struck);
        let how = (&ways[..], &of_the_whole[..], &all_struck);
        let idle = graph.here_for_nothing(graph.entry_imports());
        let imported = scope.uses.iter().try_for_each(|u| {
        let imported = self.imports.iter().filter_map(|it| it.1.as_ref().ok());
        let imported = || self.imports.iter().filter_map(|(_, t)| t.as_ref().ok());
        let imports = &self.imports[..self.imports.len() - self.at_rows];
        let imports: Vec<(ImportLine, crate::scope::Loaded)> = (imports.iter())
        let in_view = |it: &crate::ast::Passes| {
        let in_words = found.as_ref().map(Arc::clone).map_err(WhyNot::words);
        let is_a_block = |p: &&str| self.nodes.as_ref().is_some_and(|it| it.is_a_block(p));
        let is_a_types = |p: &str| {
        let is_plain = |row: &'_ crate::scope::ModuleRow| {
        let is_read = |(lent, name): &(Lent<'t>, String)| reads(name, *lent, &[]);
        let items = self.header.names.iter().filter(plain).map(|row| Start {
        let items: crate::hash::Set<_> = sought.iter().map(|it| it.0).collect();
        let its = (table.all()).filter(|(_, e)| e.kind == GlobalKind::Con { sort });
        let its_own = self.header.levels_of_another.is_none();
        let its_own = self.header.levels_of_another.is_none();
        let joined = |it: &crate::ast::Passes| crate::ast::over_bounds(it, &bounds);
        let leads_down = |above: &str, below: &str| {
        let leaves = tree.use_lines().flat_map(|line| line.leaves(false, false));
        let left =
        let left = Vec::from_iter(shown.iter().copied());
        let library = library.expect("a library's name is one segment of a module's");
        let library = Name::atom(antt_text::show::first_name(&whole));
        let line = (self.header.levels_of_another).or(self.identity.levels_of_the_line());
        let line = *self.imports.naming.get(module)?;
        let line = |end: usize| Some((self.line_naming(&module[..end])?.as_ref().ok(), end));
        let lines: Vec<(String, Span)> =
        let listed = self.read_and_put_back(&kept, &held, &print.done().text);
        let listed: crate::hash::Set<usize> = otherwise.iter().filter_map(|l| l.nth).collect();
        let loaded = (self.imports.iter()).filter_map(|(_, t)| Some(&*t.as_ref().ok()?.module));
        let loaded = found.as_ref().ok().map(|table| &table.module);
        let loaded = std::sync::Arc::clone(&graph.nodes);
        let locals = (locals.into_iter()).map(|(_, var, name)| (Lent::Local(var), name));
        let looked = self.has_all.then(|| self.through_modules(file, file_of));
        let loose: Vec<(String, bool)> = (stopped.iter().chain(&scoper.errors))
        let lower = super::Lower::of_a_check(&opts, &table);
        let makers = ast.makers();
        let marked =
        let marked = |g| admit.table.whether_it_waits_or_not(g).pattern;
        let may_cite = MayCite::new(
        let means = |name: &str, g: GlobalId| {
        let mentioned = available.sorted().map(|(m, _)| m.clone()).collect();
        let minted = refuse(&mut self.admit, tk, table, (&rows, (marked, false)), &err);
        let module = match self.brings {
        let module = self.begun.last()?;
        let modules = self.header.modules.iter().filter(plain).map(|row| Start {
        let modules = wanted.iter().map(|it| it.1).collect();
        let mounts = &self.admit.table.home.mounts;
        let mounts = &self.admit.table.home.mounts;
        let mounts = &self.admit.table.home.mounts;
        let mut all = &self.admit.table.whether_it_waits_or_not(g).telescope[..];
        let mut all = Imports::default();
        let mut all = super::axioms_of(&self.imported);
        let mut all: crate::scope::LoadedModules = (stated.chain(begun_at))
        let mut available = crate::scope::LoadedModules::default();
        let mut available = crate::scope::LoadedModules::default();
        let mut best: crate::hash::Map<GlobalId, Path> = Default::default();
        let mut best: Vec<crate::scope::Reached> = Vec::new();
        let mut by_line = Vec::new();
        let mut early = crate::hash::Set::default();
        let mut entry = Entry {
        let mut entry = Entry {
        let mut entry = Entry::open(module, imports, resolve, opts)?;
        let mut fields = Vec::new();
        let mut finished = Finished {
        let mut fixities: Vec<(crate::token::TokIx, crate::ast::Fixity)> = Vec::new();
        let mut found = self.all_behind(table, given, sought);
        let mut graph = DepGraph::empty(&opts);
        let mut had: crate::hash::TextSet<String> =
        let mut heads = known.to_vec();
        let mut in_two_lines = Vec::new();
        let mut kept = self.printing.take()?;
        let mut kids = Vec::new();
        let mut known: Vec<_> = owners.chain(alone).filter(is_read).chain(locals).collect();
        let mut level: Vec<(Arc<ModuleExports>, Looked)> =
        let mut lines = Vec::new();
        let mut listed: Vec<_> = known.iter().filter_map(thing).collect();
        let mut locals: Vec<_> = (self.locals.iter())
        let mut met = std::collections::BTreeSet::new();
        let mut met: crate::hash::TextSet<_> = listed.iter().map(|it| it.name.clone()).collect();
        let mut modules = self.header.modules.clone();
        let mut named = crate::hash::TextSet::default();
        let mut names = self.exports.clone();
        let mut net = crate::print::Net::new(built, kept.toks(), file, self.stack);
        let mut new = !lines.is_empty() || !texts.0.is_empty() || !texts.1.is_empty() || owed;
        let mut next = 0;
        let mut nlevels = 0;
        let mut of_sort = std::collections::BTreeMap::new();
        let mut of_the_whole: Vec<OfTheWhole> = Vec::new();
        let mut others = Vec::new();
        let mut otherwise = net.done(stopped);
        let mut own_axioms: Vec<_> = (self.begun.iter().zip(from.iter().zip(upto)))
        let mut path: Vec<(u32, bool)> = Vec::new();
        let mut print = print.done();
        let mut print = self
        let mut printed = Vec::new();
        let mut private: Vec<crate::token::TokIx> = Vec::new();
        let mut read: crate::hash::TextMap<String, Vec<&GuestUse>> = Default::default();
        let mut rests_on = Vec::new();
        let mut rows =
        let mut rows = match stopped {
        let mut scope_globals = GlobalTable::default();
        let mut scoper =
        let mut scoper = crate::scope::Scoper::new(
        let mut scoper = crate::scope::Scoper::new(
        let mut sealed: Vec<crate::token::TokIx> = Vec::new();
        let mut shared: crate::hash::Map<GlobalId, String> = Default::default();
        let mut shown = self.not_asked_for(shown, globals, asked);
        let mut sought: crate::hash::Set<GlobalId> = Default::default();
        let mut state = vec![0u8; n];
        let mut stated: Vec<_> = (self.header.modules.iter())
        let mut struck: Vec<Vec<String>> = vec![Vec::new(); ways.len()];
        let mut taken = kept.names_bound(self.stack);
        let mut todo = std::collections::VecDeque::from([(String::new(), table, given)]);
        let mut todo = std::collections::VecDeque::from_iter(at_hand);
        let mut todo = vec![c];
        let mut todo = vec![group];
        let mut todo = vec![l];
        let mut todo = Vec::from_iter(self.imports.iter().filter_map(|it| it.1.clone().ok()));
        let mut todo: Vec<&Pat> = Vec::new();
        let mut todo: Vec<&TuplePat> = ps.iter().collect();
        let mut todo: Vec<(&Scoped, bool)> = vec![(group, false)];
        let mut together: Vec<crate::print::Together> = Vec::new();
        let mut variables: Vec<_> = (known.iter())
        let mut wanted = kept.want_a_name(&far);
        let mut ways = Vec::new();
        let mut ways: Vec<How> = vec![How::Written; groups.count()];
        let n = ast.len() as u32;
        let n = ast.len();
        let n = imported.and_then(|()| {
        let name = declared.first().map_or("a group".to_string(), |row| {
        let name_for =
        let names = crate::scope::Exports::new(names);
        let names = self.admit.decls.iter().map(|d| d.name.clone());
        let names = Vec::from_iter(self.path[..module].iter().map(Name::canonical));
        let names = |path: &str| path.split('.').count();
        let namespaces = (self.scope_globals).namespaces(names.iter().map(|i| i.global));
        let nlevels = g.levels.len();
        let no_row = |g: &GlobalId| shared.contains_key(g) && !best.contains_key(g);
        let none = crate::token::Tokens::default();
        let not_open = [&scope.tactics_not_lent[..], &scope.tactics_refused].concat();
        let note = |row: &&GlobalEntry| {
        let noted = first.noted();
        let noted = first.noted();
        let nth = self.builders.get();
        let of_blocks = g.modules.iter().map(|it| it.2 as usize).sum::<usize>();
        let of_lines = (uses.iter()).map(|u| (u.path.clone(), u.form == Some(LeafForm::Item)));
        let of_modules: u64 = g.modules.iter().map(|m| u64::from(m.2)).sum();
        let of_prim = |name: &str| self.prim_exports.named(name)[0].global;
        let of_reads =
        let of_the_header = !otherwise.iter().any(|l| l.nth.is_none());
        let of_the_prelude = self.prim_exports.names.iter().flat_map(|row| {
        let of_the_whole = |how: String, limit: bool| Listed {
        let opts = CheckOptions {
        let outside = matches!(self.maker, Maker::Antt)
        let owed = !noted.whole.is_empty() || noted.a_section_waits;
        let own = [(self.admit.file, self.module.as_str())];
        let own = CheckOptions {
        let own = self.own_axioms.iter().map(|it| super::RestedOn {
        let own = |g, passes: &crate::ast::Passes| {
        let own = |g: GlobalId| {
        let own: crate::hash::Set<crate::ast::GlobalId> =
        let own: Vec<_> = (lines.iter().map(|line| (&line.leaf, &line.stands)))
        let owner = |g: GlobalId| match scope_globals.get(g).kind {
        let owners = (self.globals.iter().filter(|i| owns(i.global)))
        let owns = |g| (paths.iter()).any(|it| it.behind == Some(Lent::Global(g)));
        let parsed = || -> Result<_, Refusal> {
        let parts = taken.sorted().flat_map(|it| crate::elab::parts_of(it));
        let path = (paths.min_by_key(|path| *path != module))
        let path = path.map_or(module, String::as_str);
        let path = |it: &LentPath<'t>| Path {
        let paths = (self.imports.iter().filter(to_it)).map(|(line, _)| &line.module);
        let paths = Vec::from_iter(self.imports.iter().map(|it| mounts.written(&it.0.module)));
        let placed = |leaf: &UseLine| UseLine {
        let plain = g.levels.len() <= of_blocks && g.fixities.is_empty();
        let plain = |row: &&crate::scope::Import| row.passes.is_empty();
        let plain = |row: &&crate::scope::ModuleRow| row.table.taken_at.is_empty();
        let plainly = turns.clone().map(|turn| (turn, false));
        let prefix = &*self.admit.table.home.prefix;
        let prefix = format!("{module}.");
        let prelude = self
        let preludes = prim.names.iter().map(|row| &row.spelling);
        let prim = Arc::clone(&self.prim_exports);
        let printed = entry.print_what_was_kept();
        let printed = std::panic::AssertUnwindSafe(|| print(printing));
        let read =
        let read = (uses.iter()).try_for_each(|u| scoper.use_line(u).map(|b| by_line.push(b)));
        let read = read.and_then(|()| scoper.the_stated_lines_are_read(&mut self.admit));
        let read = read.map_err(|e| (e.into(), scoper.waits_on().map(str::to_string)));
        let read = self
        let read = self.read_in_the_scope(names, at, scope, then);
        let read = std::panic::AssertUnwindSafe(|| self.read_otherwise(kept, held, text));
        let read = std::panic::catch_unwind(read);
        let reads = &(reads.iter())
        let reads = |names: &str, means: Lent<'t>, fields: &[String]| {
        let refused = paths.iter().filter(refused).map(|it| {
        let refused = scope.tactics_refused.iter().flat_map(rows);
        let refused = |it: &&Path<'t>| {
        let row = (self.header.modules.iter()).find(|row| row.table.module == module);
        let row = (self.table.entry(g)).ok_or_else(|| {
        let row = admit.table.whether_it_waits_or_not(g);
        let row = |g| self.admit.table.whether_it_waits_or_not(g);
        let row_of = |g| Entry::row_for_the_print(&self.admit, &self.scope_globals, g);
        let row_of = |g| Entry::row_for_the_print(admit, scope_globals, g);
        let row_of = |g| Entry::row_for_the_print(admit, scope_globals, g);
        let rows = (modules.iter()).map(|m| (format!("{}.", m.name), m.decls.as_slice()));
        let rows = crate::print::Rows {
        let rows = crate::print::Rows {
        let rows = self.scope_globals.len();
        let rows = |it: &Name| self.prim_exports.named(it.canonical());
        let rows_before = self.admit.table.mark();
        let said_of_the_whole = |l: &Listed| match l.kind {
        let sees_all =
        let shared = (self.open.iter().zip(&under))
        let shares_its_name = |g| match admit.table.whether_it_waits_or_not(g).kernel {
        let shut = &mut self.imports.shut;
        let shut = (entry.imports.shut.values()).map(|k| crate::scope::FileId(*k as u32 + 1));
        let Some((k, module)) = is_shut(&line) else {
        let Some((pool, done)) = &mut self.recording else {
        let Some((whole, taken)) = mounted else {
        let Some(kept) = &mut self.printing else {
        let Some(looked) = looked.flatten() else {
        let speaks = matches!(
        let src = names.source();
        let stack = opts.limits.stack;
        let stated = (kept.told.iter()).flat_map(|t| t.available.sorted());
        let stated = self.header.names.iter().map(|row| (Source::Line, row));
        let stated: crate::hash::Set<_> = [own, super::PRIM_FILE]
        let stopped = (kept.parts.iter()).any(|part| matches!(part, Part::EndsEarly));
        let stopped = filled.err().map(|r| {
        let stopped = scoper.file(&tree.file, &mut net).err();
        let stopped = self.admit.asked_in_vain(&self.asked.taken());
        let stopped = stopped.is_some();
        let syntax = scope.syntax();
        let table = &mut self.scope_globals;
        let table = &self.admit.table;
        let table = scoper.module_exports(self.module.clone());
        let table = self.line_naming(module)?.as_ref().ok()?;
        let table = { ends }.find_map(line).and_then(|(table, end)| {
        let tables = entry
        let taken = self.taken_behind(paths, scoper, &known, &listed);
        let taken = |name: &str| {
        let taken = |name: &str| {
        let takes =
        let takes = kept.applied.parameters.is_some();
        let takes_nothing = |g: &GlobalId| !noted.whole_in_a_term.contains(g);
        let terms = |it: &crate::ast::Passes| {
        let text = |it: &crate::ast::Passes| it.text(&|row| row.to_string());
        let thing = |(lent, name): &(_, String)| {
        let things =
        let tk = names.toks();
        let tk = names.toks();
        let to_it = |(_, found): &&(ImportLine, crate::scope::Loaded)| {
        let toks = kept.toks();
        let told = ForTheHeader {
        let turns: [(bool, Vec<_>); 3] = [
        let twice = |name: &&String| {
        let under = begun.blocks_for(&self.identity);
        let under = group.blocks();
        let unwritten = scoper.covered_for_a_guest(prim).into_iter().chain(taken);
        let unwritten = unwritten.chain(others.iter().cloned());
        let upto = from.iter().skip(1).copied().chain([all.len()]);
        let usable = paths
        let uses: Vec<_> = written.iter().zip(stated.iter().map(brought)).collect();
        let wanted = sought.sorted().filter(|g| asked_for(g)).filter_map(|g| {
        let wanted: Vec<(usize, usize)> = match module {
        let wants_a_line = |l: &Listed| !(a_header_alone && l.kind == Kind::Refused);
        let what =
        let whole =
        let whole = admit.whole_name(g);
        let why = "antt's printer stopped; the report lists that among what was caught";
        let why = "its checked file could not be opened, so the check starts over";
        let with_fellows = |g: &GlobalId| {
        let wraps = self.wants_its_instances(names.toks(), g, (&n, at), scope)?;
        let written = stated
        let written = Vec::from_iter(written);
        line.unwrap_or(0)
        lines
        lines.into_iter().for_each(|line| all.push(line));
        lines.sort_by_cached_key(|line: &Line| {
        lines: &[crate::print::Line],
        listed.extend(unwritten.map(|name| here(name, OpenedFrom::Lent, Vec::new(), None)));
        listed: &[crate::scope::OpenedHere],
        locals.sort_by_key(|it| it.0);
        maker,
        Maker::Antt,
        Maker::FrontEnd.malformed(
        Maker::FrontEnd.malformed(
        match &g.kind {
        match &g.kind {
        match &g.kind {
        match &g.kind {
        match ast.get(r) {
        match h {
        match h {
        match names.generated_ref(tok) {
        match outside {
        match r {
        match read.as_ref().err().filter(|it| it.sticks()) {
        match scope_globals.get(field).kind {
        match self {
        match self.may_cite {
        match self.tk.tokens().generated(t) {
        match self.tk.tokens().generated(t).filter(|(_, g)| !g.given) {
        match wraps {
        may_cite,
        MayCite {
        members: &members,
        minted: &[(crate::token::TokIx, crate::ast::GlobalId)],
        minted: &[(crate::token::TokIx, crate::ast::GlobalId)],
        minted: &[(crate::token::TokIx, crate::ast::GlobalId)],
        mod_lines: Option<Arc<super::tree::ModLines>>,
        module: &str,
        module: &str,
        module: false,
        module: None,
        ModuleExports {
        mounts: &antt_text::show::Mounts,
        mut files: std::collections::BTreeSet<crate::scope::FileId>,
        mut term: crate::build::Node,
        n
        name: String,
        names.extend(self.header.names.iter().map(|it| crate::scope::Import {
        names.sort_by_key(|i| i.global.0);
        names.tokens_mut().settle();
        names.zip(self.kernel_views(&self.admit.decls)).collect()
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &mut NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: &NameTable<'_, 't>,
        names: bound.into_iter().map(str::to_string).collect(),
        nlevels: usize,
        node: admit.cx().kernel_name(declared).into(),
        None
        None => files.insert(table.file),
        None => Ok((binders, walked)),
        None if let Some(name) = both_ways => {
        not(test),
        of_telescopes.retain(|p| all.contains(p));
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(admitted) => match admitted {
        Ok(entry)
        Ok(entry)
        Ok(GuestUse {
        Ok(term)
        Ok(true)
        opts: CheckOptions,
        opts: CheckOptions,
        otherwise
        out.extend(&group.levels);
        own: crate::scope::FileId,
        own_axioms.sort_by_key(|it| it.at.start);
        path: impl Into<String>,
        path: Vec<Name>,
        paths: &[Path<'t>],
        paths: &[Path<'t>],
        prim: &ModuleExports,
        print
        print.read_otherwise = listed.into_iter().map(|l| (l.name, l.how)).collect();
        print: impl FnOnce(&mut crate::print::Printing),
        printing.applies(&kept.applied);
        printing.begins(home, &admit.covered);
        printing.left_out(&format!("`{}`", crate::names::shown(declaration)), why);
        printing.strikes(struck);
        printing.will_declare(kept.parts.iter().flat_map(|part| {
        printing.writes_together(&texts.1);
        printing: &mut crate::print::Printing,
        Privacy {
        pub fn builder(&mut self) -> crate::build::Builder<'t> {
        pub fn on_stack(stack: antt_terms::StackBudget) -> RecordingSession<'t> {
        pub fn seed(&mut self, name: &str, kind: GlobalKind) -> crate::ast::GlobalId {
        pub refused: Vec<(Vec<Declared<'t>>, ScopeError)>,
        pub submitted: Vec<Built<'t>>,
        pub(crate) fn identity(&self) -> &Identity {
        public: bool,
        read
        read
        read.and_then(|()| self.the_stated_leaves_are_read(reads, told.mod_lines))
        read.unwrap_or_else(|payload| {
        reads: &[GuestUse],
        reads: &[GuestUse],
        reason = "as for MayCite::rows: a yes that comes of it is noted and written down"
        reason = "as for MayCite::rows: a yes that comes of it is noted and written down"
        reason = "as for MayCite::rows: a yes that comes of it is noted and written down, look by look"
        reason = "every id that is asked about stands in the group's tree or on its `unfolding` line, so it has a read whose hash covers the row's name and kind; a no is a refusal; the files of other rows are read only to find the looks that MayCite writes down"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "for a display: nothing that is built or checked hangs on how the print spells a name"
        reason = "it follows only rows that were asked for"
        reason = "it goes through the stated imports' tables. Nothing comes of that but a yes to a citation, which is noted (MayCite::lets_through) and written down (MayCite::write_down), or a refusal"
        reason = "the id stands in the group's tree, so the group has a read of the row"
        reason = "the mark and the row of a global that stands in the group's tree, which has a read; the answer is a yes or a refusal"
        reason = "the names of globals that stand in the group's tree, each of which has a read; the answer is a yes or a refusal"
        records: Records<'_>,
        refused: Vec<String>,
        reject_under_no_name(&mut self.admit, &bug);
        reject_under_no_name(admit, err);
        rename: Option<Name>,
        rename: Option<Name>,
        rename: Option<String>,
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        return Err(checks.bad(
        return Err(checks.bad(
        return None;
        row: &GlobalEntry,
        rows,
        rs.into_iter().try_for_each(|r| self.root(*r, ast))
        rs: impl IntoIterator<Item = &'r crate::ast::TmRef>,
        scope: &GuestScope<'t>,
        scope: &GuestScope<'t>,
        scope: &GuestScope<'t>,
        scope: &GuestScope<'t>,
        scope: &GuestScope<'t>,
        scope_globals: &GlobalTable,
        scope_globals: &GlobalTable,
        ScopedKind::Data(d) => std::iter::once((d.name, GlobalKind::Sort, None))
        ScopedKind::Function { name, .. } => vec![(*name, group.sealing.kind(), None)],
        ScopedKind::Mutual(ms) => ms.iter().flat_map(declared_of).collect(),
        ScopedKind::Open { defines, .. } => (defines.iter())
        ScopedKind::Record(r) => vec![(r.name, GlobalKind::Record, None)],
        ScopedKind::Ruleset { name, .. } => vec![(*name, GlobalKind::Set, None)],
        ScopeError {
        ScopeError {
        ScopeError {
        scoper.held_as = Some(&held_as);
        scoper.lent_levels = &scope.levels;
        scoper.tactics_refused = refused.map(|it| it.global).collect();
        scoper: &crate::scope::Scoper<'_, 't>,
        self
        self.acyclic(ast)?;
        self.admit.asked_outside.extend(scoper.asked_outside());
        self.admit.asked_outside.extend(scoper.asked_outside());
        self.admit.caught.borrow_mut().extend(caught);
        self.admit.instances.truncate(self.admit.instances_brought);
        self.admit.instances_read.clear();
        self.admit.kernel_prefix = prefix;
        self.admit.led_into(scoper.walked());
        self.admit.led_into(walked);
        self.admit.lists_all_that_was_caught();
        self.admit.looked_at.absorb(scoper.looked_at());
        self.admit.looked_at.absorb(scoper.looked_at());
        self.admit.note_types = true;
        self.admit.pack = next.map(|module| crate::incr::reuse::PackFile {
        self.admit.settle(names.toks(), &mut self.scope_globals);
        self.admit.table.around_an_entry(&self.module, loaded)
        self.admit.table.home.mounts.written(path).into_owned()
        self.admit.table.table_made(&exports);
        self.admit.unscoped_instances.clear();
        self.asked.absorb(asked);
        self.asked.absorb(scoper.asked());
        self.begin(module);
        self.begun.push(module.to_string());
        self.begun_from.push(self.scope_globals.len() as u32);
        self.blocks = BlocksSoFar::default();
        self.builders.set(nth.saturating_add(1));
        self.by.take();
        self.change_packs(None);
        self.change_packs(Some(module));
        self.elaboration_from_records().is_empty()
        self.elaboration_from_records().is_empty()
        self.entry.as_ref()
        self.export(tk, group.scoped(), &minted);
        self.exports()
        self.global(g).is_some()
        self.global(g).is_some() && self.admit.table.whether_it_waits_or_not(g).instance
        self.global(g)?;
        self.group
        self.group == other.group
        self.group.ast.derive_nothing();
        self.group.pattern_variables(names.toks())
        self.header.by_line = by_line;
        self.header.children = (given_children.iter().map(|c| Unmarked::of(c).kept())).collect();
        self.header.levels_of_another = scoper.levels_of_another();
        self.hears_of_tickets(names.toks());
        self.hears_of_tickets(names.toks());
        self.hears_of_tickets(tk);
        self.in_the_scope(names, at, scope, |scoper, _| {
        self.in_words.push((line.clone(), in_words));
        self.left.extend(self.open.drain(shared..));
        self.lines.push((line, found));
        self.looks().field_of(record, name.canonical())
        self.looks().whole_row(g)
        self.maker.malformed(at, what)
        self.may_begin(module)?;
        self.namespaces
        self.open.extend_from_slice(&under[shared..]);
        self.open_what_is_shut(None);
        self.paths.iter().map(path).collect()
        self.print_leaves_out(tk, &minted, "its front end refused it", under);
        self.printing = Some(Default::default());
        self.refused_under(names, None, (declared, false), err)
        self.refused_under(names, under, (declared, begun.is_a_pattern()), err)
        self.reports_from.push(self.admit.decls.len());
        self.scope_globals.rewind(rows);
        self.sets.clear();
        self.settle_what_names_pass(&mut kept);
        self.stack
        self.submit_refused(names, declared, err)
        self.submit_so(names, group, true)
        self.table.entry(line).inspect(note).is_some()
        self.tables.iter().filter(move |table| {
        self.tables.push(table);
        self.tok(t)?;
        self.tok(t)?;
        self.tok(t)?;
        self.went_down.borrow_mut().insert(file, looked);
        so_far: &Scoped,
        Some(
        Some(
        Some(&self.admit.table.whether_it_waits_or_not(g).level_names)
        Some(&self.imports[*self.imports.naming.get(module)?].1)
        Some((self.asked.named(table, crate::scope::PARAMETERS).first())?.global)
        Some(_) => blocks.insert(table.module.clone()),
        Some(format!(
        Some(found)
        Some(NoKey::BoundUnderItself(name)) => Err(checks.bad(
        Some(NoKey::NoListOfArguments(at)) => Err(checks.bad(
        Some(NoKey::TooDeep(at)) => Err(checks.too_deep(at)),
        Some(NoKey::Unbound(id, at)) => Err(checks.bad(
        Some(NoKey::UsesABlank(at)) => Err(checks.bad(
        Some(print)
        Some(self.asked.takes(self.line_naming(module)?.as_ref().ok()?))
        sort: crate::ast::GlobalId(0),
        sought: &[&(crate::ast::GlobalId, crate::ast::Passes)],
        sought: &[&(crate::ast::GlobalId, crate::ast::Passes)],
        spellings: &[Name],
        stack,
        stack.extend(kids.iter().copied());
        stack: antt_terms::StackBudget,
        stated.sort_by_key(|it| !it.1.is_empty());
        std::mem::take(&mut admit.brought_as_path),
        std::mem::take(&mut admit.covered),
        std::mem::take(&mut self.admit.info)
        stream.grow(toks);
        stream.syntax = syntax;
        String::new(),
        Submitted {
        Submitted {
        Submitted {
        super::audit_what_came_on_trust(&self.admit.globals, &self.admit.table);
        super::checks::was_not_given_up(start_over).map_err(OpenError::Refused)?;
        super::hold_the_rows_to_the_kernel(&globals, 0, rows);
        super::import_prelude(&mut scoper, &self.prim_exports);
        super::import_prelude(&mut scoper, &self.prim_exports);
        super::import_prelude_but(&mut scoper, &self.prim_exports, &not_open);
        super::modules_from_cache(&self.admit.table.built_in_from_cache, &self.imported).collect()
        super::modules_from_cache(&self.built_in_from_cache, &self.imported).collect()
        super::Status::Rejected,
        t.ix() < tk.tokens().end() as usize && tk.is_a_place(tk.span(**t))
        table,
        table.in_an_entry_over(std::sync::Arc::clone(&loaded));
        table.map_or(Vec::new(), |it| self.asked.named(it, spelling.canonical()))
        table.prim = Some(prim);
        table.reach.names().map(|(_, _, file)| file)
        table: (&ModuleExports, usize),
        table: GlobalTable,
        tables.iter().flat_map(move |t| {
        tables: &'t [Arc<ModuleExports>],
        tables: Vec<Arc<ModuleExports>>,
        taken.extend(brought.map(|it| it.spelling.clone()));
        taken.extend(named.into_sorted().map(|it| it.0));
        taken.extend(self.header.children.iter().map(Unmarked::to_string));
        taken.extend(self.header.modules.iter().map(|it| it.spelling.to_string()));
        taken.extend(Vec::from_iter(parts.map(str::to_string)));
        takes: crate::ast::GlobalId,
        tell_what_it_binds(admit, tk, group, binders);
        text: &str,
        text: &str,
        text: text.as_str().into(),
        texts: &crate::print::Texts,
        then: impl FnOnce(
        then: impl FnOnce(
        tk,
        tk.tokens().kind(t) != TokKind::Rw(Rw::Underscore)
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        tk: Toks<'_>,
        todo.extend(g.below());
        told.taken.extend(preludes.filter(twice).cloned());
        told: ForTheHeader,
        true
        ts.iter().try_for_each(|t| {
        type Path = (Arc<str>, String, Option<crate::ast::Fixity>, bool);
        under: Option<Vec<crate::scope::ModuleId>>,
        under: Option<Vec<crate::scope::ModuleId>>,
        unfoldable: bool,
        use antt_terms::level::{Level, LevelParam};
        use antt_text::show::ROOT_WORD;
        use antt_text::show::{Home, Start, Ways};
        use crate::ast::Cof;
        use crate::ast::GlobalId;
        use crate::ast::Head;
        use crate::ast::Level;
        use crate::ast::TuplePat;
        use crate::ast::{Arg, Head, LamBinder, Tm};
        use crate::ast::{Arg, LamBinder, LetPat, Tm};
        use crate::ast::{Arg, Tm};
        use crate::ast::{ArgPat, Pat};
        use crate::build::{Let, LetBind, Var};
        use crate::elab::in_its_block;
        use crate::plugin::Refusal;
        use crate::print::Gives;
        use crate::print::{AsBuilt, Held, Kind, Listed, Part, THE_MODULE};
        use crate::print::{How, Kind, Listed, OfTheWhole, Part, THE_MODULE};
        use crate::print::{Kind, Listed, THE_MODULE};
        use crate::print::{Line, Stands};
        use crate::print::{Part, Source, Stands};
        use crate::scope::OpenedFrom;
        use crate::scope::ScopedKind;
        use crate::scope::ScopedKind;
        use crate::scope::ScopeErrorKind as Kind;
        use crate::scope::{ClauseLhs, ScopedKind};
        UseLine {
        UseLine {
        uses: &[UseLine],
        uses: &[UseLine],
        uses: &[UseLine],
        variables.dedup_by(|(id, name), (first, shown)| {
        variables.sort_by_key(|(id, name)| (*id, name.contains('.')));
        Vec::from_iter(std::collections::BTreeSet::from_iter(all))
        Vec<(crate::ast::BinderId, String)>,
        Vec<crate::print::Held>,
        Vec<crate::print::Held>,
        Vec<crate::report::Caught>,
        Vec<crate::report::Caught>,
        Vec<crate::scope::OpenedHere>,
        Vec<crate::scope::PatternRead>,
        Vec<crate::scope::PatternRead>,
        Vec<String>,
        verdict_is_wanted: bool,
        wanted: &[(crate::ast::GlobalId, crate::ast::Passes)],
        ways.retain(|it| in_view(&it.1) && it.1.all_given() && free(&it.2));
        ways.sort_by_key(|it| (it.0, it.2.contains('.')));
        what.push(
        what.push(format!(
        what.push(format!(
        where_fns: &[crate::token::TokIx],
        where_fns: &[crate::token::TokIx],
        while !level.is_empty() {
        while let Some((from, rows, table)) = todo.pop_front() {
        while let Some((g, outer)) = todo.pop() {
        while let Some((node, mut given)) = todo.pop().filter(|_| left_out.is_none()) {
        while let Some((owner, written)) = known.get(next).cloned() {
        while let Some((path, table, given)) = todo.pop_front() {
        while let Some(c) = todo.pop() {
        while let Some(g) = todo.pop() {
        while let Some(l) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Some(table) = todo.pop() {
        while let Some(table) = todo.pop() {
        whole: impl Fn(&str) -> Option<(String, usize)>,
        why: &'static str,
        words: format!("not found: {}", crate::scope::NO_EXTENSION_SHIPS_IT),
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        |g: crate::ast::GlobalId| -> std::sync::Arc<str> { table.get(g).name.as_str().into() };
        |t: crate::token::TokIx| t.ix() < tk.tokens().end() as usize && tk.is_a_place(tk.span(t));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &group.scoped().kind
        } = admit;
        } = elaborate_graph(
        } = self;
        } else if matches!(row.1, GlobalKind::Con { .. }) && sort_dropped {
        } else {
        } else {
        } else {
        } else {
        } else {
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
        }) {
        }));
        }));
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
        });
        })?;
        })?;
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
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg_attr(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(
    #[expect(clippy::disallowed_fields, reason = "this is the print")]
    #[expect(clippy::disallowed_fields, reason = "this is the print")]
    #[expect(clippy::disallowed_methods, reason = "as above")]
    #[expect(clippy::disallowed_methods, reason = "this is the print")]
    &'a [crate::print::How],
    &'a [crate::print::OfTheWhole],
    &'a crate::hash::TextSet<String>,
    (declared, marked): (&[Row], (bool, bool)),
    (groups.iter().filter(|g| g.installed))
    (level_names.iter().filter(in_table))
    (may_cite, rows): (Option<&MayCite>, Option<Rows<'_>>),
    (module.char_indices())
    (opened.iter().filter(|o| o.by_an_open())).filter_map(|o| o.spelling())
    (out, own, with_sort)
    (refuse(admit, tk, table, declared, &err), Some(err))
    (rows, err, refused)
    (written, generated)
    ) -> (
    ) -> (
    ) -> (
    ) -> (
    ) -> (Vec<crate::print::Line>, crate::print::Texts) {
    ) -> bool {
    ) -> crate::hash::Set<crate::scope::FileId> {
    ) -> crate::print::Row {
    ) -> impl Iterator<
    ) -> impl Iterator<Item = &Arc<ModuleExports>> {
    ) -> MayCite {
    ) -> Option<crate::ast::Fixity> {
    ) -> Option<crate::scope::FieldsOpened> {
    ) -> Option<Looked> {
    ) -> Option<String> {
    ) -> Privacy {
    ) -> Result<(), (crate::plugin::Refusal, Option<String>)> {
    ) -> Result<(), (crate::plugin::Refusal, Option<String>)> {
    ) -> Result<(), crate::plugin::Refusal> {
    ) -> Result<(), ScopeError> {
    ) -> Result<(), ScopeError> {
    ) -> Result<(), ScopeError> {
    ) -> Result<bool, ScopeError> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<Entry<'t>, OpenError> {
    ) -> Result<Entry<'t>, OpenError> {
    ) -> Result<GuestUse, crate::plugin::Refusal> {
    ) -> Result<R, crate::plugin::Refusal> {
    ) -> Result<R, crate::plugin::Refusal> {
    ) -> Result<Vec<bool>, crate::plugin::Refusal> {
    ) -> std::collections::BTreeSet<crate::scope::FileId> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t> {
    ) -> Submitted<'t>;
    ) -> UseLine {
    ) -> Vec<(String, &Arc<ModuleExports>)> {
    ) -> Vec<crate::print::Giving> {
    ) -> Vec<crate::print::Listed> {
    ) -> Vec<crate::print::Listed> {
    ) -> Vec<crate::scope::Reached> {
    ) -> Vec<crate::scope::Reached> {
    ) -> Vec<String> {
    ) = (maker, fault)
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    );
    );
    );
    );
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    )]
    // (a stated import is a line that names a module)
    // (as an import line that is refused stops a file)
    // (each node once per clause: a term may be shared between two places. `seen` is the
    // (in a file only a plug-in's nodes can be at fault. Another front end binds what a plug-in left
    // (the file of the module in hand: not only a checked file's groups come here, but also those of
    // (with the names of its clauses' `where`-functions, at any depth: one may call itself; a member
    // an imported module that imports syntax)
    // for it to bind, so there the fault is taken for its own)
    // function's, one slot per node, marked with the clause's own number)
    // key's, which is then never taken of a group that fails them)
    // no token declares two where-functions, at whatever depth, or one and a member of the group: the elaborator finds one by that token
    // only the names that are names of the lent table: the refusal may be of one that is not
    // the two scoping checks, asked of the walk that knows which form binds what (the incremental
    // whose own token is outside the table is refused where it is declared)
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
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///     entry.submit(&other, &built);
    ///     entry.term(&mut own, &mut g, at, &scope);
    ///     g.clause(Lhs::Alias, body, Vec::new(), at);
    ///     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    ///     let (ty, body) = (g.placeholder(at), g.placeholder(at));
    ///     let built = g.function(own.name(&x_name, at).unwrap(), ty).unwrap();
    ///     let lent = Var::named(&mut other, &x_name, at).unwrap();
    ///     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
    ///     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
    ///     let mut g = entry.builder().group(&[], &[]);
    ///     let mut g = entry.builder().group(&[], &[]);
    ///     let scope = GuestScope { locals: vec![(x_name.clone(), lent)], ..GuestScope::default() };
    /// "the scope checker's doors").
    /// #     entry.term(&mut own, &mut g, at, &scope);
    /// #     g.clause(Lhs::Alias, body, Vec::new(), at);
    /// #     let (mut own, mut other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
    /// #     let (ty, body) = (g.placeholder(at), g.placeholder(at));
    /// #     let built = g.function(own.name(&x_name, at).unwrap(), ty).unwrap();
    /// #     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
    /// #     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
    /// #     let mut g = entry.builder().group(&[], &[]);
    /// #     let mut g = entry.builder().group(&[], &[]);
    /// #     let scope = GuestScope { locals: vec![(x_name.clone(), lent)], ..GuestScope::default() };
    /// # branded(|a| branded(|b| {
    /// # branded(|a| branded(|b| {
    /// # let at = Span::new(0, 1);
    /// # let at = Span::new(0, 1);
    /// # let at = Span::new(0, 1);
    /// # let at = Span::new(0, 1);
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # let x_name = antt_elab::names::Name::atom("x").unwrap();
    /// # Panics
    /// # Panics
    /// # use antt_elab::session::{CheckOptions, NoModules, entry::Entry};
    /// # use antt_elab::session::{CheckOptions, NoModules, entry::Entry};
    /// # use antt_elab::session::{CheckOptions, NoModules, entry::{Entry, GuestScope}};
    /// # use antt_elab::session::{CheckOptions, NoModules, entry::{Entry, GuestScope}};
    /// # use antt_elab::{build::Lhs, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{build::Lhs, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # use antt_elab::{build::Var, names::{NameTable, branded}, span::Span};
    /// # }));
    /// # }));
    /// ([`crate::ast::Passes::at`])
    /// ([`crate::build::Group::hoisted`]) and binds them around the node; the builder takes a use before
    /// ([`crate::items::KernelItems`]).
    /// ([`crate::items::KernelItems`]).
    /// ([`crate::plugin::names_in_term`] has those). What the scope's leaves read is kept as for [`Entry::term`], which refuses the same scopes. The term is parsed, and its names are not looked up.
    /// ([`crate::plugin::Scope::generated`], [`crate::build::Group::local`]) and leaves the variable with
    /// ([`crate::plugin::Scope::group`]). There is one exception: if a plug-in left another group in the
    /// ([`crate::plugin::Scope::handed`]): what it binds around the term, lent to the text as well (`locals`) or not. The list is no part of the text's scope: no text sees
    /// ([`crate::print::How`]), and the whole is written and read again. One that the reader refuses stays, under a line that says
    /// ([`crate::print::lines`]), and what was kept is walked again under the header with those lines; so too if the first walk met a section that it could not write. It is walked yet again while a walk finds a name
    /// ([`crate::scope::Scoper::exports`] for a module made this way)
    /// ([`crate::scope::Scoper::waits_on`])
    /// ([`crate::scope::Scoper::waits_on`]).
    /// ([`Entry::term`])
    /// ([`Entry::term`]): what the cached file of a module that its plug-in fills is held to ([`fill`])
    /// ([`Self::the_stated_leaves_are_read`]).
    /// ([`super::Entry::submit`]), because a [`Session`] can neither begin nor import a module. (It also refuses an `open` of a record
    /// (`antt_text::digest::Hashed`: two of a definition, one of a data or record declaration), by
    /// (a module's groups come together); the name of a module the import lines loaded; and a
    /// (A written binder's id is its place, which anybody can state. In a host's group the host
    /// (References past the arena are another check's; they are skipped here.)
    /// (tests) [`NameRef::of_any_table`].
    /// (tests) after [`Entry::open_recording`]: each module's records, in the order the modules were begun
    /// (tests) after [`Entry::open_recording`]: the packs of the modules not begun yet, and the records of those that have ended
    /// (tests) What tells it from every other entry, for [`Built::from_scoper`].
    /// (tests) What the session's options fix for every group key.
    /// (the name itself was what the front end refused, say). A `Declared` whose name is not a name
    /// [`crate::build::MisuseKind::TooDeep`], which its closer returns. In a group that held no misuse
    /// [`crate::elab::Table::around_an_entry`] of the module in hand.
    /// [`crate::plugin::BuiltModule::reads`] leads. Where a plug-in fills a module that exports syntax, a leaf may also name that module: it finds the syntax, and what the module
    /// [`crate::plugin::Filling::settle`]
    /// [`crate::records::Pack::of_this_run`]
    /// [`crate::scope::Admit::fields_ahead`], for the tests' driver.
    /// [`crate::scope::Scoper::levels_of_another`]
    /// [`crate::scope::Scoper::with_given_children`], each with whether it is `pub`
    /// [`crate::scope::Scoper::with_homes`]
    /// [`crate::scope::Scoper::with_mod_lines_for_the_leaves`]
    /// [`crate::scope::Scoper::with_private_links`]
    /// [`crate::session::passed_on_below`] reads headers alone, so it takes no line that states a level for a way to what the line brings.
    /// [`Elaborating::may_cite`]
    /// [`Entry::exports`] for a plug-in, which can then go through the table of each module that a row denotes: so all that each such
    /// [`Entry::global`].
    /// [`Entry::open`] for a run that installs what it can of `records`, as a check over a cache directory does, and leaves its own in
    /// [`Entry::read_otherwise`], with the table's rows as they were afterward. The reading is part of a display: if a check of antt's own fails in it, that is added to what
    /// [`Entry::submit_refused_group`]. (Provided: a session that prints nothing has no use for the group.)
    /// [`Entry::submit_refused`] of a group that the front end had `begun` to build. All that is taken from it is its mark `pattern` and which `module _` blocks it stands in: in a print of
    /// [`Entry::submit_refused`], whose [`Declared`] takes a [`NameRef`]: a written or given name.)
    /// [`Entry::submit_refused`].
    /// [`Entry::submit`] gave, which are the session's. It is for a front end that joins several of
    /// [`Entry::submit`], [`Entry::submit_refused`] and [`Entry::term`], and a plug-in's dies with the plug-in's `fill`.
    /// [`Entry::submit`].
    /// [`Finished::elaboration_from_cache`]: settled when the entry was opened.
    /// [`Finished::elaboration_from_records`] of the groups submitted so far. Each call walks them
    /// [`Finished::is_clean`] of the run so far. While both lists are empty, each call walks every
    /// [`Finished::opened_for_nothing`]
    /// [`Finished::plugins`]: settled when the entry was opened.
    /// [`Finished::records`].
    /// [`GuestScope::opened_outermost`] would be in scope there. For a host that makes what it lends only if the term can mean it. The term's own binders play no part
    /// [`ModuleReport::handles`]
    /// [`Self::read_in_the_scope`]. The host may drop a refusal, so one that another run need not repeat costs the module its file ([`crate::plugin::Refusal::sticks`]).
    /// [`super::CheckOptions::allow_holes`] one that stands by its signature counts as admitted. It counts as a look at the row.
    /// [`super::print_modules`] has an entry keep them.
    /// [`UseLine::applied`], over the level parameters of the group that the term goes into
    /// `(x → h)` there, as its `h`
    /// `(x → h)` there, as its `x`
    /// `+` or `⊔` (the signs of level expressions), is rejected the same way, whole, as the text's mistake: `refused` stays `None`. So is one
    /// `+` or `⊔`. A name that the module's header has made a name of the module already, or that a rule set shares with another declaration. The data type or record whose kernel name is a module
    /// `.*`; of a leaf that brings syntax, the path of the group that it stands in. A `package.` before the tree is no part of it ([`GuestUse::rooted`]).
    /// `<library>.<module>`, [`crate::project::Project::name_of`]): build the prelude, load and admit what `imports` name (antt modules, from
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```compile_fail,E0521
    /// ```compile_fail,E0521
    /// ```no_run
    /// ```no_run
    /// `a.b.*`: every name of the module `a.b`. antt parses and formats the form, but only a file's header may use it: such a leaf is refused when it is read
    /// `a.b.{syntax ⟦◌⟧ [as ⟪◌⟫]}`: the syntax `name` of the plug-in's module `a.b`. A syntax's name is no [`Name`]: it may hold a space, `quote {◌}`
    /// `bug` is reported rejected under no name, at its own place, and is [`Submitted::refused`].
    /// `Err`, and nothing is kept: `words` hold a character that no text of antt's may hold, in a comment either ([`antt_text::lexer::is_forbidden`]), so that no print with them
    /// `Err`: a text wrote the name of a library that is mounted elsewhere.
    /// `Err`: the first line that is refused, and the module for want of which it is, if that is why
    /// `exporter`: the module whose syntax the citing node was built for, if it was built for a use of syntax.
    /// `false` while some are shut ([`Imports::shut`]): then `tables` has the others, in any order, and a no is no answer
    /// `files`, less those that declare a global of a row that was asked for.
    /// `GlobalTable::rewind` takes out again was added within one module: so a row of this file is the module's that was begun last at or before it
    /// `lines` with each reason in antt's words: what [`Entry::import`] and [`Entry::imports`] lend
    /// `M.S` beside it; [`Entry::submit`] refuses the declaration if the module came first).
    /// `names`' text, lexed, parsed and scoped by antt's own rules in `scope`, as a node of `g`. The
    /// `None` where the kernel holds no item for the declaration itself. The item is found by the
    /// `package.` stands before the tree. The leaf means the same without it, since such a leaf meets no scope: only what antt says of the leaf repeats the word
    /// `Prim.Derive` and `Prim.Cof`, which a term names with no line
    /// `Some` if the session refused the group as malformed (the checks of [`Entry::submit`])
    /// `term` under a `let instance` for each of [`Self::instances`].
    /// `where`-function has no id, whatever declares it. Always empty from
    /// `{x}` or `⦃x⦄` there
    /// A `module _` block is filled once: the groups that stand in it are submitted one after another. A group that enters a block again, after a group outside that
    /// a citation was let through.
    /// A comment on the group that is submitted next, for whoever reads the module's print ([`super::print_modules`]): each line of `words` stands there as a `--` line, right
    /// a dotted prefix of, the name of a module begun in this entry or loaded by its import lines, or with a level parameter named
    /// A file that is shown wants ONE row that denotes a global of it. What is recorded of a row's spelling has the name of what the row
    /// a file's imports are), and fix the limits, the native extensions and the cache from `opts`,
    /// a generated one (a row is a spelling, and no text spells that name)
    /// A group antt's own scope checker made, to submit to `entry` (the tests drive an entry with it).
    /// A group of another entry's builder says nothing of blocks.
    /// A group one of the surface builder's closers finished, and the entry of the builder.
    /// A group that a builder of another entry made is refused too, and nothing of it is read: none
    /// A group that a builder of another entry made is refused, and nothing is written into it.
    /// A group the front end itself rejected (a scope error of its own language): the names it
    /// A group with a data type or a record whose kernel name is, or is
    /// A leaf that no text wrote.
    /// A longer path hides nothing under its first name, and holds unless that is a variable. It is a spelling that is refused: a module's path to the same item is read. In [`GuestScope::instances`] it is passed over.
    /// A mention of the variable `x`. In a FILE, what a plug-in made mentions no variable whose name
    /// a module, and nothing else: what a text writes as a path with no braces, `use a.b.c`
    /// a name in braces, `a.b.{c [as d]}`: an item
    /// A name that antt finds by its spelling, or that declares what a generated name may not: it
    /// a node for each module that the import lines loaded, directly or through another, and for each that was begun: which modules there are, for whoever asks which of them
    /// a path with no braces round it, `a.b.c [as d]`: a module
    /// A record field's are those of the field's own type. It counts as a look at the row.
    /// a record), but for the blocks named below: each declaration's own names (a data
    /// A reference into the group's arena held outside it (a signature, a clause's body, a
    /// A row under `module _` blocks begins with their parameters, as a use outside the blocks takes them. A constructor's arguments are its fields.
    /// A scope that lends a variable of another table does not compile:
    /// A session that elaborates nothing. It makes every check that the real one makes but one: that a
    /// a stated import yields what they pass, and else with the levels written out.
    /// a tuple's or a record's pattern after a `λ`, or before a `←`
    /// a tuple's or a record's pattern of a `let`
    /// a value it comes before a field `x`, which is still `(T).x`. With none, the path is `names`, two or more, and its first name is no term by itself.
    /// a whole path, as a loader fetches a text's. Nothing is elaborated, and nothing that the reading looks at or asks is kept. The caller takes
    /// above the group, in the group's own `module _` blocks. Words of several calls stand in the calls' order. If the print leaves the group out, they stand above the line that says
    /// After an `Err` the group can be gone on with. It holds nodes that nothing mentions, and whatever a
    /// all: of the group just submitted, [`Submitted::installed`] says the same at once.
    /// An item under its own name.
    /// an item's member comes first
    /// an item, and nothing else: what a text writes as a name in braces, `use a.b.{c}`
    /// An unwinding that leaves this call (a plug-in's panic, say) leaves `g` hollow and `names` half
    /// An unwinding that leaves this call (the term arena full, say) may leave the group half
    /// and a record's fields (reached only through the record). A private member's row says `public: false`. Each has the fixity
    /// and antt may answer `Ok`. antt does not yet count every kind of node that it makes (`build.rs`,
    /// and hashes, its auxiliaries, and [`crate::report::KernelView::depends_on`], before any closure.
    /// and it holds nothing that one entry reads otherwise than another
    /// and its `mutual` members among them; and what it noted in the telescopes of the blocks around the group, unless an earlier
    /// and projections from either. This takes neither yet.)
    /// and the imports' rows, and it enters rows of its own between and after a group's declared
    /// and their order are a text's. What it asked of other modules' tables, what it looked at and where the names led are kept as
    /// and through `most` of them at most.
    /// another front end
    /// another tactic does inside (`search` also closes goals as `cc` and `omega` do; `simp` and `rw` seek side conditions as `search` does), the bare signs of cofibrations and what a plug-in builds are not held to it.
    /// antt as the GUEST of the front end's text: the antt term written at `at`, a range of
    /// antt builds past the bound on nesting comes back `Ok`, and `g` then holds a
    /// antt's own scope checker, from a file antt read
    /// anyway; and no child counts as absent, since the header's children are given.)
    /// apart. Cache keys hold a block's number, so a front end that wants
    /// are not all data types or all functions, or do not spell the same list of level parameters:
    /// are read, and the header is kept for the print.
    /// as [`super::LibraryChecked::opened_for_nothing`], of what the imports brought in
    /// asked about ([`super::CheckOptions::record_info`], which [`Entry::open`] takes out of its options).
    /// becomes of it then (admitted, rejected, skipped, left with holes or unsolved, or taken from
    /// before admitting anything of it, or, from [`Entry::submit_refused`], if some of what it was
    /// Before anything of it is admitted the group is held to what its maker cannot be trusted
    /// begun in this entry or loaded by its import lines (`namespaces`), or a dotted prefix of one: its members'
    /// between them: a later group mentions an earlier module's declarations by the ids
    /// binder's type): it must be a node of that arena.
    /// binds, and may share its variables with its plug-in.)
    /// block or under other blocks than before, is refused as a malformed one is: no text writes a block in two parts, so its module would have no print that reads back.
    /// block's every member's, and its clauses' `where`-functions' at any depth
    /// branded(|a| branded(|b| {
    /// branded(|a| branded(|b| {
    /// bring, nothing lent or `opened`, no name of the prelude that is open, no library that the term may name, no part of an operator; and so for each part of the spelling, if it is an operator's. Any other is left out in silence, and a text that wants it writes a projection. Two of these
    /// broken when the type gets a field more.
    /// brought. Over a project the name also says whose dependencies `imports` are held to: those of the library that `resolve` gave
    /// bug. `None` for a group that was admitted, or that the elaborator or the kernel rejected.
    /// build's own, and a cached file is held to the build.)
    /// builder with `module _` block numbers of its own, so the blocks of two of them are told
    /// builder: nothing of the group has been held to anything yet.)
    /// built-in `Prim.Axiom` is not open: give it an import line like any other module. (No look at it is written down: it is the
    /// by names alone what binds, so the list is final before the group is submitted, and no record or cached file changes it. It holds what the host built and what a plug-in had antt
    /// call leaves out.
    /// can mention them and be told that they depend on an unadmitted declaration, and the group is
    /// cofibration variable, which `locals` cannot hold; [`crate::build::Group::local`] takes those too. A use of one that nothing binds is refused when the group is submitted.
    /// comes with both: which leaves stand together is not stated. Nor is a leaf read here that leads into the module itself, where the module lends syntax.) What the reading asked of other modules' tables and what it looked at are kept, so that the module's checked file is held to them. Where
    /// contiguous.
    /// could be read. A check answers the same.
    /// declaration).
    /// declare by, whose text no text can declare.
    /// declared under `private` (or the front end's word for it): it stays out of the export set
    /// declares an item ([`crate::elab::Table::module_of`]). `None` in an entry that a plug-in fills inside a file's check: there the table has what lies around the module
    /// declaring name and its place, and of two admitted declarations of one name at one place the later
    /// definition held to its module's report by then ([`super::hold_the_rows_to_the_kernel`]). `None` for a module of a graph that its plug-in
    /// denotes, which says its module ([`crate::scope::Looks::file_of`]): so the yes stands while the record does. If such a row
    /// dotted names that the host lends, and names that it binds and refuses ([`Lent::Refused`])
    /// each `open` of a bare definition that was submitted and found right, or installed from a
    /// Each declaration so far by its name, with what the kernel holds for it ([`Entry::kernel_views`]).
    /// each declaration's own names (less what is left out above), as written.
    /// Each import line given to [`Entry::open`], in that order, with the export set it loaded
    /// Each leaf that is stated for the module's terms is read once, by itself, as it is read when a term comes with it ([`Entry::term`]). So a leaf with which no term comes is refused
    /// Each use of imported syntax in the term calls its plug-in's `build`, which gets `g` as its
    /// elaborate it: the group's own [`crate::incr::GroupRecord::installed`]. It is set for a group
    /// End the module the groups so far were submitted in and begin `module`: the kernel names of
    /// End the module: its declarations settled and ordered by place as a file's are, with the
    /// entered: its names declared, their rows empty. The entry's tables are not vouched for after
    /// entry.submit(&own, &built);
    /// Every axiom of the imported modules ([`super::axioms_of`]), then the entry's own, whether or not anything rests on it.
    /// every begun module's name, every imported module's (loaded or not), and each dotted prefix of
    /// every group the checks passed. Ids are opaque: the real session's start after the prelude's
    /// Every item that the kernel holds so far, each with the items that it mentions directly
    /// Every item that the kernel holds, each with the items that it mentions directly
    /// Every node of the arena (reachable or not: a node nothing reaches is never read, and one
    /// Every panic that this run caught while it elaborated, and went on from, each with the name of its module: the imported
    /// Every row of `tables` that denotes a global, with its table and the file that declares the global: table by table, and
    /// Export sets leave fields out: they are reached only through their record.
    /// exports so far. The prelude is open besides, but for `tactics_not_lent`. What is refused of a leaf is reported at its places, and of one that has none at the term.
    /// fails in it, that is added to `caught`, a line of the print says what is left out, and no verdict moves.
    /// file keeps its bytes while other names come to be passed on. Otherwise the first such row counts as asked for. (Then the plug-in
    /// file; whether it is in a front end's own language is that front end's business. The
    /// fills, whose run holds all its reports to the kernel at its end
    /// first, by the rule of [`super::Checked::elaboration_from_cache`], which says what it leaves out.
    /// For a group that `submit` refuses or rejects whole, and for a `mutual` block whose members
    /// for a term ([`Entry::term`]). The modules that the lines' paths led to join the imports that are stated for the module.
    /// For a test that builds or drives groups through an entry of its own: from here on the entry keeps what is submitted, to print it, as one
    /// For a test: the entry records the type at each node and name from here on, as an editor's session does of the file that it is
    /// For antt's prints in the group `g`, by names that mean these things to `scoper`: the `paths` that are lent, and the declarations that have something behind them; and one name for each
    /// for each name of `path`, where the beginning that ends with it ends in the host's text: from the start of the token that holds the name to the name's end. What is refused
    /// for each of `begun`: how many reports there were when it was begun
    /// for each of `begun`: how many rows `scope_globals` had when it was begun. All the entry's modules are one file to that table. Rows are added in order, and what
    /// for it, which later groups may cite. `under`: the `module _` blocks that it stands in, if they are known.
    /// For the module whose file is `own`, with `tables` for its stated imports, but for those whose files are `shut`.
    /// From [`Entry::submit_refused`]: the caller's own list, in its order, less the names that
    /// from an entry that a host opened: only a module that a plug-in fills reads records.
    /// front end sets it on every group it means to hide, groups of an enclosing private block
    /// group has told that. One sentence is said once, and so is that `?0` was read as a blank; but a note that is told only beside a
    /// group. HOISTING: `build` returns a use of a variable that it generates
    /// groups declared, say. Each is in scope as a declaration of the text's own block would be, so
    /// groups will be checked under, so that what it lets nest the check can follow. One serves the
    /// grown: neither of them, nor the entry, is to be used again.
    /// handed was unusable: a bug in whoever built the group, not the user's mistake. Or, with the
    /// Has `print` add to the module's print what the session calls `declaration`. The print is a display: if a check of antt's own
    /// has been asked for already, nothing is added. That is so for every id that the plug-in has from a table of a stated import, from an item
    /// has the id from elsewhere. The file's bytes move if a row of that file comes that stands before.)
    /// held to, and not on its `site`, which moves with a comment line in the declaring module and which the cache does not hold. All of
    /// helper that the kernel does not hold; a cycle in the kernel's mentions). We know no group
    /// holds by then.
    /// hole, say) is kept with `g`, and [`Entry::submit`] tells it in the report of the group that `g` becomes or goes into.
    /// how many builders it has made ([`Entry::builder`])
    /// How many entries at the end of `imports` are modules of rows at which a stated leaf ends. The plug-in may ask for them. No leaf begins at them: a leaf goes through the row, where
    /// How many level parameters the `module` line of `module` has, which an import line names. The module's file is held to that, and to which modules it passes on. To ask it of a part that shows no names stops the module.
    /// How many level parameters the module's line has, or the module whose parameters it takes: none if the host has made no line.
    /// How many levels a name of the row `g` can pass ([`crate::build::Group::global_at`]): those of the `module` line under which it was declared, or 0. It counts as a look at the row.
    /// how; and what the module's table then has otherwise ([`crate::print::tables_differ`]). `held`: of the groups that were kept, in their order, what came of writing each. The text is read as the module's own,
    /// if it stopped because the loader had no such module to give: the module, as the stated import or the `use` line writes it
    /// If it was submitted ahead and is not settled yet ([`crate::plugin::Filling::submit_ahead`]).
    /// implicit, what is private and fixities are in no digest
    /// import that is stated for the module, by a row of that table, an item of that module's or one that it passes on; through the modules
    /// imported module itself. (A plug-in does not make a run unclean,
    /// in the order in which the group declares them, as `minted` gives the written and the given
    /// IN WHICH ORDER, from [`Entry::submit`]. For a group that gets past the checks there, whatever
    /// included, is an `Err` instead and does not stay on `g`. In a group that held one, that one stays,
    /// included.
    /// installed group's rows and bears no mark, and a report can carry another declaration's name.
    /// is joined into.
    /// is written outside the use that it was called for: a body sees nothing of the text around it.
    /// It begins at the libraries: its first segment is the name of the module's own library or of one that this declares as a dependency, or `Prim`. It meets
    /// it held before) and no closer takes it.
    /// it hides an import of the same spelling. What it passes is read over the group's level parameters; a row of a table has it over its module's, so give it those first
    /// It is read where no variable and nothing lent or opened has that name, and it hides what `uses` and the prelude bring under it. (But see [`Lent::Refused`].)
    /// it may go into the words of a refusal.
    /// it, and the entry is not to be used again.
    /// it, no binder of the text's hides an entry, and a key need not be a name. Of several entries under one key the last counts. An entry may be a dimension or
    /// it; none if the set has no such row, if the line has no set, or if no line given to [`Entry::open`] names `module`, or the module of which it is a named block. Only what the
    /// item that the kernel holds.
    /// items that they are for are then written. An item gets a line if a `use` line of the module could come to it: through the table of an
    /// its binder.
    /// its files into one text: a declaration then has the same kernel name in every text its file
    /// its group (for a `mutual` block: its member) declared for it. A group that was refused or
    /// Its path, the names in their canonical spellings with dots between.
    /// its records found again makes the same blocks with the same builder in every run. The first
    /// Its report has what antt's scope checker noted in the terms that [`Entry::term`] read into it ([`Entry::noted_in`]).
    /// Keeps `group`, which has passed the session's check, for the module's print, whatever its verdict. `refused`: those of its declarations that were rejected or skipped.
    /// Keeps the handles of the tickets that the front end's table has given out since the entry last saw it ([`Entry::handles`]).
    /// kind `ResourceLimit`, because the group nests too deep for the stack that is left: nobody's
    /// lacks is passed over. antt's advice in such a term still writes a tactic by its bare name.
    /// last group did. Then nothing is noted of it. (A `mutual` block of no member, which a text's fixity lines alone make, says nowhere which blocks it stands in, and the
    /// last, unless `file` is that of the last module itself, a row of that module's table that denotes a global of `file`. Of several
    /// lent variable: its binder's own, else another plain name, else a path. The first list also has the names of `prim` that the scope covers, and each further plain name of a variable; the third has those further names alone.
    /// let lent = Var::named(&mut own, &x_name, at).unwrap();
    /// lies under, the kernel name of a data type or a record that they
    /// line given to [`Entry::open`] names it. It is handed to code that may go through it, so all that it says counts as
    /// list it here ([`Entry::is_an_instance`]). Give the whole term: under the `let`s nothing implicit is inserted after an argument that the host applies, and a data type's sort is no sort.
    /// looked at ([`crate::scope::Asked::hands_over`]).
    /// marked `pub`: the row is for every module. Else it is for this module and those below it
    /// marked `unfoldable`: whoever holds the row may unfold the definition that it denotes
    /// member, `T.con`. Where nothing is left, the leaf brings the module itself.
    /// member.
    /// mention its clause's earlier ones).
    /// mirror of [`crate::plugin::Plugin::build`]: a text, a place, a scope; a node. The host finds
    /// module that a leaf's path leads to must be at hand: among the lines given to [`Entry::open`] or the module's stated imports, `Prim`, or where a leaf of
    /// module that an import line of the entry reaches. A term read by [`Entry::term`] uses the syntax
    /// modules are not among them: what is private to one is refused to every module
    /// modules', then the entry's own, under the name of `report` ([`super::Checked::all_caught`]).
    /// must be written or given. `role` says what the name stands as, for the refusal.
    /// name is no module begun or imported in the entry, or a dotted prefix of one
    /// name is refused ([`crate::message::WhyNot::AtTheTop`], [`crate::message::WhyNot::NoSuchBeginning`]).
    /// name that is, or lies under, the kernel name of a data type or a record,
    /// names `M.S.…` would be that module's. (antt's own scope checker refuses the same of a file
    /// names no level that comes after the block's.
    /// names of the session that the host lends under spellings of its choice: what its earlier
    /// names, so a test never assumes a number or that ids are
    /// no scope, so no child of the module, no other line and no declaration covers that name. No prefix `package.` is read in it: `package` is a
    /// No term of the arena is part of itself: what walks a term by its parts would not come back.
    /// not (a file check says this once per run)
    /// not names of the table, and the constructors of a data type whose own name is not.
    /// Notes for the print that a group which the session did not take is left out of it: by the first of the names that were entered
    /// NOTES. What antt's scope checker notes of how it read a word of the term ([`crate::scope::PatternRead`]: that `?12` is a blank and no
    /// Nothing is added for a file to which rows lead that were all asked for, whichever kind let it through.
    /// numbers 2³⁰ − 1 blocks, each of the next 127 numbers 2²³ − 1, and a later one none: a block
    /// Of [`Self::all_behind`], the best path to each of `sought`, in the order of the paths.
    /// of `names` is left out, and a place of `err` outside the text is moved to its start: so are
    /// of a beginning is reported there. Of a leaf that brings syntax there is one place more, the last: that of the syntax's name. Empty, for a leaf that no text wrote
    /// Of a data type, or a `mutual` block of them as a whole: it gets no derived definitions (spec §6.7), which take long for many types. What needs one is refused:
    /// Of an `open` whose value the session has typed: the field that each name of its list names.
    /// of an entry that a host opened: how many definitions, data declarations and records the kernel held when the imports were in, each
    /// of each `use` line that was read, in their order: whether it brought a module, and whether it brought an item ([`crate::scope::Scoper::use_line`])
    /// Of each of `spellings`, whether it means nothing where the term at `at` is read in `scope`: whether a field so spelled of one more record in
    /// of its names is entered, and it is reported rejected under no name, at the start of the text.
    /// Of the definition that lists a `use` line's arguments. No text names it, so it may be private, and of a module that was not stated; how the module comes to it is noted where it can be.
    /// of the rows decides.
    /// of those modules alone.
    /// of those, what is not marked `unfoldable` ([`ModuleExports::sealed`])
    /// on ([`check_group`]). A group that fails is refused: nothing of it reaches the kernel, its
    /// One entry can hold several modules this way, one after another, with no import lines
    /// One group and the `where`-groups of its clauses. `outer_where`: the `where`-functions of
    /// One that needs them and has `{x}` or `⦃x⦄` among the binders that it begins with is refused: give its parts one by one.
    /// One walk over what was kept of the module in hand: the print is told which names the prelude, the header's rows and `lines` bring, how
    /// one's answers: give them a place each. Elaborated or installed from a record, it is the same.
    /// one: the names a data type or record may not have ([`Entry::clash`])
    /// ones'. This is the one way to such a declaration: the module does not export it. (A
    /// only if a name was asked of a part that may lack it, or of a module that was not had: a front end that stops reading its file says so itself.)
    /// Open `module`, by the name that its kernel items are to carry (a project's module:
    /// Opens the module of the import line that names `module`, or (`None`) of every line, if it is still shut ([`Imports::shut`]).
    /// or why it has none. All that each set says counts as looked at, as for [`Entry::import`].
    /// otherwise at the place of the `open` ([`GuestOpen::at`])
    /// over one text, for every group of the entry.
    /// own ([`GuestItem::name_at`]) is reported at that
    /// Parses the term at `at`, and hands it to `then` with a scope checker that has taken in `scope`.
    /// past those is a `Misuse`, and is told as a limit.
    /// Paths to the items of `sought` behind the module of `table`, where a line gives that module `given`. It goes down rows for modules only for what it still lacks,
    /// place of `g`, that group holds a misuse ([`crate::build::MisuseKind::LeftByPlugin`], or one that
    /// plug-in gave it for the declaration before the refusal, which is not a plug-in's to do
    /// print holds none: it is passed over.)
    /// Privacy is what [`Scoped::private`] says, on the group or on a `mutual` block's member: a
    /// ran no native code ([`super::trust_but_for_idle_axioms`]), and the session elaborated every group and every
    /// read inside a use of its syntax, but not what was read and dropped, nor the contents of a probe that do not scope.
    /// Read the `use` lines `uses` of the module, which its plug-in gave as data, and take the rows that they make into the module's
    /// reads it as it goes).
    /// record fields left out, each with the fixity its group declared for it
    /// record that an earlier run made of it: the record and the definition ([`GuestOpen`])
    /// Record values that are open outside everything else. A field is in scope only under a spelling that means nothing else here: no name or module that `uses`
    /// refusal at its own place is kept for each place. The second list: what of the first comes from telescopes.
    /// Refuse a whole call because of `bug`, a bug in the caller: enter no name and read no name table.
    /// refused ([`OpenError::Name`]) if the import lines reach a module of that name, or if it is, or
    /// Refused, with nothing changed: a name no module may have; one already begun in this entry
    /// rejected exports its names too, as antt's own scope checker does: they are declared, and
    /// rejected whole.
    /// reported rejected with `err`, under its first name, or under no name if `declared` is empty
    /// rests on (one that stands has no admitted row at its declaring name's place; a report lists a
    /// right to unfold, whose name can write the item's sections, from the item's own module, of the fewest names, of the fewest characters, the first in order.
    /// says so. One that nests too deep for the stack that is left is refused in the same way.
    /// scope: no alias, no `use` line and no child of the importing module bears on which module it means. A first segment that names no library which the importer's own may
    /// Sees to it that `asked`, the list of what was asked of other modules' tables on the filled module's behalf, holds each look by which
    /// sees): sorted by spelling and
    /// segment like any other here. The longest beginning that is a module is the module, as for a written path of its `form`.
    /// session and lends it with each group instead: [`refused`].)
    /// set says of the spelling counts as looked at, unless the set has syntax ([`crate::scope::Asked::named`]).
    /// Sets the records of the module in hand aside, and takes up those of `next`.
    /// Settles how names that pass levels or terms are written ([`crate::print::Applied`]): by the stated lines, by the lines that give terms, by lines of the print's own where that is wanted and
    /// since what it builds is checked like written text: [`Finished::plugins`] lists them.)
    /// So a front end can find a name missing though [`Submitted::refused`] is `None`: of a group
    /// So do those that `reads` lead to, the leaves that are stated for the module's terms; each of these is read once, and brings nothing
    /// so: whoever reads the print back hears of it anyway, and to leave it out would have the groups that cite it refused in their turn.
    /// so; if no group follows, at the print's end. Nothing else in antt has them: no verdict, report, cache key or cached file. A check, which prints nothing, drops them.
    /// something that it names, or that calls a tactic, is read under one `let instance` for each of these; any other is built as if the list were empty, and so is a bare name (prints there write the instances that they can name). A leaf of `uses` brings no candidate:
    /// source or, where [`CheckOptions::cache`] holds them, from their checked artifacts, as
    /// spelling that the term's text uses for it. What antt says of the term uses these names
    /// Submit one finished group. `names` is the table its names and spans point into: one table,
    /// submitted here or imported (in module `M` such an `S` owns the names `M.S.…`, so there is no module
    /// submitted, by [`crate::incr::GroupRecord::name`]; records that antt itself wrote count too.
    /// Submitting a group with a table other than the one its names were made in does not compile:
    /// table says counts as looked at ([`crate::scope::Asked::hands_over`]).
    /// table. antt's own scope checker reads them, as the header of a text that has nothing else: so the rules, the words, the rows
    /// Tactics of the prelude that are not open in the term, by their names. The term can still write `Prim.search`, or be lent the name by a leaf of `uses`. A name that the prelude
    /// Tactics of the prelude that the term may not call, by their names: not open in it, and refused by whatever path, leaf or lent name it reaches them. It goes by names: what
    /// Take what a submitted group declared into the module's table: every minted name but
    /// text `names` is over, so that what prints a file's report prints this one. (`stopped` is set
    /// that [`super::print_modules`] has filled does.
    /// that `submit` refuses or rejects whole: a record's fields, the names that are
    /// that an earlier group wrote in the way of a later group's ([`crate::print::Printing::again`]). The last walk is the print.
    /// that cannot stand in operator form, `use` lines are chosen for them, with every name of the module's own known
    /// that declares a name which the module has already, by a `use` line of it or by a child that is given for it ([`Entry::bring`]).
    /// that does it.
    /// that give one spelling are refused, as two of `opened` are.
    /// that had no report; what antt's scope checker noted in the terms that it read into the group ([`Entry::term`]), its `where` blocks
    /// that has no fields since it was refused, which the real one skips.) It mints the names
    /// that has no report too (an accepted `open`). Always `false` from [`Entry::submit_refused`], and
    /// that is must hold). `where_fns`: the `where`-functions a mention here may name.
    /// that it has from one, or from a term that antt read for it. So such a module is held to what was asked and to no other row, and its
    /// that module's name
    /// that the real one would, in the real one's order ([`Submitted::minted`]). It keeps
    /// that the table has rows for; or, for a constructor or a field, behind its type. Of several paths the best is taken: by a row that gives the
    /// that, for what antt and a plug-in build in `g` as for what the front end builds there. A term that
    /// The `use` lines that the print of the module in hand is to have beside those that the module states, after a first walk, and how the
    /// The axioms that the entry declares and those that it rests on, in the order of [`super::axioms_rested_on`]. (That function would name all of `report`'s by the first module.)
    /// the axioms that the entry's session accepts; read only of an entry that a host opened
    /// The builder for this module's groups ([`crate::build`]), made with the stack budget the
    /// The built-in and imported modules whose elaboration was taken from the cache directory, dependencies
    /// the built-in prelude failed to elaborate: antt's own fault
    /// the calling thread's
    /// the children that are given for the module ([`crate::session::Modules::children_given`])
    /// the clauses this group stands under that were declared before it (a `where`-function may
    /// the constructors of a sort whose own name is left out. Those are bugs in the front end,
    /// The definition that takes the parameters of `module`, if its `module` line binds terms ([`crate::build::Group::arguments`]).
    /// The entry whose builder made it, if one did.
    /// the entry whose builder made it. `None` for a `mutual` block of no member: no builder made it,
    /// the entry's own axioms, each under the module that declares it
    /// the error that stopped the module, if one did
    /// The export set of the import line that names `module`, or why it has none; `None` if no
    /// the fields, by their names in the record (each a [`Brings::Item`])
    /// the file of the module whose groups are checked
    /// the files of the first kind
    /// the files of the fourth kind of which a global was cited, each with the looks that led to it ([`MayCite::through_modules`])
    /// The files of the modules that `table`'s module's own text imports, if it is a plug-in's module.
    /// the files of the second and the third kind of which a global was cited
    /// the files of the third kind
    /// The files that are of the fourth kind by rows that were all asked for.
    /// the first line that names a module, as it is written or as its export set calls itself
    /// the fixity declared for it in its block, if any: exported with the name
    /// The fixity that a record's body declares for the field of the row `field`.
    /// the group ([`crate::build::Group::hoist`]). The host takes those variables afterward
    /// The group as the elaborator takes it, for reading.
    /// the group in hand is a member of a clause's `where` block
    /// The group itself (a `mutual` block takes its members' apart to hold them).
    /// The groups of `text`, the print of what was kept, that antt's own scope checker reads otherwise than they were built ([`crate::print::Net`]), each with
    /// The groups submitted from here on are `module`'s.
    /// the groups submitted from here on begin with its name.
    /// The groups that were submitted, kept to be printed when the module has been filled ([`crate::print`]). `None` in every check: only
    /// The handles of the tickets that the front end's table has given out, as far as the entry has seen the table: it is lent with each call of
    /// The ids minted for the GENERATED names that the group declares by ([`NameTable::generated`]),
    /// The ids minted for the names the group declares: a rejected group's too (their rows are
    /// The item that brings that, with no place of its own in the host's text.
    /// The item's path, its names in their canonical spellings with dots between them.
    /// the kernel session everything was admitted into. Each item in it has its content hashes
    /// The labels of a record's pattern: as many as its parts, each a written or a given name.
    /// The leading arguments of the row `g`, up to the last implicit one: the binder of each implicit one, `None` for each explicit one. `None` if `g` is no row.
    /// The leaf of these fields, which does not say its form ([`UseLine::of_form`]). A host that makes one by this call, and not by a literal that names every field, is not
    /// The leaf with the library's name in the stead of the mount with which its path begins ([`crate::project::Mount`]). `whole`: [`antt_text::show::Mounts::whole`], or what notes it.
    /// The leaf's whole path, read as a file's path is.
    /// The leaves of `use` trees, read as the leaves of a file's `use` lines are, in order; but a leaf's first name is a library's, and a glob is refused. The
    /// the left side of a case or of a clause, at a place where a constructor's name could stand; a path constructor's dimension has such a place too
    /// the level names of `group` and, of a `mutual` block, of its members (whose own they are:
    /// The level parameters that the term may name, each with its number as [`crate::build::Level::param`] counts. Goals and refusals show a level by the name that the group gives it, so lend that one.
    /// The line of these fields. A host that makes one by this call, and not by a literal that names every field, is not broken when the type gets a field more.
    /// The lines that give terms to a module. Each brings those of `wanted` that pass its terms, under names that are free where it holds; they join `ways` and `taken`.
    /// The lines whose modules have not been opened yet, each with the module's number in the graph. What `lines` has for them is no answer.
    /// The list does not bound what they reach: a later declaration is elaborated against an
    /// The looks by which `file` is of the fourth kind, if it is: the rows that denote modules, from a stated import's table down, and
    /// the module the line that stands for the group then stands in those blocks, and not wherever the group before it left off.
    /// The module to which so many names of the path lead is taken at these levels, as in `use (a.b {ℓ}).{c}`. They are over the level parameters of this module's own line.
    /// the module's name is not one a module may have (why)
    /// the module's print, if the entry was given a printer
    /// the module's report: its declarations by place in the text, as a file's are, and that text
    /// the module's state, with the groups' reports in it
    /// the module's table so far: the names its submitted groups declared, private ones marked `public: false`,
    /// The module's whole name, as the session names the module: over a project it begins with the library's name ([`crate::project::Project::name_of`]). It is data, and meets no
    /// the module's whole table
    /// the module's whole table ([`Entry::exports`]): a private name's row is there too, with `public: false`
    /// The module's whole table so far, as a module below it would see it ([`ModuleExports::outside`] is what any other
    /// the modules begun so far, in order, beginning with the one the entry was opened with
    /// The modules whose [`crate::scope::PARAMETERS`] row is `takes`, each with the path by which a line names it: imports, and those that the imports pass on, the nearest first.
    /// The modules with which the print is read back. (Those that the lines' paths led to have joined the imports: the print's own lines go by those too.)
    /// the name of the module that each file is ([`crate::scope::Scoper::with_homes`]): of every module of the run's graph, opened or not. The built-in
    /// the name out for, else of the plug-in's library that it begins with, else of the library that the session was opened for.
    /// The name table, the builder, the report and the export set stay the entry's one.
    /// The name that a function is declared by: a written or a given one, or one generated to
    /// the name that it gets here, if not the path's last segment
    /// The name tokens a formula binds (`∀ i. φ`).
    /// the names led is not: that serves the warnings of a text's reader, and a filled module has none. The module of a row at which a leaf ends joins the imports ([`Entry::at_rows`]). `Err`: as [`Self::bring`]'s.
    /// The names of the constructors of the data type of the row `sort`.
    /// The names of the leaf's whole path in order, those of the groups around it and then its own: `a`, `b`, `c` for the `c` of `a.b.{c, d}`. Of a glob, what stands before the
    /// The names of the level parameters of the row `g`, in order: those of its `module` line and blocks first; of a constructor, its type's. `None` if `g` is no row. It counts as a look at the row.
    /// the names of the rule sets that the module begun last has declared
    /// The names that its patterns bind, those of its `where` blocks and members too, in the order of their places; equal ones at one place once. The scope in which a term was read ([`Entry::term`]) has decided
    /// the names the submitted group declares, each by the token that declares it: a `mutual`
    /// The next group is `group`. Whether it enters a block again that has been left: by a group before it, or by itself, where it lists the block under other blocks than the
    /// the next group that has one ([`Entry::noted_in`])
    /// The path by which a line of the print names `module`. It goes through a row if it is by such a path alone that a line or a leaf comes to the module.
    /// the plug-in that made what is being looked at, if one did: a fault found there is its own
    /// the plug-ins that came with the resolver ([`crate::plugin`])
    /// The plug-ins that the run's verdicts rest on ([`crate::plugin::Behind`]): each that supplied a
    /// the prelude's and the header's rows let other modules' items be written, and how `lines` do (`texts`); then the header is written, and each part in its
    /// The prelude's export set: each spelling with its id and fixity. It is open in every antt
    /// The print of an entry that [`Entry::prints`].
    /// The print of the module in hand, from what was kept of it while it was filled; `None` if nothing was to be kept. It is written ([`Entry::write_what_was_kept`]) and
    /// the project file names native extensions that cannot be had (why: [`super::natives_of`])
    /// The projection function of `record`'s field `name` (what `R.f` denotes), if it has one.
    /// the record values that are open around the term
    /// The refusal of a group that does, by the first of its names that is a name of the lent table. (It is placed at the start of the text, as for a group of another entry's
    /// The refusal of a group that nests too deep for the stack that is left.
    /// The refusal of a malformed group: what is wrong, whose bug that is, and that it is not the
    /// the reports of the declarations this group added, as `antt check` folds them
    /// the reports of the modules its imports reach, dependencies first
    /// The row of an id, if it is one. What a front end BUILDS may rest on its `name` and its `kind`, which a cached file of the module is
    /// The rows of that spelling in the export set of the import line that names `module`: several when constructors share
    /// the rows that denote modules
    /// the rows that it enters out again. (Beside [`super::read_by_names_alone`]: a refused group is left at its first refusal, since it is listed
    /// the rows that its `use` lines brought, in the order in which a text's table has them
    /// The run's own groups that were installed from a record, wholly or in part, in the order
    /// The same leaf, which says that it brings a module, or an item.
    /// The scope checker's table as a front end reads it: each look leaves a mark, of which the module's cached file holds a read.
    /// The scope checker's table of globals as it stands (for antt's own scope checker, which
    /// the scope checker's table of globals for this module. (A file check keeps its table in the
    /// the session's term arena could not be reserved: the environment's refusal
    /// the stack budget the module's groups are checked under
    /// the start).
    /// the state the module's groups are admitted into
    /// The stated imports whose modules are opened when the plug-in asks for them, as written: each module's number in the graph, and its name.
    /// The syntax that the leaves bring, as the lexer takes it.
    /// the syntax that the module exports, if it is one that a plug-in fills ([`fill`]): a leaf given
    /// The table of a text that was shut.
    /// the tables of the imports that are stated for the module, in the order in which they are stated
    /// The tables that have a row for a global of one of `files`. None of `files` may be of the first kind: a table's own file is not looked for.
    /// the term if this is no range of the text; what is refused of a field that has a place of its
    /// The term is read under `instances` whatever it is: for a `⦃x⦄` in the type of a record's field, which no name shows.
    /// The term may not write it (what the host binds around the term stays in reach of tactics, blanks and look-ups): a use is refused as [`crate::matter::scope::Unbound::RefusedByTheHost`], with this number (in a probe, under its hole). So is what begins with a refused path, unless a longer path is lent.
    /// the term variables that the host binds around the term, outermost first, each under the
    /// The term's name tokens are added to `names`. antt's parser and scope checker probe the stack
    /// The trees are compared, by a loop (`scope/nested.rs`), and not whose they are.
    /// the value: a definition of the session. (A written `open` also takes a module's parameter,
    /// The whole name of the module to which `path` leads, from an import on and through rows.
    /// the wrapper lists only the enclosing modules')
    /// their names, `hlevel` by fields, cycles in indices, and recursion but on a field of the constructor that is matched first. No text says this, so a print reads back with them, and notes that.
    /// themselves, and a text nested too deep for the stack is an `Err`. The builder's bounds hold beside
    /// then id, constructors that share a spelling as separate entries; of one spelling, what its `use` lines brought stands after
    /// then read by antt's own scope checker ([`Entry::read_otherwise`]). For a group that is read as something other than it was built a line stands
    /// those of `helpers` in whose own groups the check stands
    /// those of `members` that declare the fields of a record
    /// those of them that are no module and have no child, if the module is printed: a text's `mod` line for one is refused, so the print has none
    /// those of them that declare `where`-functions, in order
    /// those that a later group has left
    /// those that the last group stands in which this check let by, outermost first
    /// Three rules that antt's scope checker holds a text to: no two level parameters share a name; a fixity is given once, for a name that the group declares or opens; a block's header
    /// to [`Entry::open`] names `module`. Nothing counts as looked at: no table is handed out.
    /// too: a module that is not there, a name that its module lacks, something private. It brings nothing into any scope. (What two leaves do to one another is seen only where a term
    /// turn. With it: what was caught on the way.
    /// type, then its constructors; a record, then its fields), a `mutual` block's member by
    /// unadmitted, so that a later group that mentions one is told it depends on an unadmitted
    /// unadmitted. So a name declared twice stands twice.
    /// Under `allow_holes`, once the session has a hole: if antt cannot work out what a declaration
    /// under the header that the module states. If that leaves items of other modules with no name but their whole ones, or operators
    /// usable names are entered unadmitted, it is reported rejected, and [`Submitted::refused`]
    /// user's mistake. `at` must be a place of the text (`Checks::bad` moves one that is not to
    /// Variables that the host hands to the plug-ins that build the term's uses of syntax, each under a key of the host's own choosing
    /// was caught, the list says that the reading stopped, and no verdict moves.
    /// ways the one with the fewest looks. Of those, one that ends in an item's row comes first; then the order of the stated imports and
    /// What [`Entry::next_module`] and [`Entry::open`] hold a module's name to, against what the session
    /// What [`Entry::submit`] says of it if a builder of another entry than `entry` made it.
    /// What [`fill`] does with a built module's header, for a test that drives a text's declarations through an entry: the `use` lines
    /// What a reader takes for a lent name and `listed` does not have, behind the names of `known`, behind each name of a declaration, or refused behind nothing: a print writes a field that is so spelled `(x).f`.
    /// what has been asked of the imports' tables, by the front end and by the scope checks of the terms that antt read for it
    /// What is left is the spelling of a row of that module's table; it may go on through rows, `Sub.x`, and end in a
    /// what it declares, as in a text's table ([`crate::scope::Scoper::exports`]). (Sorted afresh at each call.)
    /// What may fill an omitted `⦃x⦄` in the term, beside the instances in the module's scope: each a lent thing with its projections. A set of instances is refused here: a line of the module brings it. A term that leaves out a `⦃x⦄` of
    /// What of `group` is the text's mistake and not its maker's, if anything. A level parameter named
    /// what tells it from every other entry: its builders, and what they make, hold shares
    /// what the header of a module that a plug-in fills has made names of the module ([`Entry::bring`])
    /// What the import line that names `module` loaded. Nothing is written down.
    /// What the KERNEL holds for each of `reports`, which [`Entry::submit`] handed back: its item's name
    /// What the print asks about the row `g` ([`crate::print::Row`]).
    /// what the record declares under this name: a path of one name, and any other is refused
    /// What the session is to tell with `group`, as a file's scope checker would ([`crate::scope::Admit::patterns_read`]): what waits from groups
    /// what was asked of other modules' tables on the way ([`crate::scope::Asked::taken`])
    /// What was kept of the module in hand, written. `how`: each group's way, under the line that its refusal asks for; what a line at the end is to say of the text as a
    /// what was noted in a module block's telescope and has been told, with the first group under the block that had a report
    /// what was noted in the terms of groups that were submitted and have no report, as an `open` that is right has none: told with
    /// What was recorded so far in an entry that [`Entry::records`].
    /// when antt was called, a misuse that is made while a plug-in builds a use of its syntax, a `TooDeep`
    /// where a refusal of it is reported
    /// where the host's text says so, or what stands for that: a refusal is reported there, or at
    /// where the name behind `as` stands
    /// where the name is written; for a name that stands in no text, its anchor
    /// where the name stands, if the host's text writes it: what is refused of it is reported there, and
    /// where the rename stands, if the host's text writes it
    /// where the term ends ([`crate::plugin::body_end`]).
    /// Whether [`MayCite::write_down`] could go by a table that is still shut: some citation was let through by no row that was asked for.
    /// Whether `term` is to be read under the `let instance`s of [`GuestScope::instances`]. `Err`: it is, and cannot be.
    /// Whether a global that `file` declares may be cited. `file_of`: the file that declares a global.
    /// Whether it brings a module or an item. `None`: the host does not say, and the leaf brings a child of that name, or else whatever the table has under it: a module, an item, or both.
    /// Whether one of `lines` has the form `use (a.b ..)`.
    /// Whether the declaration of the row `g` was admitted: not if it was refused or skipped, in this run or in a lower step of the build. Under
    /// Whether the row `g` is marked `instance`, or is a set of instances. It counts as a look at the row.
    /// Whether the run took nothing on anybody's word: the kernel checked all that it admitted and
    /// Whether the session installed this group from a record, wholly or in part, and did not
    /// Whether the whole name of something that the module can reach begins with `name`.
    /// which [`Submitted::refused`] then says.
    /// which `module _` blocks the groups so far stand in and have left ([`Entry::submit`])
    /// Which modules a table reaches is under the hash of the whole table and under nothing else: so such a table counts whole.
    /// WHICH NAMES, from [`Entry::submit`]. Every name the group declares, but for these, of a group
    /// which the caller made. The name is held to what [`Entry::next_module`] holds one to: it is
    /// which what two runs put into the kernel can be compared item by item. Which binders are
    /// whole entry. What it makes is for this entry alone: no other takes it. Every call makes a new
    /// whole; and the spellings that are struck ([`crate::print::Printing::strikes`]). What was kept is walked
    /// whose library has a module `M.S` or one under it.)
    /// why an imported module's record pack could not be put in the cache directory, if one could
    /// Why the import line that names `module` has no export set, as data: [`Entry::import`] has its words. `None` if the line has a set or is still shut, and if no line given
    /// Why the item of the row `row` may not be cited, if it may not. `declared_private`: the mark in the elaborator's row.
    /// With [`crate::ast::Passes::same`] it is `use (a.b ..).{c}`: this module takes the parameters of `a.b`, has no line of its own, declares nothing, and names no level parameter on its other lines.
    /// With `a`, the path is `T.names` for each `T` that means `a`, so a binder that hides `T` hides it too. Where `a` is a type with a member of that name it is refused. Where `a` is
    /// with a term of the module's own text may bring it in, with what the module exports so far
    /// With a variable of the table that comes with the term it does:
    /// With nothing `behind`, the path may be one name. That ranks as one of [`GuestScope::globals`]; a pattern binds it, but a case that writes it is refused if it hides a constructor or a `pattern abbrev`.
    /// With that table it does:
    /// with what the scope checker of its `use` lines was told ([`Entry::bring`]), and with every module that the entry has at hand counted as fetched for
    /// within a table in the order of the spellings.
    /// without `« »`; `_` is not listed
    /// would have declared are entered unadmitted and exported, so that later groups and importers
    /// }));
    /// }));
    > {
    accepted: super::AcceptedAxioms,
    Admit, GlobalEntry, GlobalKind, GlobalTable, ModuleExports, ScopeError, Scoped, Toks,
    admit.binds(crate::elab::Binds {
    admit.blocks_bind(around.map(|(t, _)| tk.text(*t).to_string()).collect());
    admit.brought(&told.names, &told.qualifiers, &told.covered);
    admit.brought_as_path.extend(kept.1);
    admit.covered = kept.0;
    admit.decls.push(d.settled());
    admit.group_is_built = true;
    admit.header_brings(told.says.clone());
    admit.led_into(
    admit.names_pass(told.passes.clone(), told.unlisted.clone());
    admit.operators(&[], &told.operators);
    admit.patterns_brought(told.patterns.clone());
    admit.qualifiers_begin_with(&told.heads);
    admit.rebinds(rebound);
    admit.table.declarations_come_first();
    admit.table.home.ways = std::mem::take(&mut admit.table.home.ways).and(renamed);
    admit.table.home.ways = std::mem::take(&mut admit.table.home.ways).but_no_own_item_by(taken);
    admit.unscoped(tk, table, file, first, declared, err)
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    admit: Elaborating,
    admit: Elaborating,
    Antt,
    around
    asked: crate::scope::Asked,
    ast: &crate::ast::Ast,
    at_rows: usize,
    available: &Arc<crate::scope::LoadedModules>,
    begun: Vec<String>,
    begun_from: Vec<u32>,
    behind: Option<Lent<'t>>,
    binders: &[(crate::token::TokIx, bool)],
    blocks: &mut crate::hash::TextSet<String>,
    blocks: BlocksSoFar,
    builders: std::cell::Cell<u32>,
    built_in_from_cache: Vec<String>,
    Builtins, CheckOptions, DeclReport, DepGraph, Elaborated, Elaborating, EntryTables,
    by: std::cell::RefCell<Option<std::sync::Arc<crate::ast::ByPlugin>>>,
    by_line: Vec<(bool, bool)>,
    cache_unwritten: Option<String>,
    checked: Result<Fine, ScopeError>,
    checks.group(group, &[])?;
    children: Vec<Unmarked<'static>>,
    clippy::too_many_arguments,
    Con,
    crate::names::branded(|brand| {
    d.errors = vec![err.clone().into()];
    declared: &[Declared<'_>],
    Def,
    elaborate_graph, prelude_over,
    entry: Option<Identity>,
    err: &ScopeError,
    err: ScopeError,
    exports: Vec<crate::scope::Import>,
    Field,
    fields: Vec<crate::token::TokIx>,
    fields: Vec<String>,
    files: &mut crate::hash::Set<crate::scope::FileId>,
    fn acyclic(&self, ast: &crate::ast::Ast) -> Result<(), ScopeError> {
    fn all_behind(
    fn arena(
    fn around(
    fn around_for_the_print(&self) -> Option<Around> {
    fn as_a_text_would_have_it(&self, g: &Scoped) -> Result<(), ScopeError> {
    fn at_hand_for_the_print(&self, kept: &crate::print::Kept) -> crate::scope::LoadedModules {
    fn bad(&self, at: Span, what: impl std::fmt::Display) -> ScopeError {
    fn begin(&mut self, module: &str) {
    fn behind(
    fn binders(&self, bs: &[crate::ast::Binder]) -> Result<(), ScopeError> {
    fn bring(
    fn by_names(
    fn change_packs(&mut self, next: Option<&str>) {
    fn clash(&self, tk: Toks<'_>, group: &Scoped) -> Option<ScopeError> {
    fn cof(&self, c: &crate::ast::Cof) -> Result<(), ScopeError> {
    fn constructors(&self, cs: &[crate::ast::GlobalId], at: Span) -> Result<(), ScopeError> {
    fn constructors_of(table: &GlobalTable, sort: crate::ast::GlobalId) -> Vec<String> {
    fn declaring(&self, t: crate::token::TokIx) -> Result<(), ScopeError> {
    fn deref(&self) -> &Self::Target {
    fn dim(&self, r: crate::ast::Dim) -> Result<(), ScopeError> {
    fn entered_again_by(&mut self, group: &Scoped) -> bool {
    fn eq(&self, other: &Built<'t>) -> bool {
    fn export(
    fn faces(&self, fs: &[crate::ast::Face]) -> Result<(), ScopeError> {
    fn fixity_for_the_print(
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from_iter<I: IntoIterator<Item = (ImportLine, crate::scope::Loaded)>>(lines: I) -> Self {
    fn global(&self, g: crate::ast::GlobalId) -> Option<&GlobalEntry> {
    fn global(&self, g: crate::ast::GlobalId) -> Option<&GlobalEntry> {
    fn global(&self, g: crate::ast::GlobalId) -> Option<&GlobalEntry>;
    fn global(&self, g: crate::ast::GlobalId, at: Span) -> Result<&GlobalEntry, ScopeError> {
    fn group(&self, g: &Scoped, outer_where: &[crate::token::TokIx]) -> Result<(), ScopeError> {
    fn head(
    fn heads_a_whole_name(&self, name: &str) -> bool {
    fn hears_of_tickets(&mut self, tk: Toks<'_>) {
    fn in_the_scope<R>(
    fn is_a_row(&self, line: crate::ast::GlobalId) -> bool {
    fn label(&self, t: crate::token::TokIx, role: &str) -> Result<(), ScopeError> {
    fn labeled<P>(&self, labels: &[crate::token::TokIx], parts: &[P]) -> Result<(), ScopeError> {
    fn led_to(
    fn lent_paths(&self) -> Vec<Path<'t>> {
    fn lets_through(
    fn level(&self, l: &crate::ast::Level, nlevels: usize, at: Span) -> Result<(), ScopeError> {
    fn levels(group: &Scoped, out: &mut Vec<crate::token::TokIx>) {
    fn levels_of_the_line(&self) -> u32 {
    fn line_naming(&self, module: &str) -> Option<&crate::scope::Loaded> {
    fn lines_of_the_prints_own(
    fn lines_that_give_terms(
    fn looks(&self) -> crate::scope::Looks<'_> {
    fn malformed(self, at: Span, what: impl std::fmt::Display) -> ScopeError {
    fn may_begin(&self, module: &str) -> Result<(), String> {
    fn member(&self, t: crate::token::TokIx, at: Span) -> Result<(), ScopeError> {
    fn mention(&self, x: crate::ast::BinderId, at: Span) -> Result<(), ScopeError> {
    fn module_at(&self, path: &str) -> Option<&str> {
    fn modules_that_take(
    fn new(
    fn not_asked_for(
    fn noted_in(
    fn of_another(&self, entry: &Identity) -> Option<ScopeError> {
    fn pat_head(&self, h: &crate::ast::PatHead, at: Span) -> Result<(), ScopeError> {
    fn path_for_a_line(&self, module: &str, uses: &[UseLine]) -> String {
    fn pats(&self, ps: &[crate::ast::ArgPat]) -> Result<(), ScopeError> {
    fn print(
    fn print_leaves_out(
    fn print_what_was_kept(&mut self) -> Option<crate::print::Printed> {
    fn printing(
    fn push(&mut self, (line, found): (ImportLine, crate::scope::Loaded)) {
    fn reached_by(table: &ModuleExports) -> impl Iterator<Item = crate::scope::FileId> {
    fn read_and_put_back(
    fn read_in_the_scope<R>(
    fn read_otherwise(
    fn refusal(tk: Toks<'_>, declared: &[Row]) -> ScopeError {
    fn refused_under(
    fn refused_whole(&mut self, bug: ScopeError) -> Submitted<'t> {
    fn refuses(
    fn root(&self, r: crate::ast::TmRef, ast: &crate::ast::Ast) -> Result<(), ScopeError> {
    fn roots<'r>(
    fn row_for_the_print(
    fn rows<'t>(
    fn settle_what_names_pass(&self, kept: &mut crate::print::Kept) {
    fn showing(
    fn span(&self, at: Span) -> Result<(), ScopeError> {
    fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
    fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
    fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t>;
    fn submit_refused(
    fn submit_refused(
    fn submit_refused(
    fn submit_refused_group(
    fn submit_refused_group(
    fn submit_refused_group(
    fn take_in(&mut self, table: Arc<ModuleExports>) {
    fn taken_behind(
    fn the_stated_leaves_are_read(
    fn through_modules(
    fn tok(&self, t: crate::token::TokIx) -> Result<(), ScopeError> {
    fn too_deep(&self, span: Span) -> ScopeError {
    fn tubes(&self, ts: &[crate::ast::Tube]) -> Result<(), ScopeError> {
    fn tuple_pats(&self, ps: &[crate::ast::TuplePat]) -> Result<(), ScopeError> {
    fn walk_for_the_print(
    fn wants_all(&self, globals: crate::scope::Looks<'_>, asked: &crate::scope::Asked) -> bool {
    fn wants_its_instances(
    fn write_down(self, globals: crate::scope::Looks<'_>, asked: &crate::scope::Asked) {
    fn write_what_was_kept(
    fn written_behind(
    for (at, (line, found)) in lines.into_iter().enumerate() {
    for (tok, g) in minted {
    for row in rows {
    FrontEnd,
    g.ast.replace(
    Glob,
    Global(crate::ast::GlobalId),
    group: &Scoped,
    group: &Scoped,
    group: &Scoped,
    group: &Scoped,
    group: &Scoped,
    group: Scoped,
    handles: Vec<crate::span::Handle>,
    has_all: bool,
    header: Brought,
    header: ForTheHeader,
    held_upto: Option<(usize, usize)>,
    helpers.sort_unstable();
    helpers: &'a [crate::token::TokIx],
    here: String,
    homes: Arc<crate::hash::Map<crate::scope::FileId, String>>,
    Hypothesis,
    identity: Identity,
    if !admit.cx().faulted(super::FaultAt::SpoiledGroup, first) {
    if dropped > 0 {
    if first.is_none() {
    if let (
    if let crate::scope::ScopedKind::Open { names, .. } = &group.kind {
    if let Ok((binders, _)) = &checked {
    if let Some(both) = own.iter().find(|it| helpers.binary_search(it).is_ok()) {
    if let Some(header) = header {
    if let Some(left) = admit.table.home.ways.less_these(taken) {
    if let Some(twice) = helpers.windows(2).find(|w| w[0] == w[1]) {
    if moved {
    if with_sort > 0 {
    impl<'t> RecordingSession<'t> {
    impl<'t> Session<'t> for RecordingSession<'t> {
    imported: Vec<ModuleReport>,
    imports: Imports,
    in_a_where_block: std::cell::Cell<bool>,
    in_words: Vec<InWords>,
    inside: std::cell::RefCell<Vec<crate::token::TokIx>>,
    Item {
    Item { rename: Option<Name> },
    Item,
    Lambda,
    leave_out_what_it_takes(admit, tk, group);
    left: crate::hash::Set<crate::scope::ModuleId>,
    let (ahead, stretches) = stated.map_or((&[][..], &[][..]), |s| (&s.ahead, &s.stretches));
    let (declared, _, _) = usable_rows(tk, declared_of(group));
    let (declared, _, _) = usable_rows(tk, declared_of(group));
    let (fault, binders, both_ways, walked) =
    let (lines, mut imports) = (imports, Imports::default());
    let (mut first, mut around, mut todo) = (None, None, vec![group]);
    let (mut helpers, mut todo) = (Vec::new(), vec![group]);
    let (mut out, mut stack, mut kids) = (Vec::new(), vec![root], Vec::new());
    let (mut own, mut with_sort) = (0, 0);
    let (mut todo, mut told) = (vec![group], None::<Arc<crate::scope::Told>>);
    let (mut written, mut generated) = (Vec::new(), Vec::new());
    let (rows, dropped, with_sort) = usable_rows(tk, rows);
    let (stated, uses) = stated.map_or((&[][..], &[][..]), |s| (&s.imports, &s.uses));
    let admitted = checked.map(|(_, walked)| {
    let around = spelled().filter(|(_, of_a_block)| *of_a_block);
    let bound: std::collections::BTreeSet<&str> = spelled().map(|(t, _)| tk.text(*t)).collect();
    let checks = Checks {
    let con = GlobalKind::Con {
    let declared = (&declared[..], group.sealing.marks());
    let declared = (&declared[..], group.sealing.marks());
    let err = check_group(tk, table, group, maker, held_to, stack).err()?;
    let err = if moved {
    let err = match admitted {
    let failed =
    let file = admit.file;
    let first = declared.first().map(|(t, _, _)| *t);
    let first = group.declared_names().first().map(|t| tk.text(*t))?;
    let group = spoiled.as_ref().unwrap_or(group);
    let header = admit.table.header_aside();
    let held_to = (admit.may_cite.as_ref(), rows);
    let hidden = |name: &&str| admit.table.hidden_by_a_variable(name, &opened);
    let imports: Vec<_> = (stated.iter())
    let in_table = |t: &&crate::token::TokIx| {
    let is_shut = |line: &ImportLine| header.shut.get(&line.module);
    let k = (0..g.ast.len() as u32)
    let kept = (
    let members: crate::hash::Set<crate::token::TokIx> = (group.members().into_iter())
    let moved = !tk.is_a_place(err.span);
    let mut admit = admit;
    let mut d = DeclReport::new(
    let mut declared = Vec::new();
    let mut g = group.clone();
    let mut header = None;
    let mut level_names = Vec::new();
    let mut out = Vec::with_capacity(rows.len());
    let mut sort_dropped = false;
    let mut what = Vec::new();
    let n = tk.tokens().end() as usize;
    let name_of =
    let names: Vec<&str> = names.iter().map(Name::canonical).collect();
    let opened = match &group.kind {
    let opened = |word: &str| opened_for(group).any(|it| it == word);
    let own = group.declared_names();
    let reads = stated.map_or(&[][..], |s| &s.reads);
    let rebound = bound.iter().flat_map(hidden).collect();
    let refused = (!what.is_empty()).then(|| {
    let renamed = told.renamed.iter().map(start).collect();
    let rows = Some((admit.privacy.as_ref(), &admit.table));
    let rows: Vec<_> = (declared.iter())
    let spelled = |t: crate::token::TokIx| {
    let spelled = || binders.iter().filter(|(t, _)| spelled(*t));
    let spoiled = spoiled_for_a_test(admit, tk, group);
    let stack = admit.globals.limits().stack;
    let start = |(text, declared): &(String, String)| antt_text::show::Start {
    let stated = (text.plugin.as_ref()).and_then(|s| s.built.as_ref());
    let taken = (declared.iter().map(|name| tk.text(*name))).chain(opened_for(group));
    let taken = told.taken.iter().map(|name| name.as_str().into()).collect();
    let told = told?;
    let usable =
    Let,
    levels(group, &mut level_names);
    levels_of_another: Option<u32>,
    lines: Vec<(ImportLine, crate::scope::Loaded)>,
    Local(crate::build::Var<'t>),
    maker: Maker,
    maker: Maker,
    maker: Maker,
    match &group.kind {
    match fault {
    match table.block_path() {
    Match,
    may_cite: Option<&'a MayCite>,
    means: Lent<'t>,
    members: &'a crate::hash::Set<crate::token::TokIx>,
    minted: Vec<(crate::token::TokIx, crate::ast::GlobalId)>,
    Module { rename: Option<Name> },
    Module,
    module: String,
    ModuleOrigin, ModuleReport, Prelude, PreludeError, Resolve, SessionRefused, TestFault,
    modules: Vec<crate::scope::ModuleRow>,
    Name(String),
    named_with_no_line: Vec<super::prelude::NativeModuleEntry>,
    names.join(".")
    names: &NameTable<'_, 't>,
    names: String,
    names: Vec<crate::scope::Import>,
    namespaces: crate::hash::TextSet<String>,
    naming: crate::hash::TextMap<String, usize>,
    nodes: Option<std::sync::Arc<crate::elab::around::Nodes>>,
    noted: Vec<crate::scope::PatternRead>,
    open: Vec<crate::scope::ModuleId>,
    opened_for_nothing: Vec<ModuleReport>,
    opens: Vec<(crate::ast::GlobalId, crate::ast::GlobalId)>,
    Option<ScopeError>,
    out
    own: crate::scope::FileId,
    own_axioms: Vec<super::ListedAxiom>,
    own_syntax: Vec<String>,
    plugins: crate::plugin::Plugins,
    plugins: crate::plugin::Plugins,
    Prelude(ElabError),
    prim_exports: &Arc<ModuleExports>,
    prim_exports: Arc<ModuleExports>,
    printer: bool,
    printing: Option<crate::print::Kept>,
    Project(String),
    pub admit: Elaborating,
    pub applied: Option<(usize, crate::ast::Passes)>,
    pub applied: Option<(usize, crate::ast::Passes)>,
    pub asked: std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub at: Span,
    pub behind: Option<Lent<'t>>,
    pub brings: GuestBrings,
    pub brought: Brings,
    pub by: BoundBy,
    pub bytes: Result<Vec<u8>, String>,
    pub cache_unwritten: Option<String>,
    pub dropped: usize,
    pub earlier: &'a [&'a [u8]],
    pub exports: ModuleExports,
    pub exports: ModuleExports,
    pub fields: Vec<Name>,
    pub fields_opened: Option<crate::scope::FieldsOpened>,
    pub fixity: Option<crate::ast::Fixity>,
    pub fn all_caught(&self) -> Vec<(&str, &crate::report::Caught)> {
    pub fn axioms(&self) -> Vec<super::ListedAxiom> {
    pub fn axioms_rested_on(&self) -> Vec<super::RestedOn> {
    pub fn builder(&self) -> crate::build::Builder<'t> {
    pub fn comment(&mut self, words: &str) -> Result<(), crate::plugin::Refusal> {
    pub fn derives_nothing(mut self) -> Built<'t> {
    pub fn elaboration_from_cache(&self) -> Vec<&str> {
    pub fn elaboration_from_cache(&self) -> Vec<&str> {
    pub fn exports(&self) -> ModuleExports {
    pub fn field(&self, record: crate::ast::GlobalId, name: &Name) -> Option<crate::ast::GlobalId> {
    pub fn finish(mut self, names: &NameTable<'_, 't>) -> Finished {
    pub fn global(&self, g: crate::ast::GlobalId) -> Option<&GlobalEntry> {
    pub fn implicit_arguments(&self, g: crate::ast::GlobalId) -> Option<&[Option<ImplicitBinder>]> {
    pub fn import(&self, module: &str) -> Option<&Result<Arc<ModuleExports>, String>> {
    pub fn imports(&self) -> &[(ImportLine, Result<Arc<ModuleExports>, String>)] {
    pub fn is_admitted(&self, g: crate::ast::GlobalId) -> bool {
    pub fn is_an_instance(&self, g: crate::ast::GlobalId) -> bool {
    pub fn is_clean(&self) -> bool {
    pub fn is_clean(&self) -> bool {
    pub fn item(name: Name) -> Brings {
    pub fn kernel(&self) -> crate::items::KernelItems<'_> {
    pub fn kernel(&self) -> crate::items::KernelItems<'_> {
    pub fn kernel_views(&self, reports: &[DeclReport]) -> Vec<Option<crate::report::KernelView>> {
    pub fn level_names(&self, g: crate::ast::GlobalId) -> Option<&[String]> {
    pub fn levels_taken(&self, g: crate::ast::GlobalId) -> u32 {
    pub fn mean_nothing(
    pub fn named(&self, module: &str, spelling: &Name) -> Vec<&crate::scope::Import> {
    pub fn new(
    pub fn new(brought: Brings) -> GuestItem {
    pub fn new(module: impl Into<String>, at: Span) -> ImportLine {
    pub fn new(path: Vec<Name>, rooted: bool, brings: GuestBrings) -> GuestUse {
    pub fn next_module(&mut self, module: &str) -> Result<(), String> {
    pub fn of_form(self, form: LeafForm) -> UseLine {
    pub fn open(
    pub fn parameters_of(&self, module: &str) -> Option<crate::ast::GlobalId> {
    pub fn pattern_variables(&self, names: &NameTable<'_, 't>) -> Vec<PatternVariable> {
    pub fn plugins(&self) -> Vec<crate::plugin::Behind> {
    pub fn plugins(&self) -> Vec<crate::plugin::Behind> {
    pub fn prelude(&self) -> &ModuleExports {
    pub fn refused(&self, module: &str) -> Option<&WhyNot> {
    pub fn scoped(&self) -> &Scoped {
    pub fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
    pub fn submit_refused(
    pub fn submit_refused_group(
    pub fn syntax(&self) -> Vec<crate::token::SyntaxImport> {
    pub fn takes(&self, module: &str) -> Option<u32> {
    pub fn term(
    pub form: Option<LeafForm>,
    pub generated: Vec<(crate::names::GeneratedRef<'t>, crate::ast::GlobalId)>,
    pub generated: Vec<(crate::names::GeneratedRef<'t>, crate::ast::GlobalId)>,
    pub given_children: Vec<super::Child>,
    pub globals: Globals,
    pub globals: Vec<crate::scope::Import>,
    pub handed: Vec<(String, crate::build::Var<'t>)>,
    pub handles: Vec<crate::span::Handle>,
    pub homes: Arc<crate::hash::Map<crate::scope::FileId, String>>,
    pub imported: Vec<ModuleReport>,
    pub installed: bool,
    pub installed: usize,
    pub instances: Vec<(Lent<'t>, Vec<Name>)>,
    pub kind: DeclaredKind,
    pub leading_nowhere: Vec<String>,
    pub levels: Vec<(Name, u32)>,
    pub locals: Vec<(Name, crate::build::Var<'t>)>,
    pub made: usize,
    pub means: Lent<'t>,
    pub minted: Vec<(NameRef<'t>, crate::ast::GlobalId)>,
    pub minted: Vec<(NameRef<'t>, crate::ast::GlobalId)>,
    pub mod_lines: Option<Arc<super::tree::ModLines>>,
    pub module: String,
    pub module: String,
    pub name: NameRef<'t>,
    pub name: String,
    pub name_at: Option<Span>,
    pub names: Vec<Name>,
    pub opened: Vec<GuestOpen>,
    pub opened_for_nothing: Vec<ModuleReport>,
    pub opened_outermost: Vec<GuestOpen>,
    pub path: String,
    pub path: Vec<Name>,
    pub paths: Vec<LentPath<'t>>,
    pub places: Vec<Span>,
    pub printed: Option<crate::print::Printed>,
    pub private: bool,
    pub private_links: Vec<String>,
    pub public: bool,
    pub record: crate::ast::GlobalId,
    pub refused: Option<ScopeError>,
    pub refused: Option<ScopeError>,
    pub rename: Option<Name>,
    pub rename_at: Option<Span>,
    pub rename_at: Option<Span>,
    pub report: ModuleReport,
    pub reports: Vec<DeclReport>,
    pub rooted: bool,
    pub shut: crate::hash::TextMap<String, (usize, String)>,
    pub stopped: Option<ElabError>,
    pub struct RecordingSession<'t> {
    pub tactics_not_lent: Vec<Name>,
    pub tactics_refused: Vec<Name>,
    pub under_instances_always: bool,
    pub unfoldable: bool,
    pub uses: Vec<GuestUse>,
    pub using: Vec<GuestItem>,
    pub value: crate::ast::GlobalId,
    pub waits_on: Option<String>,
    pub(crate) fn elaboration_from_records(&self) -> Vec<&str> {
    pub(crate) fn elaboration_from_records(&self) -> Vec<&str> {
    pub(crate) fn entry(&self) -> Option<&Identity> {
    pub(crate) fn exports_handed_over(&self) -> ModuleExports {
    pub(crate) fn fields_ahead(
    pub(crate) fn from_builder(group: Scoped, entry: Option<Identity>) -> Built<'t> {
    pub(crate) fn from_scoper(group: Scoped, entry: &Identity) -> Built<'t> {
    pub(crate) fn headed(
    pub(crate) fn held_so_far(&self) -> Vec<(String, Option<crate::report::KernelView>)> {
    pub(crate) fn identity(&self) -> &Identity {
    pub(crate) fn into_scoped(self) -> Scoped {
    pub(crate) fn key_prefix(&self) -> &[u8] {
    pub(crate) fn name(&self) -> String {
    pub(crate) fn of_any_table<'u>(self) -> Built<'u> {
    pub(crate) fn one_has_two_dots(lines: &[UseLine]) -> bool {
    pub(crate) fn open_recording(
    pub(crate) fn open_what_is_shut(&mut self, module: Option<&str>) {
    pub(crate) fn printed(&mut self) -> crate::print::Printed {
    pub(crate) fn prints(&mut self) {
    pub(crate) fn recorded(&mut self) -> Vec<crate::elab::Info> {
    pub(crate) fn records(&mut self) {
    pub(crate) fn scope_table(&self) -> &GlobalTable {
    pub(crate) fn settle(&mut self, names: &NameTable<'_, 't>) {
    pub(crate) fn stack(&self) -> antt_terms::StackBudget {
    pub(crate) fn submit_so(
    pub(crate) fn whole(&self) -> String {
    pub(crate) records: Vec<ModuleRecords>,
    pub(super) fn new(
    Pun,
    reached: crate::hash::Set<crate::scope::FileId>,
    reason = "what the loop has at hand for a module, each thing once"
    Record,
    recording: Option<(crate::records::Pool, Vec<ModuleRecords>)>,
    Refused(SessionRefused),
    Refused(u64),
    reports_from: Vec<usize>,
    root: crate::ast::TmRef,
    rows: Option<Rows<'a>>,
    scope_globals: &mut GlobalTable,
    scope_globals: GlobalTable,
    sealed: crate::hash::Set<crate::ast::GlobalId>,
    seen: &mut [u32],
    sets: Vec<String>,
    shut: std::collections::BTreeMap<usize, usize>,
    Some(g)
    Some(header)
    Some(refuse(admit, tk, table, declared, &err))
    Sort,
    stack.check_thread();
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stamp: u32,
    stated: crate::hash::Set<crate::scope::FileId>,
    super::bare_names_declared(group, &mut declared);
    Syntax {
    table.mark_ahead(declared, marked);
    table: &'a GlobalTable,
    table: &GlobalTable,
    table: &ModuleExports,
    table: &mut GlobalTable,
    table: &mut GlobalTable,
    table: &mut GlobalTable,
    table: crate::names::Mark<'t>,
    table: crate::names::Mark<'t>,
    tables: Vec<Arc<ModuleExports>>,
    text: &super::ModuleText,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'_>,
    tk: Toks<'a>,
    told_of_telescopes: Vec<crate::scope::PatternRead>,
    type Target = [(ImportLine, crate::scope::Loaded)];
    use crate::ast::{Head, Tm};
    use crate::incr::key::{GroupKey, NoKey};
    use crate::names::NameTable;
    use crate::scope::Admit;
    use crate::scope::ScopedKind;
    use crate::scope::ScopedKind;
    use crate::scope::ScopedKind;
    use crate::scope::{FileId, GlobalKind, GlobalTable, ScopeError, ScopedKind, Site};
    use crate::token::{Rw, TokKind};
    use super::{Built, Declared, GlobalEntry, Identity, Maker, Session, Submitted};
    Vec<(crate::names::GeneratedRef<'t>, crate::ast::GlobalId)>,
    Vec<(crate::token::TokIx, crate::ast::GlobalId)>,
    Vec<(NameRef<'t>, crate::ast::GlobalId)>,
    went_by: std::cell::RefCell<std::collections::BTreeSet<crate::scope::FileId>>,
    went_down: std::cell::RefCell<std::collections::BTreeMap<crate::scope::FileId, Looked>>,
    while let Some(g) = todo.pop() {
    while let Some(g) = todo.pop() {
    while let Some(g) = todo.pop() {
    while let Some(r) = stack.pop() {
    WhyNot::InWords {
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
    } else {
    })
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
#[allow(clippy::type_complexity)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[expect(
#[inline(never)]
#[non_exhaustive]
#[non_exhaustive]
) -> (
) -> (
) -> (Vec<Row>, ScopeError, Option<ScopeError>) {
) -> bool {
) -> Filled {
) -> Option<crate::elab::HeaderAside> {
) -> Option<Vec<(crate::token::TokIx, crate::ast::GlobalId)>> {
) -> Result<Fine, ScopeError> {
) -> Vec<(crate::token::TokIx, crate::ast::GlobalId)> {
) -> Vec<(Span, crate::token::TokIx)> {
) {
) {
) {
);
)]
// ------------------------------------------------------------------ what the session checks
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! ([`Built`]), and gets back the ids minted for the group's declared names, which only then can a
//! [`crate::scope::Admit`], made a public object for a front end that is not antt's parser: the
//! A [`Built`] is made by the surface builder's closers ([`crate::build`]; [`Entry::builder`] gives
//! file check.
//! front end brings its own text and names ([`crate::names::NameTable`]) and a finished group
//! groups are submitted one at a time, and it is finished into the report `antt check` prints.
//! later group mention. Every definition still enters through the kernel's front door, as in a
//! module made this way, and what an entry finishes stays in no session; and antt writes nothing
//! of such a module to its cache directory: no record pack there and no checked-module artifact,
//! One entry can hold several modules, one after another ([`Entry::next_module`]).
//! options, as a file's imports are).
//! so there is none to look for (the modules it imports are loaded and cached under the caller's
//! the module's builder).
//! The session's entry below the parser: a module is opened with its import lines, its declaration
//! This is the conversation antt's own scope checker has with the session through
//! What it does not offer: a submitted group cannot be withdrawn; an antt module cannot import a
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
///     entry.finish(&other);
///     entry.submit(&own, &built);
///     g.clause(Lhs::Alias, body, Vec::new(), at);
///     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
///     let (ty, body) = (g.placeholder(at), g.placeholder(at));
///     let built = g.function(own.name(&x_name, at).unwrap(), ty).unwrap();
///     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
///     let mut g = entry.builder().group(&[], &[]);
///    kind and by this one, and so on down. So after `pub use a.b` in the stated import `M`, what a text writes as `M.b.x` may be cited.
///    what a stated import passes on by `pub use`, through however many modules, may be cited where a text with the same import could name it;
/// #     entry.submit(&own, &built);
/// #     g.clause(Lhs::Alias, body, Vec::new(), at);
/// #     let (mut own, other) = (NameTable::new("x", a), NameTable::new("x", b));
/// #     let (ty, body) = (g.placeholder(at), g.placeholder(at));
/// #     let built = g.function(own.name(&x_name, at).unwrap(), ty).unwrap();
/// #     let mut entry = Entry::open("M", &[], &mut NoModules, CheckOptions::on(antt_terms::StackBudget::UNLIMITED)).unwrap();
/// #     let mut g = entry.builder().group(&[], &[]);
/// # branded(|a| branded(|b| {
/// # let at = Span::new(0, 1);
/// # let at = Span::new(0, 1);
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # let x_name = antt_elab::names::Name::atom("x").unwrap();
/// # use antt_elab::session::{CheckOptions, NoModules, entry::Entry};
/// # use antt_elab::session::{CheckOptions, NoModules, entry::Entry};
/// # use antt_elab::{build::Lhs, names::{NameTable, branded}, span::Span};
/// # use antt_elab::{build::Lhs, names::{NameTable, branded}, span::Span};
/// # }));
/// ([`Built::from_scoper`]). It is for the entry whose builder made it, and no other takes it. Two
/// ([`crate::build::Group::open_record`], the value a bare definition), and the session has found the
/// ([`crate::build`]), and the crate's tests wrap what antt's own scope checker made
/// (`incr/key.rs` `GroupKey::scoping_fault_and_binders`). The checks before them are work lists, except that
/// (measured on one such program when this was written).
/// (tests) One module's records as a run leaves them, with the counts of [`crate::incr::reuse::PackStats`].
/// (tests) What [`Entry::open_recording`] is handed: packs that earlier runs finished with ([`ModuleRecords::bytes`]), of any modules.
/// 1. the module's own, the prelude's, or that of an import that is stated for the module;
/// 2. the file of a global that a row of a stated import's table denotes, in the view that the module has of that table. So
/// 3. that of a module that a stated import's own text imports, where that import is a plug-in's module: uses of its syntax may cite that;
/// 4. the file of a MODULE that a row of a stated import's table denotes, and what that module's table shows in turn by the second
/// [`Checks::group`] recurses once for each `where` block nested in another. The key's walk
/// [`Elaborating::privacy`], and the elaborator's table
/// [`Entry::write_what_was_kept`]'s `how`.
/// [`Privacy`].) A plug-in is trusted.
/// `'t` is its name table's ([`crate::names::Brand`]): every call that takes a table, a group or a name
/// ```
/// ```
/// ```compile_fail,E0521
/// ```no_run
/// `A`, `A.B` and `A.B.C` for `A.B.C`.
/// `checked` what [`check_group`] says of the group. A group that it refuses touches nothing of the session: no kernel task, no record, no
/// `FaultAt::SpoiledGroup` the named group comes back with its first mention of a global moved
/// `name [as rename]`, in the list of a [`GuestOpen`].
/// `open value use {field [as rename], …}`, for a value of `record`: in the term's text each name stands for the field
/// `pub use` passes no private row on. An id that stands in the group's tree, or on its
/// `unfolding` line, has a read of its row, whose hash covers that mark and a field's. A no is a refusal, which no read holds.
/// `where`-function's; every use of a local
/// A [`LentPath`], with its names joined by dots.
/// a constructor belongs to the sort entered just before it in the list (with no sort before it,
/// a declaration refused at the stack budget stops where it stopped before the checks existed
/// A dotted name that means `means` with the projections `fields`, as Agda's `module T = Ord b` makes `T.cmp` mean `b.cmp`. Of several paths that fit, the
/// A finished module.
/// A module opened for submission. See the module's own documentation.
/// A name a group the front end itself rejected would have declared ([`Entry::submit_refused`]).
/// a name could be read with one record's fixity and elaborate to a field of another's.
/// A name that a pattern binds ([`Built::pattern_variables`]).
/// A name to enter unadmitted: its token, its kind, and (unused here) its signature's extent.
/// A text's header leaves out, for the whole file, each way whose first name an `open` line or a declaration anywhere in the file takes. Of a built module that is known
/// A yes of the second, third or fourth kind rests on looks at tables, and no read of the group's holds them. So each is
/// about the lent names that the group's maker cannot be trusted on, whoever made it: the surface
/// against [`testing::RecordingSession`] with no kernel behind it. [`Entry`] is the real one, and so
/// also lets through what no text could name: a public item that no table shows. (A PRIVATE item of another module is refused before this is asked:
/// An entry's import lines, each with what it loaded.
/// An import line with the export set that it loaded, or why it has none, in words: as [`Entry::imports`] lends it.
/// and as the scope checker gives them for a group it refused (`Scoper::group_names`): a data
/// and data declarations and its wrapper holds nothing else; a record has one fixity entry per
/// and reported rejected here ([`refuse`]); these are the ids for the scope checker to declare, and
/// are equal when their trees are, whoever made them.
/// are not part of it: hand them to the lowering as data.
/// asked at all for a person's file.
/// braces, `use a.b.{c, d as e}`: that is `a.b.c`, and `a.b.d` with the rename `e`, each of the form [`LeafForm::Item`].) It is read by the rules for a leaf that is written behind `package.`, and
/// branded(|a| branded(|b| {
/// builder ([`crate::build`]) refuses some misuses as nodes are made, and this is the rest. antt's
/// caller goes on to the next group either way. Returns the ids minted, and the refusal if any.
/// Checked: the spans of nodes, clauses, faces, tubes, patterns and markers, and the name tokens
/// constructor name twice; a derived definition is named of a data type, and for one of its own
/// constructors; what an `open` names as its record type is one, and its list is not empty, names fields of that record, and brings no
/// declaration's sort and constructors; a record, not its fields.
/// declares the global, which is to be one of these:
/// differing arity to the user).
/// elaboration starts, so that no frame of the checks is on the stack when a declaration recurses:
/// Else the first.
/// Enter `declared` unadmitted and report the group rejected with `err`: under its first name, or,
/// entry.finish(&own);
/// every global id, in a term or on an `unfolding` line, is a row, and
/// every member of a constructor's candidate set, in a head, an operator's head or a pattern,
/// every mention of a `where`-function names one of the clause it
/// export sets a front end resolves spellings against ([`Entry::prelude`], [`Entry::imports`])
/// field; an operator's head is not a hole with contents, and no name of an `open` is left
/// file's state directly: `Elaborating::admit` calls this first for each group. `None`: the group
/// For a FILE check (`check_entry_file`), whose groups antt's own scope checker hands to the
/// For a front end's own tests.
/// For the crate's tests of what a FILE check does with a malformed group: under the fault
/// For what a plug-in builds for a use of syntax, the module that exports the syntax counts as a citing module too: the plug-in is handed that
/// Gives the header to put back, or `None` if the group holds no such term.
/// group by group: such a way is none from the line on, or from the declaration.
/// group, and no refusal is held by reads: it is worded anew, or kept under all that its module reaches.
/// Have its plug-in fill the module `text` with groups ([`crate::plugin::Plugin::fill`]): the second way
/// header and its binders, as data. What antt shows of the term's group writes names by it.
/// header, and a second header is another block. So a group that enters a block again, after a group outside it, has no text, and its module no print that reads back.
/// host hands over as data has only the paths that the host lends.
/// How many rows for modules a print goes down for one name: modules that pass one another on at two arguments each double the ways at every step.
/// If antt read terms of `group` for the host, makes their scope the module's header until [`crate::elab::Table::header_back`], since a reader pastes what antt shows into such a term.
/// if it has none, under no name, as a scope error outside any group is reported. `marked`: [`crate::scope::Sealing::marks`].
/// in which [`elaborate_graph`] fills a module, beside reading its text. `admit` is the module's state as
/// index is below the length of that list; every mention of a member of the group not admitted yet
/// is [`check_group`]'s to refuse.)
/// is a constructor's row, and no two of a set are of one data type; a global
/// is by the token that declares it, is not of a record's field, and is of a `where`-function only in that function's own clauses;
/// is what a plug-in fills a module through ([`crate::plugin::Filling`]). The
/// it binds. `binders`: [`check_group`]'s. A generated name and a `_` are no spelling to a reader, and hide nothing.
/// it is entered as a definition). Unlike there, a record's fields cannot be stated and are not entered: whoever
/// It is NOT the whole of what a text is held to. A public item that no table shows this module passes here. [`MayCite`] goes by files, and is not
/// it. [`Entry::term`] refuses a scope that opens anything else. Otherwise
/// its outcome is kept for the front end to report at its own import line ([`Entry::imports`]).
/// key; its usable names are entered unadmitted and it is reported rejected ([`refuse`]), so the
/// level names as the enclosing modules declare level parameters in all, an `open` and a `ruleset` no more than that, and every level parameter
/// longest is read. A text goes on from it by what is lent behind `means` if there are no fields, and by projections. A constructor so named takes nothing of its blocks.
/// Looks at tables, one after another: each is a table and the spelling of a row of it.
/// makes the row of its module's table that a written leaf makes ([`crate::plugin::BuiltModule::uses`]).
/// many were left out for their own sake and how many with their sort: a sort whose own name is
/// meets. The entry lives for this call, and so does the module's name table, which is made here: the
/// members are functions
/// module's state and the session's table of globals are moved into the entry and out again. `header`: what the loader knows for
/// module's view of what it imports ([`crate::plugin::Scope::exports`]). That passes every private item at or above the exporter.
/// name twice; the group lists at least as many
/// named outright, in a head or an operator's head, is not a constructor's row, nor a tactic's; a call of a tactic names a
/// names one below is told that the record has no such field.
/// No module's table of exports is asked. Whether a text's declaration is private stands in the elaborator's row of each name that it declares, and
/// no product component's) or, if made by `NameTable::generated`, as a function's or a
/// not a name of the table takes its constructors with it (`enter_unscoped` gives a constructor
/// Not checked here: the arity of a clause's patterns (the compiler of matches reports clauses of
/// noted as it is given, and is written down when the module is filled ([`MayCite::write_down`]). A no need not be: it refuses the
/// of binders, fields, patterns, holes, dimensions and declared names, lie in the lent text (a
/// of generated ones ([`Submitted::minted`], [`Submitted::generated`]).
/// of that file may be cited, shown or not. That lets through the constructors, fields and members of a type that is passed on, which have no rows of their own. It
/// Of the names a refused group would declare, those that are names of the lent table, and how
/// Of the plug-ins that made nodes of `group` or of the groups nested in it, the one whose use holds
/// One declaration group ready for the session. Its constructors are private to the crate, so a
/// One group of a front end's into the session. `table` is the [`Entry`]'s table of globals, and
/// One import line of the module being opened: the module's whole name, and where the line stands.
/// One leaf of a `use` line, as data: what a text writes `[unfoldable] [pub] use path [as rename]`. (A text can gather leaves in
/// One leaf of a `use` tree that a HOST's own text holds, as data: what [`crate::plugin::use_tree_at`] reads. Nothing has been looked up for it.
/// or the citing module is the item's own or stands below it. (A function that a `where` block binds has no row, and so no id.)
/// own scope checker's groups pass through it too, so a failure there is a bug in antt and says
/// passed [`check_group`] and is admitted as ever. `Some`: it failed, and was entered unadmitted
/// past the session's rows, as a bug in the scope checker might leave it.
/// projected from the value, with the fixity that the record declares for the field.
/// range on character boundaries; a token the table has); every reference to another node, inside
/// recurses as deep as the group nests. Both check `stack`; a group too deep for either is refused.
/// Report a group rejected with `err` under no name.
/// scope; and a name that binds an instance does so wherever it binds in the group.
/// sign of level expressions. (antt's own scope checker refuses the same; a token outside the table
/// so.
/// stands in, declared before it, so none stands in the signature, and no token declares two `where`-functions, or one and a member; a `mutual` block's
/// tactic's row, one of its shapes, and as many arguments as the shape takes; a data type declares no
/// takes that table's. So a second table does not compile in a later call either:
/// Tells the session of a group that a host built what a text's scope checker tells it of a group ([`crate::scope::Admit::blocks_bind`], `binds`, `rebinds`): the spellings that
/// that is not a name of the lent table left out), the error with a place outside the text moved
/// The `module _` blocks of the groups that a session has been handed so far. A block is filled once: in a text the groups of a block stand together under its
/// the arena or held outside it, is a node of the group's arena, and no term is part of itself;
/// The fields of these names in [`Submitted`].
/// the file's check goes on to its next group. It is a call that has returned before any
/// The fourth kind is looked for only where the others say no, so a citation that the others let through pays nothing for it.
/// The half of [`Entry::clash`] that is a function of the group alone: a level parameter named like a
/// The host has submitted that `open` to the entry as a group before
/// The ids minted for a group's declared names, those of written and given names apart from those
/// the last sort entered: they would join the sort before it, or become definitions).
/// The last three are asked of the incremental key's walk, which knows which form binds what
/// the loop has set it up, and comes back with the groups' reports in it ([`Filled`]).
/// The mentions of `where`-functions that `root` reaches in `ast`: where, and which.
/// The names a group declares, each with its kind, as [`crate::scope::enter_unscoped`] wants them
/// The names of a module that it does not declare: what a text's header makes.
/// the place `at`, the innermost such use: a plug-in names what it binds at places of its own body.
/// The plug-in is served by an [`Entry`], so that it meets what a front end with a module of its own
/// the reading of the module's `use` lines. `printer`: the entry prints what is submitted ([`super::print_modules`]).
/// The rig of the tests that hold installed records to a fresh elaboration.
/// THE RULE. Another module's item may be cited only if privacy would let a text name it: its declaration is `pub`, and so is a field;
/// The scope in which [`Entry::term`] reads a term: what antt's own text would have said in its
/// The second and fourth are LOOSER than what a text is held to. Once a row shows one name of a file, or denotes its module, every global
/// The words that the `open` lines in force bring. They come with a group that antt's scope checker made, and are in its key; a `mutual` block's members each carry them. A group that a
/// their ids: the groups that a plug-in fills a module with, and what a plug-in builds for a use of its syntax in a text.
/// to its start, and, if either happened, the refusal that tells the front end of its bug.
/// tree put together by hand cannot be submitted: the surface builder's closers make one
/// unrewritten; a generated name stands only as a binder's (no implicit one's, no record field's,
/// value to be of the record, or has installed the group from a record that an earlier run made of
/// variable is bound by an enclosing binder; no name is made a binder inside its own binder's
/// What [`check_group`] gives of a group that passes: its binders, what it refers to, and its extent ([`crate::incr::key::GroupKey::scoping_fault_and_binders`]).
/// What [`Entry::submit_refused`] makes of what a front end hands it: the rows to enter (a name
/// What [`fill`] gives back.
/// What a [`GuestItem`] brings, and the name that it gets here, if not its own.
/// What a front end's outermost loop needs of the session, so that its lowering can be tested
/// What a leaf of a `use` line brings, which in a text the leaf's form says.
/// What a leaf of a `use` tree brings, which its form says, and the name that it gets here, if not its own.
/// What a name that a host lends means: a declaration of the session, a variable that the host binds around the term, or nothing that the term may use.
/// What binds a [`PatternVariable`].
/// What holds a tree that no scope check of antt's made to PRIVACY ([`Elaborating::privacy`]). Such a tree cites items by
/// what it tells a text's scope checker which bears on `use` lines.
/// What kind of thing a [`Declared`] name is, as for a group antt's own scope checker refused:
/// What one [`Entry::submit`] or [`Entry::submit_refused`] gives back.
/// What the loader tells the scope checker that reads the `use` lines of a module whose lines are data ([`Entry::bring`]): that part of
/// What the session holds a group to before it admits it: the facts about its own tables and
/// Whether a walk over rows comes to `table` for the first time. A named block has the file of the module around it.
/// Which globals the groups of a module that its plug-in fills may cite ([`Elaborating::may_cite`]). The rule goes by the FILE that
/// Who made a group, for the words of a refusal.
/// Why a host's line that names a module `Prim.Native.X` has nothing, where no extension ships such a module.
/// Why a module could not be opened at all. One import that does not resolve is not among these:
/// With the one table it does:
/// }));
const MOST_ROWS: usize = 256;
fn admit_checked(
fn by_origin<'t>(
fn check_group(
fn dotted(names: &[Name]) -> String {
fn dotted_prefixes(module: &str) -> impl Iterator<Item = &str> {
fn installed_groups(groups: &[crate::incr::GroupRecord]) -> Vec<&str> {
fn is_new(
fn leave_out_what_it_takes(admit: &mut Elaborating, tk: Toks<'_>, group: &Scoped) {
fn level_sign(tk: Toks<'_>, group: &Scoped) -> Option<ScopeError> {
fn no_extension_ships_it() -> WhyNot {
fn opened_for(group: &Scoped) -> impl Iterator<Item = &str> {
fn plugin_around(group: &Scoped, at: Span) -> Option<std::sync::Arc<crate::ast::ByPlugin>> {
fn refuse(
fn refused_inputs(
fn reject_under_no_name(admit: &mut Elaborating, err: &ScopeError) {
fn spoiled_for_a_test(admit: &Elaborating, tk: Toks<'_>, group: &Scoped) -> Option<Scoped> {
fn tell_of_its_terms(
fn tell_what_it_binds(
fn where_mentions(
impl BlocksSoFar {
impl Brings {
impl Checks<'_> {
impl Eq for Built<'_> {}
impl Finished {
impl Finished {
impl FromIterator<(ImportLine, crate::scope::Loaded)> for Imports {
impl GuestItem {
impl GuestUse {
impl ImportLine {
impl Imports {
impl Maker {
impl MayCite {
impl Privacy {
impl std::error::Error for OpenError {}
impl std::fmt::Display for OpenError {
impl std::ops::Deref for Imports {
impl UseLine {
impl<'t> Built<'t> {
impl<'t> Entry<'t> {
impl<'t> Entry<'t> {
impl<'t> GuestScope<'t> {
impl<'t> PartialEq for Built<'t> {
impl<'t> Session<'t> for crate::plugin::Filling<'_, 't> {
impl<'t> Session<'t> for Entry<'t> {
pub enum BoundBy {
pub enum Brings {
pub enum DeclaredKind {
pub enum GuestBrings {
pub enum LeafForm {
pub enum Lent<'t> {
pub enum OpenError {
pub mod testing {
pub struct Built<'t> {
pub struct Declared<'t> {
pub struct Entry<'t> {
pub struct Finished {
pub struct GuestItem {
pub struct GuestOpen {
pub struct GuestScope<'t> {
pub struct GuestUse {
pub struct ImportLine {
pub struct LentPath<'t> {
pub struct Minted<'t> {
pub struct PatternVariable {
pub struct Submitted<'t> {
pub struct UseLine {
pub trait Session<'t> {
pub(crate) struct ModuleRecords {
pub(crate) struct Records<'a> {
pub(super) enum Maker {
pub(super) fn declared_of(group: &Scoped) -> Vec<(crate::token::TokIx, GlobalKind, Option<Span>)> {
pub(super) fn fill(
pub(super) fn refused(
pub(super) fn usable_rows(tk: Toks<'_>, rows: Vec<Row>) -> (Vec<Row>, usize, usize) {
pub(super) struct Filled {
pub(super) struct ForTheHeader {
pub(super) struct MayCite {
pub(super) struct Privacy {
struct BlocksSoFar {
struct Brought {
struct Checks<'a> {
struct Imports {
struct Path<'t> {
type Fine = (Vec<(crate::token::TokIx, bool)>, crate::incr::key::KeyParts);
type HowToWrite<'a> = (
type InWords = (ImportLine, Result<Arc<ModuleExports>, String>);
type Looked = Vec<(Arc<ModuleExports>, String)>;
type Row = (crate::token::TokIx, GlobalKind, Option<Span>);
type Rows<'a> = (Option<&'a Privacy>, &'a crate::elab::Table);
use antt_terms::Globals;
use antt_text::atoms::Unmarked;
use crate::ast::ImplicitBinder;
use crate::build::Identity;
use crate::elab::around::Around;
use crate::elab::error::ElabError;
use crate::message::WhyNot;
use crate::names::{Name, NameRef, NameTable};
use crate::scope::{
use crate::span::Span;
use std::sync::Arc;
use super::{
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
