


















































































































































































































































































































                                    false => pen.pattern_binder(*name),
                                    let at = pen.rows.tk.span(line.names[nth].name);
                                    pen.fixity_line(pen.scope[first + nth].1, *own, at);
                                    pen.label(field.tok, false, Stands::Label);
                                    pen.label(n.name, false, Stands::Label);
                                    pen.row();
                                    pen.rw(Rw::As);
                                    pen.rw(Rw::Eq);
                                    self.at_a_words_place.insert((self.words.len(), w));
                                    true => pen.binder(*name, true),
                                bound.extend(match field.tok == *name {
                                bound.extend(pen.binder(*name, false));
                                continue;
                                if field.tok != *name {
                                if let Some(crate::tactic::Place::Word(w)) = other.places.get(k) {
                                if let Some(own) = own {
                                if pen.label_text(n.name) != pen.label_text(n.field) {
                                let no = pen.bound(n.name, true);
                                pen.annotated_pat(ast, labels.as_ref(), parts, *ty, &mut bound);
                                pen.closes();
                                pen.closes();
                                pen.enter(None, no);
                                pen.label(n.field, false, Stands::Label);
                                pen.opens(opener(field.instance), None, false);
                                pen.opens(TokKind::LParen, None, false);
                                pen.record_pat(labels, ps, &mut bound);
                                pen.rw(Rw::Colon);
                                pen.rw(Rw::Pub);
                                pen.tm(ast, *ty, Want::Any, true);
                                pen.word(TokKind::Name, Text::Fixed("*"));
                                }
                                }
                                }
                                }
                                });
                            // (left of `←` a reader takes no constructor's name)
                            // (the names are in force below, where their uses are written as projections)
                            0 if o.leads => Side::First,
                            _ => Side::Between,
                            ast,
                            bound.extend(self.pattern_binder(*name));
                            ends && side == Side::Last,
                            for (nth, own) in line.fixities.iter().enumerate() {
                            for other in shapes {
                            h if h + 1 == args.len() && o.trails => Side::Last,
                            if line.names.is_empty() {
                            if line.public {
                            it.passes = crate::ast::over_bounds(&it.passes, &bounds)
                            LamBinder::Annotated { labels, parts, ty } => {
                            LamBinder::Anon(x) => bound.extend(pen.binder(*x, false)),
                            LamBinder::Implicit { field, name } => {
                            LamBinder::Name(x) => bound.extend(pen.pattern_binder(*x)),
                            LamBinder::Record(labels, ps) => {
                            LamBinder::Tuple(ps) => pen.tuple_pats(ps, &mut bound),
                            LamBinder::Typed { name, ty, .. } => {
                            let a = args.next().expect("one for each place that is no word");
                            let at = pen.rows.tk.span(*field);
                            let first = pen.scope.len() - line.names.len();
                            operand,
                            pen.fixity_line(no, fixity, pen.rows.tk.span(*field));
                            pen.fixity_line(pen.by_tok[name], *fixity, pen.rows.tk.span(*name));
                            pen.line(DeclSort::Fixity);
                            pen.list_of_an_open(&line.names, |pen, (_, n)| {
                            pen.name(TokKind::Name, Text::Of(no), Mark::Uses(no), at);
                            pen.row();
                            pen.row();
                            pen.rw(Rw::Open);
                            pen.rw(Rw::Pub);
                            pen.rw(Rw::Use);
                            self.label(field.tok, false, Stands::Label);
                            self.rw(Rw::Eq);
                            self.rw(Rw::Times);
                            self.tm(ast, *a, Want::Atom, false);
                            Want::Operand(o, side),
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                            });
                        && !self.p.applied.ways.iter().any(|it| it.2 == name)
                        && (1..MOST_PRIMES).any(|k| c.bring(w, &primed(k), None)))));
                        (mark.skip, mark.label) = (1, Some(tok));
                        (t, row) = (rest, true);
                        (t, row) = (rest, true);
                        );
                        ..
                        .any(|(other, _)| !std::ptr::eq(*other, *leaf) && given_by(other) == first)
                        .then(|| (name.into(), fixity, None))?
                        _ => self.parenthesized(true, |pen| pen.tm(ast, *of, Want::Any, true)),
                        _ => {}
                        args[args.len() - 1].expect("the shape says that the last place is filled");
                        bound.extend(self.binder(*name, false));
                        bound.extend(self.binder(name, implicit));
                        bound.iter().for_each(|(_, no)| self.joins_the_blocks(*no));
                        con.names.iter().for_each(|c| pen.declared(*c));
                        continue;
                        continue;
                        continue;
                        crate::tactic::Place::Term | crate::tactic::Place::List => {
                        crate::tactic::Place::Word(w) => self.word(TokKind::Name, Text::Fixed(w)),
                        false => TokKind::LParen,
                        false => {
                        for (name, fixity) in fixities {
                        Head::Derived(it) => {
                        Head::Global(_, it) => *it = crate::ast::over_bounds(it, &bounds),
                        hole += 1;
                        if !last {
                        if let Some(fixity) = r.field_fixities[k] {
                        if let Some(line) = &r.field_opened[k] {
                        if r.field_public[k] {
                        k += 1;
                        let apart = pen.bound_apart(*field, no, binder);
                        let binder = r.field_binders[k];
                        let filled = |end: bool| usize::from(end) * atoms::HOLE.len_utf8();
                        let id = (pen.minted.iter().find(|(t, _)| t == field)).map(|(_, g)| *g);
                        let last = j + 1 == components.len();
                        let mark = self.marks.last_mut().expect("just pushed");
                        let mut bound = Vec::new();
                        let no = pen.bound(*field, true);
                        let operand = args[hole].expect("every place is filled");
                        let side = if last { Side::Last } else { Side::First };
                        let side = match hole {
                        let token = &name[filled(first)..name.len() - filled(last)];
                        let want = Want::Operand(times(), side);
                        Mark::Binds(no),
                        match binder {
                        name,
                        None => 0,
                        OpShape::Section(token.into(), o, first, last)
                        pen.binds(no, *field);
                        pen.bound[no as usize].declared = Some(id);
                        pen.enter(None, pen.by_tok[&tok]);
                        pen.enter(Some(pen.rows.tk.binder_id(binder)), apart.unwrap_or(no));
                        pen.in_a_line(name, &item, at);
                        pen.name(TokKind::Name, Text::Fixed("←"), what, ast.span(arrow));
                        pen.next_is = pen.whole(ast, arrow);
                        pen.next_kind = Some(antt_ide::TokenKind::OperatorPart);
                        pen.one_list(|pen| pen.enter_all(bound));
                        pen.open_line(&w.ast, term, names, None);
                        pen.row();
                        pen.row();
                        pen.rw(Rw::As);
                        pen.rw(Rw::Colon);
                        pen.rw(Rw::Colon);
                        pen.tm(ast, con.ty, Want::Any, true);
                        pen.tm(ast, e, Want::Any, true);
                        pen.tm(ast, e, Want::Any, true);
                        pen.ty(ast, *ty, Want::Any, true);
                        repeats: true,
                        self.constructor(candidates, from)
                        self.fixities.push((no, *fixity));
                        self.fixities.push((no, *fixity));
                        self.is_bare_though_built_apart(candidates);
                        self.label(field.tok, false, Stands::Label);
                        self.name(kind, text, Mark::Is(Stands::Label), self.rows.tk.span(tok));
                        self.next_is = self.whole(ast, projection);
                        self.next_kind = Some(antt_ide::TokenKind::Projection);
                        self.pat(p, false, binds);
                        self.rw(Rw::Eq);
                        self.rw(Rw::Times);
                        self.rw(Rw::Underscore);
                        self.telescope(ast, &components[k..k + named], Telescope::Other);
                        self.tm(
                        self.ty(ast, components[j].ty, want, ends && last);
                        self.word(kind, text);
                        self.written(&text, Mark::Is(self.one_of(candidates)), from)
                        Some(_) => run - usize::from(k + run == components.len()),
                        Span::default(),
                        Text::Fixed(declared.options[*which as usize].word),
                        Text::Of(no),
                        Tm::Head(_) | Tm::Tuple(_) => self.tm(ast, *of, Want::Atom, false),
                        TokKind::Name,
                        TokKind::Name,
                        true => bound.extend(self.pun(*name)),
                        true => opener(kind == BinderKind::Instance),
                        || self.is_hidden_for_good(own)) =>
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
                    && !self.p.renamed.contains_key(&g)
                    && !wanted.contains(&(item, passes.clone()))
                    && (!(header.heads_a_whole_name)(name) || *name == path)
                    && (self.p.brought.get(own).is_some_and(others)
                    && (wants || terms || far(item))
                    && name != antt_text::show::ROOT_WORD
                    && options.is_empty()
                    && passes.binder().is_none()
                    && pen.stands_for_an_action(*x)
                    (_, &[one]) => self.meant_from_outside(one, from),
                    (candidates.iter().all(|c| items.contains(c)))
                    (false, None) => self.spelling(*sort),
                    (false, Some((text, _))) => text.to_string(),
                    (motives.iter()).for_each(|m| self.tm(ast, *m, Want::Atom, false));
                    (pen.statement(ast, t)).filter(|(_, head)| from_outside(head))
                    (self.p).brings(Source::Module, name, id, kind, fixity.map(|(_, f)| *f));
                    (self.p.brought).insert(name.to_string(), (Source::Module, vec![id]));
                    (self.p.brought.get(name)).is_some_and(|(_, items)| items[..] == [*g])
                    (self.words.iter().rposition(written)).expect("the item has a written word");
                    (Some((text, _)), _) => {
                    (t, row) = (*body, true);
                    (true, _) => self.whole_path_of(*sort),
                    );
                    );
                    ..self.brought(n, (Head::Where(value), Vec::new()), (None, None))
                    .by_name
                    .expect("counted when it came into view") -= 1;
                    .filter(|_| an_item)
                    .get(name)
                    .get_mut(part)
                    .is_some_and(|alike| alike.iter().any(clashes));
                    .map(|cut| cut.0),
                    .parts
                    .path
                    .rsplit_once('.')
                    // (a label keeps its spelling, and it or the binder apart from it is in view in the types of the later fields)
                    // (deeper than any block, so that a walk which breaks off drops it)
                    // (one token or one bracket group)
                    // (the binders after it that share its type)
                    // (the elaborator records the label's type, and which field it names, by its token)
                    // (the last component's name binds nothing, and no text writes one)
                    // (the pun: the field's name is the variable's; a text's `{_}` holds `Pat::Anon`)
                    // (written for a name alone, they are not what its type was recorded of)
                    _ => continue,
                    _ => continue,
                    _ => unreachable!("gathered above"),
                    _ => Want::Any,
                    _ => {
                    _ => {
                    ann.as_it_stands = true;
                    Arc::clone(&opened.name),
                    bound.extend(self.binder(*name, false));
                    chain.push(of);
                    continue 'statement;
                    continue;
                    continue;
                    crate::scope::DO_BIND,
                    depth: usize::MAX,
                    false => OpShape::Unwritten,
                    false => self.rw(Rw::Ruleset),
                    false => self.under_the_line[whose].push(((leaf, stands.clone()), rooted)),
                    fixity: (fixities.iter().find(|(name, _)| *name == n.name)).map(|it| it.1),
                    for (k, (field, ty)) in r.fields.iter().enumerate() {
                    for con in &d.cons {
                    for j in k + named..k + run {
                    for name in names {
                    for tok in w.declared_names() {
                    g.ast.write_out_what_names_pass(own, &stay);
                    head,
                    Head::Derived(it) => (it.sort, &it.passes),
                    Head::Global(item, passes) => (*item, passes),
                    if b.name.is_none() {
                    if last(path) != *name {
                    if let Some(&no) = self.by_tok.get(tok) {
                    if let Some((_, term, names, fixities)) = of_a_term(k) {
                    if let Some(tok) = label.0 {
                    if lines.into_iter().any(|l| *l == line) {
                    if named > 0 {
                    if of == Telescope::Parameters {
                    k += 1;
                    k += run;
                    labels.push(self.label_text(*label).to_string());
                    labels.reverse();
                    leaf.applied = None;
                    let (_, items) = self.p.brought.get(&name)?;
                    let (kind, text) = (TokKind::ProjNum(*k), Text::Own(format!(".{k}").into()));
                    let apart = pen.bound_apart(labels[k], label, binder);
                    let around = std::mem::replace(&mut pen.list_from, params);
                    let b = &self.bound[*no as usize];
                    let binder = field.name.expect("the session's check found it");
                    let bound = pen.let_head(ast, pat, *ty, *val);
                    let bracket = match implicit {
                    let closed = passes.levels().iter().flatten().all(|l| l.params_below(0));
                    let first = in_order(self.rows.row, candidates)[0].1;
                    let fixity = self.fixities.iter().find(|(f, _)| *f as usize == no);
                    let fixity = self.p.operators.get(&first)?.1;
                    let implicit = kind.is_implicit();
                    let in_force = closed || (under && !above[at.0 as usize]);
                    let in_view = pen.scope.len();
                    let item = pen.item(*item);
                    let kind = (self.rows.row)(id).kind;
                    let label = pen.bound(labels[k], true);
                    let last = ends && k + 1 == filled.len();
                    let line = (self.bound[no as usize].base.to_string(), *fixity);
                    let lines = &self.p.fixity_lines;
                    let lines = lines.iter().chain(&self.p.fixity_lines_of_this_group);
                    let member = Standing::Member { private: g.private };
                    let mut bound = Vec::new();
                    let name = self.shared_name(candidates);
                    let named = match components[k].name {
                    let names = binders[k..k + run].iter().filter_map(|b| b.name);
                    let no = pen.new_bound(name.into(), true, false, Where::Nowhere);
                    let node = self.node;
                    let operand =
                    let operand = args[0].expect("the shape says that the first place is filled");
                    let params = pen.scope.len();
                    let Piece::Atom(atom) = piece else {
                    let run = 1 + components[k + 1..].iter().take_while(|c| c.repeats).count();
                    let stands = self.p.opened[k].stands.clone();
                    let text = text.to_string();
                    match ast.get(*of) {
                    match field.tok == *name {
                    match head {
                    match place {
                    members.iter().for_each(|m| pen.group(m, outer, member));
                    name.clear();
                    None => Stands::Bound,
                    o.leads && args[0].is_some(),
                    o.trails && args[args.len() - 1].is_some(),
                    of = *under;
                    opened.fixity,
                    part += 1;
                    Pat::Var(x) | Pat::Anon(x) if *x == field.tok => binds.extend(self.pun(*x)),
                    pattern(g) || (in_force && applied.way(g, passes).is_some())
                    pen.actions.insert(pen.rows.tk.binder_id(*x), (arrow, e));
                    pen.binds(label, labels[k]);
                    pen.binds(no, n.name);
                    pen.cannot_be_read_back(|| A_LEVEL_PAST_THE_GRAMMAR.to_string());
                    pen.enter(Some(pen.rows.tk.binder_id(binder)), apart.unwrap_or(label));
                    pen.group(w, w.levels.len(), Standing::Helper);
                    pen.in_a_line(path, &item, at);
                    pen.label(*f, false, Stands::Label);
                    pen.leave(in_view);
                    pen.leave(params);
                    pen.level(least, 0, pen.rows.tk.span(*tok));
                    pen.levels.push(no);
                    pen.list_from = around;
                    pen.name(
                    pen.next_is = Some(About::Name(*f));
                    pen.next_kind = Some(antt_ide::TokenKind::Level);
                    pen.one_list(|pen| pen.enter_all(bound));
                    pen.pat_head(&c.con, c.con_span);
                    pen.patterns(&c.pats);
                    pen.row();
                    pen.rw(Rw::As);
                    pen.rw(Rw::Colon);
                    pen.rw(Rw::Eq);
                    pen.rw(Rw::MapsTo);
                    pen.tm(ast, *e, Want::Any, true);
                    pen.tm(ast, c.body, Want::Any, true);
                    pen.ty(ast, field.ty, Want::Any, true);
                    pen.unfolding_line(g);
                    pen.word(TokKind::Name, Text::Fixed("≥"));
                    place_of(&self.bound[*no as usize]).map_or(Stands::Label, Stands::Local)
                    return pen.tm(ast, t, Want::Any, true);
                    return Some((head.clone(), labels));
                    self.ann.last_mut().expect("just pushed").glued = true;
                    self.annotated_pat(ast, labels.as_ref(), parts, *ty, &mut bound);
                    self.arrow();
                    self.closes();
                    self.closes();
                    self.closes();
                    self.closes();
                    self.closes();
                    self.constructors.remove(name);
                    self.enter_all(bound);
                    self.heads_a_term = true;
                    self.items(levels, |pen, l| pen.level(l, 0, ast.span(item)));
                    self.label(*field, true, Stands::Label);
                    self.label(*field, true, Stands::Label);
                    self.label(x.tok, false, Stands::Label);
                    self.next_is = self.whole(ast, *a);
                    self.next_is = self.whole(ast, projection);
                    self.node = node.filter(|_| ast.as_built(head) == head);
                    self.node = node;
                    self.number(*n);
                    self.opens(bracket, None, false);
                    self.opens(opener(field.instance), None, false);
                    self.opens(opener(x.instance), None, false);
                    self.opens(TokKind::LBrace, Some(Sep::Comma), false);
                    self.opens(TokKind::LParen, None, false);
                    self.operators.retain(|_, (bare, _)| **bare != *name);
                    self.p.fixity_lines_of_this_group.push(line);
                    self.p.parts.extend(parts_of(name).map(str::to_string));
                    self.p.renamed.insert(id, Arc::clone(name));
                    self.p.taken.insert(name.to_string());
                    self.part(ast, op, atom, at(part));
                    self.rw(Rw::As);
                    self.rw(Rw::Colon);
                    self.rw(Rw::Colon);
                    self.rw(Rw::Eq);
                    self.rw(Rw::Pub);
                    self.rw(Rw::Pub);
                    self.rw(Rw::Pub);
                    self.sealing_marks(g);
                    self.sealing_marks(g);
                    self.tm(ast, *a, Want::Any, true);
                    self.tm(ast, *a, Want::Argument, last);
                    self.tm(ast, *a, Want::Argument, last);
                    self.tm(ast, *of, Want::Projected, false);
                    self.tm(ast, *scrut, Want::Atom, false);
                    self.tm(ast, *ty, Want::Any, true);
                    self.tm(ast, operand, Want::Operand(o, Side::First), false);
                    self.tm(ast, operand, Want::Operand(o, Side::Last), ends);
                    self.ty(ast, b.ty, Want::Any, true);
                    self.ty(ast, b.ty, Want::Sequence, false);
                    self.unfolding_line(g);
                    self.uses_as(self.of_opened[k], from, Mark::Is(stands));
                    self.word(
                    self.word(TokKind::Name, Text::Fixed("instance"));
                    self.written(&text, Mark::Is(self.item(*g)), from);
                    Some(((*id)?, *no, b.label, Arc::clone(&b.base)))
                    Some((def, g.blocks(), *to))
                    Some((k, &**group, minted.first()?.1, *openee))
                    Some(id) => Stands::Declared(id.map(|id| name_in_a_place(self.rows.row, id))),
                    Some(self.of_opened[k]),
                    Statement::Bind(b, *h, *e, *body),
                    Statement::Bind(binder, arrow, e, rest) => {
                    Statement::Then(e, rest) => {
                    t = *of;
                    t = rest;
                    Tm::Head(head) => (head, a_set || entries.contains(&at)),
                    Tm::OpApp { op, .. } => (op, true),
                    Tm::Proj(_, field) => word.then(self.label_text(*field)),
                    Tm::ProjN(_, k, _) => word.then(&k.to_string()),
                    Tm::Sub(..) => Want::Atom,
                    true => here.push(((leaf, stands.clone()), rooted)),
                    true => self.word(TokKind::Name, Text::Fixed("instances")),
                    true => {
                    unreachable!("the session's check found a tactic's row");
                    wanted.push((item, passes.clone()));
                    while let Some(LamBinder::Typed {
                    {
                    |head: &Head| pen.in_view(ast, head).is_none_or(|no| no < outside);
                    || ((w.alone_in_a_section || (for_itself && w.in_a_section))
                    || (self.names_what_unfolds && *from == Source::Prelude)
                    || (uses.iter().chain(own))
                    || parts_of(&name).any(|part| !kept(part) && taken(self, part)))
                    || self.declared_by_some_group.contains(first)
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    }) = binders.get(k + 1)
                    };
                    };
                    };
                "antt refused {} as it was built: the module's report says why",
                "antt's own scope checker has not read this print back, or not all of it: the stack ran out on this run, or a check of antt's own failed",
                "antt's own scope checker would read it as something other than what was built";
                "{name} was built with no derived definitions, and this text gets them: what uses it may be read otherwise"
                && !g.private
                && !self.p.covered.contains(name)
                && (((for_itself || w.alone_in_a_section) && c.bring(w, &w.rest, None))
                && (a.0.0.public, a.0.0.unfoldable) == (b.0.0.public, b.0.0.unfoldable)
                && (down.iter()).any(|(_, text)| **text == *name || first_name(text) == name)
                && (first == text || !self.p.brought.get(first).is_some_and(hides))
                && (others.iter()).all(|(_, text)| **text != *name)
                && (past.iter()).all(|it| self.bound[*it as usize].early.is_some())
                && (taken(self, &name)
                && a.0.0.applied == b.0.0.applied
                && behind(a) == behind(b)
                && g.modules.len() == 1
                && so_named(*def)
                &child.name,
                (
                (!name.contains('.')).then(|| (name.into(), fixity, None))?
                (_, kind) => {
                (_, Stands::Module(_)) => None,
                (a_tactic && self.is_part(s))
                (b.label, b.early) = (*label, (!label).then_some(Early::Parameter(*id)));
                (last.item_end, last.last_item) = (true, k + 1 == all.len());
                (last.item_end, last.last_item) = (true, true);
                (None, "*") => &format!("{ESCAPE_OPEN}*{ESCAPE_CLOSE}"),
                (None, _) => Some(leaf.path.rsplit_once('.')?.0),
                (None, _) if bare => {
                (None, BinderKind::Cof) => self.tm(ast, b.ty, Want::Atom, false),
                (None, path) => path,
                (path.is_some() == cut.is_some()).then_some((module, passes))
                (pen.above).extend(own.then(|| THE_PRINTS_OWN["-- ".len()..].to_string()));
                (self.above).push(another_record(&spellings[name as usize], &respelled));
                (Some(_), _) | (_, Stands::Label) => None,
                (Some(module), _) => &format!("{module}.{ESCAPE_OPEN}*{ESCAPE_CLOSE}"),
                (String::from_iter(above.iter().map(line)), self.line_begins);
                (word, anew) = match ast.get(*projection) {
                )
                )),
                );
                *k += 1;
                *name = crate::names::in_a_list(name).as_ref().into();
                *self
                ..
                ..
                .any(|b| self.bound[*b as usize].declared.is_some())
                .any(|no| self.bound[*no as usize].early.is_none())
                .as_ref()
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .filter(early)
                .filter(|(_, w)| !matches!(w.kind, ScopedKind::Open { .. }))
                .filter(|(built, written)| built != written);
                .filter(|way| !matches!(way, Spelling::As(name) if !name.contains('.')))
                .filter(|way| own || !self.is_shut(&row, way));
                .filter_map(|(id, no)| {
                .filter_map(|(id, no, label, _)| kept(no).map(|(name, at)| (id, name, at, label)))
                .iter()
                .iter()
                .map(|(name, fixity)| (name.to_string(), fixity))
                .map(|no| (as_built(no), Arc::clone(&spellings[*no as usize])))
                .map(|way| (matches!(way, Spelling::Behind(..)), way.text(&row.whole)))
                .map_or(last, |rename| rename.canonical());
                .partition(|(down, _)| *down);
                .rename
                // (a later member's fixity line is in force in the earlier ones too)
                // (a module's path stands in no list)
                // (a nested action of the statement that comes: it is written where its variable is used, and makes no row)
                // (above the line a reader refuses what else has the name)
                // (antt's own token of a named hole holds the `?`)
                // (as [`Pen::spine`] writes an application, which is what this is read back as: so the print of the print is the same text)
                // (bare, a restriction behind dimensions is read with them as an extension type)
                // (Constructors of several types may share a name. The tree has the name's one fixity line at each of the types. A text may have it once: a
                // (in a block's own header the lines of the block are not yet in force)
                // (no line in a block takes a mark)
                // (only functions have bodies to unfold)
                // (the entries of a set are no terms)
                // (the grammar takes one item)
                // (the lexer refuses a larger numeral in a level, and the whole text with it; the kernel's bound on levels lies far below)
                // (the other colors hang on the session's tables: [`Items::lay_over`])
                // (the separator follows the item's last written word: an item may end in the virtual token that closes a `do` block)
                // (Under the name that they share, which has one fixity: a header whose lines give it two is refused. One of them may go by a name of its own besides, which has
                // (what is bound nowhere in the print: no use of such a thing is written)
                // (what is declared under a generated name is in no module's table)
                // (written by the name that an `open` line in force brings)
                // `mutual` block's lines are its surroundings', and a `module _` block's join its surroundings' when it ends. A `where` block's are its own.)
                // that fixity too: [`Noted::alone_in_sections`].)
                [] => return None,
                [b] => Some((
                [one] => alone(one)?,
                [one] => Mark::Is(self.item(one)),
                _ => &[],
                _ => (way.text(&row.whole).into_owned(), false),
                _ => break,
                _ => continue,
                _ => Mark::Is(self.one_of(candidates)),
                _ => None,
                _ => None,
                _ => None,
                _ => return None,
                _ => return None,
                _ => unreachable!("a name in view, or an item"),
                _ => unreachable!("gathered above"),
                _ => unreachable!("gathered above"),
                _ => {
                _ if leaf.form == Some(LeafForm::Module) => None,
                about: m.about,
                all.join(", ")
                anew
                args,
                at: range(m),
                b.primed |= self.p.names(&b.base) || self.by_name[&*b.base].len() > 1;
                best
                binds.extend(self.pattern_binder(*h));
                binds.extend(self.pattern_binder(*x));
                body,
                bound.extend(self.binder(*x, false));
                break;
                c.free(name)
                cap,
                cases,
                children.iter().any(|child| child.name == first)
                clauses.iter().for_each(|c| self.clause(ast, *name, c));
                col: 0,
                contents: Some(e), ..
                continue;
                continue;
                continue;
                continue;
                continue;
                declared_at: None,
                defines,
                dim,
                dim,
                else {
                Err(_) => return false,
                Err(_) => {
                Err(sort)
                false => "",
                false => self.p.noted.a_section_waits = true,
                false => {
                field: None,
                for (k, a) in filled.iter().enumerate() {
                for (k, place) in shapes[*shape as usize].places.iter().enumerate() {
                for (k, w) in functions() {
                for (tok, fixity) in members.iter().flat_map(|m| &m.fixities) {
                for (which, n) in options {
                for name in primed("ℓ").take(levels as usize) {
                for piece in atoms::pieces(&name) {
                format!("it uses `{name}` at arguments for its module, and no `use` line of this print gives them here")
                format!("{}.{own}", self.whole_path_of(sort))
                from: m.from,
                g.ast.among_the_arguments_of_tactics(),
                Head::Con(candidates) => candidates,
                Head::Derived(it) => (it.sort, &it.passes),
                Head::Global(g, _) => Mark::Is(self.item(*g)),
                Head::Global(g, passes) if passes.is_empty() => std::slice::from_ref(g),
                Head::Global(item, passes) => (*item, passes),
                if !closed && !as_a_line && (leaf.public || leaf.unfoldable) {
                if !matches!(g.kind, ScopedKind::Ruleset { .. }) {
                if !motives.is_empty() {
                if (members.iter()).all(|m| matches!(m.kind, ScopedKind::Function { .. })) {
                if (terms || !passes.levels().is_empty())
                if *n > u64::from(u32::MAX) {
                if crate::scope::names_an_opened_value(toks, *name) =>
                if first {
                if g.sealing.instance {
                if hidden.is_some() {
                if last {
                if let Some((_, least)) = bound {
                if let Some(ann) = self.ann.last_mut() {
                if let Some(scrut) = scrut {
                if let Statement::Bind(LamBinder::Name(x), arrow, e, rest) = statement
                if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
                if let Tm::Let { pat, ty, val, body } = ast.get(t) {
                if let Tm::RecordUpdate(of, _) = ast.get(t) {
                if n.name != n.field || pen.bound[no as usize].primed {
                if public && !self.by_tok.get(name).is_some_and(generated) {
                if public {
                if public {
                if row.own.is_some_and(of_the_module)
                if standing != Standing::Helper {
                if standing == Standing::Alone {
                if standing == Standing::Alone {
                if std::mem::replace(&mut row, false) {
                inner_groups.push(pen.words.len());
                kind,
                kind: m.kind,
                kind: w.kind,
                label: m.label,
                LamBinder::Annotated { labels, parts, ty } => {
                LamBinder::Implicit { field, name } => {
                LamBinder::Name(x) | LamBinder::Anon(x) => bound.extend(self.binder(*x, false)),
                LamBinder::Record(labels, ps) => self.record_pat(labels, ps, &mut bound),
                LamBinder::Tuple(ps) => self.tuple_pats(ps, &mut bound),
                LamBinder::Typed { name, ty, .. } => {
                leading: (0, 0),
                leaf(pen, "", &line[0]);
                leaf(pen, &format!("{rooted}{}", first.path), &line[0]);
                leaf(pen, &one.0.0.path[path.len() + 1..], one)
                left.extend(self.unhide(part, None));
                let (around, mut k) = (self.list_from, 0);
                let (arrow, e) = self.actions[id];
                let (binders, body) = ast.whole_lambda(binders, *body, false);
                let (first, last) = (
                let (head, wants) = match t {
                let (item, passes) = match head {
                let (mut hole, mut part) = (0, 0);
                let (name, fixity) = self.p.way(*g, passes)?;
                let (of, field) = (*of, *field);
                let (sort, which) = (&it.sort, &it.which);
                let above = g.ast.reached_from(types.collect());
                let anew;
                let at = pen.rows.tk.span(n.name);
                let b = &mut pen.bound[no as usize];
                let b = &mut self.bound[self.by_tok[&n.name] as usize];
                let bound = pen.binder(*i, false);
                let bound = self.let_head(ast, pat, *ty, *val);
                let bound: Vec<_> = dims.iter().filter_map(|d| self.binder(*d, false)).collect();
                let closed = levels.flatten().all(|l| l.params_below(0));
                let cut = first.path.match_indices('.').nth(names.checked_sub(1)?);
                let filled: Vec<TmRef> = args.iter().flatten().copied().collect();
                let first = first_name(&leaf.path);
                let first = self.scope.len();
                let from_outside =
                let generated = |no: &u32| self.bound[*no as usize].generated;
                let GlobalKind::Tactic(shapes, declared) = (self.rows.row)(*tactic).kind else {
                let hidden = (!texts.is_empty()).then(|| candidates.to_vec());
                let in_view = pen.scope.len();
                let k = self.opened_at(ast, *of, *field)?;
                let k = tried.entry(Arc::clone(&b.base)).or_default();
                let kind = digits.parse().map_or(TokKind::BigNumeral, TokKind::Numeral);
                let last =
                let last = &mut self.ann[last];
                let last = pen.ann.last_mut().expect("just pushed");
                let levels = leaf.applied.iter().flat_map(|it| it.1.levels());
                let line = g.modules.first().filter(|_| applied.as_a_line.is_none());
                let member = g.below().next().filter(|_| g.modules.is_empty());
                let member = which.written(|c| self.own_name(c), taken);
                let module = &first.path[..cut.map_or(first.path.len(), |it| it.0)];
                let mut args = args.iter();
                let mut k = 0;
                let mut leaf = (*leaf).clone();
                let mut pen = Pen::new(self, rows, &[]);
                let mut pen = Pen::new(self, rows, minted);
                let mut ways = self.p.home.ways_to(&row.whole, row.own);
                let name = format!("`{}`", crate::names::shown(name));
                let name = format!("{sort_as_written}.{member}");
                let name = self.rows.tk.text(*name).trim_start_matches('?');
                let no = no.expect("a level parameter of the group, or of a block around it");
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                let no = self.levels.get(*k as usize).copied();
                let opened = &self.p.opened[k];
                let opened = self.opened_as(ast, *of, *field);
                let own = self.scope[first..].iter().map(|(_, no)| *no).collect();
                let rooted = hidden.contains(&std::ptr::from_ref(*leaf));
                let Some((statement, head)) =
                let sort_as_written = match (it.from_outside, self.p.way(*sort, &it.passes)) {
                let stay = |at: TmRef, g, passes: &Passes| {
                let taken = |name: &str| (self.rows.has_constructor)(*sort, name);
                let terms = passes.rows().next().is_some();
                let text = format!("?{name}");
                let text = Text::Own(from.text(self.rows.tk.src()).into());
                let text = Text::Own(self.host_text(from).into());
                let texts = (candidates.len() > 1).then(|| self.shared_texts(candidates));
                let types = line.iter().flat_map(|it| &it.1).map(|b| b.ty);
                let want = match ast.get(*cod) {
                let what = pen.looked_up_by_a_block(ast, head);
                let whole = self.is_meant_whole(ast, t);
                let with_it = format!("a `mod _` block's header, and with it {name},");
                let written = |w: &Word| !w.kind.is_virtual();
                line,
                line,
                line: 0,
                Mark::Binds(no) => match self.bound[*no as usize].declared {
                Mark::Is(opened.map_or(Stands::Label, |o| o.stands.clone()))
                Mark::Is(stands) => stands.clone(),
                Mark::Is(Stands::Module(whole.into())),
                Mark::Uses(no)
                Mark::Uses(no) => {
                match (texts.into_iter().flatten().find(|it| it.1), &candidates[..]) {
                match closed || leaf.applied.is_none() {
                match g.sealing.instance {
                match p {
                match statement {
                match usize::from(first) + usize::from(last) == filled {
                matches!((self.rows.row)(*tactic).kind, GlobalKind::Tactic(shapes, _) if shapes[*shape as usize].places.is_empty())
                matches!(g.kind, ScopedKind::Ruleset { .. }),
                minted.first().map(|it| (it.1, *openee))
                motives,
                name = giving_way(&b.base, *k as usize);
                name: Some(name), ..
                name_at,
                names,
                None => first
                None => free(known),
                None => matches!(line[0].0.1, Stands::Global(_) | Stands::OneOf(_)),
                None => self.global(*g, from),
                None => Some(whole(&path)),
                None => {
                None => {
                Ok(rename) => Some(rename),
                Ok(rename) => Some(rename),
                openee,
                OpShape::Infix(_, o) => Rank::Operator(o),
                OpShape::Prefix
                OpShape::Prefix
                OpShape::Prefix => Rank::Atom,
                OpShape::Prefix if args.iter().any(Option::is_some) => Rank::Spine,
                OpShape::Section(..) => Rank::Alone,
                OpShape::Unwritten => Rank::Spine,
                options,
                options,
                out_of_stack.then_some(OUT_OF_STACK)
                own: _,
                Part::Group { group, .. } => vec![&mut **group],
                pats.iter().for_each(|p| pen.arg_pat(p, binds));
                pen.ann.last_mut().expect("just pushed").glued = true;
                pen.ann[first].item_start = true;
                pen.begins_a_section(true);
                pen.binds(no, *tok);
                pen.block(|_| {});
                pen.closes();
                pen.closes();
                pen.cof(a, 1, from);
                pen.cof(a, 2, from);
                pen.cof(b, 0, from);
                pen.cof(b, 1, from);
                pen.cof(body, 0, from);
                pen.declare_all(g, Layer::Member);
                pen.ends_the_head();
                pen.enter(Some(*id), no);
                pen.enter_all(bound);
                pen.finish().map(|_| ())
                pen.finish()?;
                pen.former_named("∀", from);
                pen.former_named("∧", from);
                pen.former_named("∨", from);
                pen.group(g, outer, Standing::Alone);
                pen.in_a_line(path, brought, leaf.at);
                pen.in_a_line(rename.canonical(), brought, leaf.at);
                pen.label(*field, false, Stands::Label);
                pen.leave(in_view);
                pen.leaves(&leaves);
                pen.leaves(&pen.p.under_the_line.concat());
                pen.level(a, 1, from);
                pen.level(b, 0, from);
                pen.level(l, 0, Span::default())
                pen.level(l, 2, from);
                pen.levels.push(no);
                pen.line(DeclSort::Import);
                pen.name(TokKind::Name, Text::Of(no), Mark::Is(stands.clone()), at);
                pen.next_kind = Some(antt_ide::TokenKind::Level);
                pen.number(*n);
                pen.opens(TokKind::LBrace, None, false);
                pen.opens(TokKind::LBrace, Some(Sep::Comma), false);
                pen.pat_head(con, *span);
                pen.path_of_a_line(&format!("{rooted}{module}"), Some(passes));
                pen.rw(Rw::As);
                pen.rw(Rw::As);
                pen.rw(Rw::Pub);
                pen.rw(Rw::Pub);
                pen.rw(Rw::Unfoldable);
                pen.word(TokKind::Dot, Text::Fixed("."));
                pen.word(TokKind::Dot, Text::Fixed("."));
                pen.word(TokKind::Name, Text::Fixed("+"));
                pen.word(TokKind::Name, Text::Fixed("⊔"));
                place.at = place.at.start + above.len() as u32..place.at.end + above.len() as u32;
                r,
                r,
                Rank::Alone
                return Err(sort);
                return Held::No;
                return None;
                return Ok(format!("{its_type}.{}", self.own_name(g)));
                return one(pen, &entry[0]);
                return pen.enter(None, no);
                return pen.rw(Rw::Rest);
                s,
                s,
                ScopedKind::Open { names, openee, .. } if names.is_empty() => {
                scrut,
                self.ann[first].item_start = true;
                self.arrow();
                self.before_a_dot
                self.before_a_dot = (self.rows.row)(*g).kind == GlobalKind::Def;
                self.block(|pen| {
                self.block(|pen| {
                self.block(|pen| {
                self.bound[no as usize].fixed = true;
                self.brought.insert(name.to_string(), (from, vec![g]));
                self.by_id.get_mut(&id).expect("it is in force").pop();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.closes();
                self.cof(c, 0, from);
                self.cof(c, 0, from);
                self.declare(n.name, false, Layer::Block);
                self.declare(tok, joins, layer);
                self.declared(*name);
                self.declared(*name);
                self.declared(*name);
                self.dim(*r, from);
                self.dim(*s, from);
                self.does_not_read_back = true;
                self.does_not_read_back(&name, how);
                self.faces(ast, faces);
                self.faces(ast, faces);
                self.fixities.push((no, *fixity));
                self.fixity_line(no, *fixity, self.rows.tk.span(*tok));
                self.global(*tactic, *name_at);
                self.goes_back_to(before);
                self.head(ast, (&Head::ProjOf { of, field }, false), from);
                self.head(ast, (h, whole), from)
                self.head(ast, (op, self.is_meant_whole(ast, t)), at(0));
                self.heads_a_term = false;
                self.in_a_line(&name, &Stands::Module(whole), at);
                self.items(&g.sealing.unfolding, |pen, (at, g)| pen.unfolded(*g, *at));
                self.items(cases, |pen, c| {
                self.items(es, |pen, e| pen.tm(ast, *e, Want::Any, true));
                self.items(fields, |pen, (f, e)| {
                self.items(fields, |pen, field| {
                self.items(ps, |pen, p| pen.pat(p, false, binds));
                self.keyword(ast, kind.keyword(), &[*r, *s]);
                self.keyword(ast, Rw::Com, &[*r, *s]);
                self.keyword(ast, Rw::Hcom, &[*r, *s, *cap]);
                self.labeled_parts(labels, ps, |pen, p| pen.pat(p, false, binds));
                self.lam_binders(ast, &binders);
                self.last = None;
                self.left_out_under(Some(&blocks[..k]), &with_it, &why);
                self.level(l, 2, from);
                self.level_names(ast, levels);
                self.line(DeclSort::Fixity);
                self.line(DeclSort::Other);
                self.line(DeclSort::Other);
                self.line(DeclSort::Other);
                self.line(DeclSort::Sig);
                self.line_of_types(ast, *dim, *line);
                self.line_of_types(ast, *dim, *line);
                self.list_behind_use(&items, |pen, (item, path, name)| {
                self.list_from = around;
                self.list_from = self.scope.len();
                self.member(name, head_parts.first().copied().unwrap_or(c.span));
                self.name(TokKind::Name, text, Mark::Is(Stands::Written), from);
                self.name(TokKind::Name, Text::Of(no), Mark::Uses(no), from);
                self.nested_action(ast, arrow, e);
                self.of_opened.push(self.by_tok[&n.name]);
                self.one_list(|pen| pen.enter_all(bound));
                self.one_list(|pen| pen.enter_all(bound));
                self.opened_at(ast, *of, *field).map(|k| self.of_opened[k])
                self.opens(opener(field.instance), None, false);
                self.opens(TokKind::HoleOpen, None, true);
                self.opens(TokKind::LBrace, Some(Sep::Semi), true);
                self.opens(TokKind::LBrace, Some(Sep::Semi), true);
                self.opens(TokKind::LParen, None, false);
                self.opens(TokKind::LParen, None, false);
                self.opens(TokKind::LParen, None, false);
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.opens(TokKind::LParen, Some(Sep::Comma), false);
                self.opens(TokKind::Rw(Rw::LBrack), None, true);
                self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
                self.opens_a_block(rows, minted, (member.unwrap_or(g), 0, 0))
                self.operators.insert(Arc::clone(&name), o.fixity);
                self.p.noted.in_sections.insert(*g);
                self.p.noted.in_sections.insert(*g);
                self.p.noted.operators.insert(*g);
                self.p.noted.shared_and_hidden.extend(hidden);
                self.p.noted.shut.insert(sort);
                self.p.opened.push(Opened {
                self.p.spares_parentheses
                self.parenthesized(true, |pen| pen.the_type_with_no_field(from));
                self.part(ast, op, &token, at(0));
                self.patterns(pats);
                self.record = self.by_tok.get(&r.name).map(|name| (*name, own));
                self.rw(Rw::Arrow);
                self.rw(Rw::Arrow);
                self.rw(Rw::As);
                self.rw(Rw::Colon);
                self.rw(Rw::Colon);
                self.rw(Rw::Elim);
                self.rw(Rw::Eq);
                self.rw(Rw::Eq);
                self.rw(Rw::Eq);
                self.rw(Rw::I);
                self.rw(Rw::In);
                self.rw(Rw::In);
                self.rw(Rw::Lambda);
                self.rw(Rw::Mutual);
                self.rw(Rw::Record);
                self.rw(Rw::Record);
                self.rw(Rw::Type);
                self.rw(Rw::Unfold);
                self.rw(Rw::Unfolding);
                self.rw(Rw::Use);
                self.stands_in_the_way(&hiders, None);
                self.taken.insert(name.clone());
                self.telescope(ast, binders, Telescope::Pi);
                self.tm(ast, *body, Want::Any, true);
                self.tm(ast, *body, Want::Any, true);
                self.tm(ast, *body, Want::Atom, ends);
                self.tm(ast, *cap, Want::Atom, false);
                self.tm(ast, *e, Want::Any, true);
                self.tm(ast, *e, Want::Sequence, false);
                self.tm(ast, *list, Want::Atom, false);
                self.tm(ast, *ty, Want::Head, false);
                self.tm(ast, *ty, Want::Head, false);
                self.tm(ast, body, Want::Any, true);
                self.tubes(ast, tubes);
                self.tubes(ast, tubes);
                self.ty(ast, *cod, want, true);
                self.ty(ast, *ty, Want::Any, true);
                self.type_head(ast, (public, Rw::Data), d.name, levels, &d.params, d.ty);
                self.type_head(ast, (public, Rw::Record), r.name, levels, &r.params, r.ty);
                self.word(kind, Text::Own((**digits).into()));
                self.word(TokKind::Comma, Text::Fixed(","));
                self.word(TokKind::Dot, Text::Fixed("."));
                self.word(TokKind::Name, Text::Fixed("instance"));
                self.word(TokKind::Name, Text::Fixed(crate::tactic::BACK_MARK));
                self.word(TokKind::NamedHole, text);
                self.word(TokKind::NamedHole, Text::Own(text.into()));
                self.written(&name, Mark::Is(self.item(*sort)), from);
                shape,
                shape,
                Some((*name, clauses[0].body, names, &c.where_[k + 1].fixities))
                Some((Statement::Then(*e, *rest), head, crate::scope::DO_THEN))
                Some((text, _)) => text == name,
                Some((text, _)) => {
                Some(_) => None,
                Some(form) => form == LeafForm::Item,
                Some(k) => {
                Some(own) => (own.into(), known.1, None),
                Some(path) => Some(path),
                Some(Spelling::Through(path)) => Some(whole(&path)),
                Some(TOO_DEEP)
                Some(TOO_LONG)
                span: Span::new(start, src.len()),
                Span::default(),
                Spelling::Whole => whole(&row.whole),
                src.insert(start, ESCAPE_OPEN);
                src.push(ESCAPE_CLOSE);
                Standing::Alone => true,
                Standing::Helper => false,
                Standing::Member { private } => !private,
                stands,
                tactic,
                tactic,
                Text::Fixed(text) => src += text,
                Text::Of(no) => src += &crate::names::written(&spellings[*no as usize]),
                Text::Own(text) => src += text,
                tk.tokens().written(tk.src(), tok).into()
                Tm::App(_, Arg::Explicit(a)) => {
                Tm::App(_, Arg::Levels(levels)) => {
                Tm::App(_, Arg::Named(x, a)) => {
                Tm::Head(head @ (Head::Local(_) | Head::Global(..) | Head::Where(_))) => {
                Tm::Head(Head::Global(to, passes)) if passes.is_empty() => {
                Tm::Proj(_, field) => {
                Tm::Proj(of, label) if labels.len() < most => {
                Tm::Proj(under, _) | Tm::ProjN(under, ..) => {
                Tm::Proj(under, field) if self.opened_at(ast, *under, *field).is_some() => break,
                Tm::ProjN(_, k, label) => {
                todo.extend(g.below_mut());
                trailing: (0, 0),
                true => BEHIND_PACKAGE,
                true => self.cannot_be_read_back(|| A_SECTION_THAT_IS_NOT_WRITTEN.to_string()),
                true => {
                tubes,
                unfolding.iter().for_each(|(at, g)| self.unfolded(*g, *at));
                unreachable!("no root of a finished group reaches a pattern's node")
                unreachable!("no root of a finished group reaches a pattern's node")
                value = *f;
                way = best;
                ways
                ways.retain(|way| !way.text(&row.whole).contains('.'));
                while k < components.len() {
                {
                {
                | Head::Con(_)
                | Head::FromOutside(_)
                | Head::Global(..)
                | Head::Sibling(_)
                | Head::Where(_)
                || pen
                || pen.p.declared.contains(name)
                || pen.p.declared_by_some_group.contains(name)
                || pen.p.met.contains(name)
                || pen.p.parts.contains(name)
                || pen.p.struck.contains(name)
                || pen.p.taken.contains(name)
                || pen.p.written_above(name)
                || self.p.brought.contains_key(&*token);
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
            !a.1.under.is_empty() && a.1.under == b.1.under
            !b.primed
            !b.primed && (!b.generated || b.fixed)
            !self.is_hidden_for_good(first)
            !self.unhide(first_name(&whole), None).is_empty() || self.a_row_hides(&whole, g);
            "`{}` was built apart from its `mod _` block, and stands here by its bare name, which has the block's parameters: at others this does not read back (no verdict changes).",
            #[cfg(test)]
            && !(name.contains('.') && self.is_hidden_for_good(first_name(name)))
            && !matches!(through, Some(Spelling::Through(_)))
            && !matches!(through, Some(Spelling::Through(_)))
            && !of_the_prelude
            && !own
            && !self.bound[no as usize].primed;
            && (!self.chosen.contains(word) || brought_for_a_fellow)
            && (above.iter().flatten()).any(|it| it == name || parts_of(name).any(|p| it == p))
            && (field, declared_at) == (&other.field, &other.declared_at)
            && (name.contains('.') || self.p.modules.contains(name));
            && (self.found(&name) != own || parts_of(&name).any(|p| self.found(p).is_some()));
            && (self.p.again_under_other_names || self.seen_by_other_groups)
            && (whole || matches!(way, Spelling::Behind(..)))
            && let OpShape::Section(token, ..) = self.op_shape(ast, t, true)
            && let Some((name, _)) = self.operator(ast, op, args, true)
            && let Some(best) = open.into_iter().next()
            && let Some(text) = self.p.some_way(g)
            && match standing {
            && passes.is_empty()
            && self.applied.as_a_line.is_some()
            && self.is_meant_whole(ast, t)
            && self.is_part(&base)
            && self.is_shut(&row, &Spelling::Whole)
            && self.names_what_unfolds
            && self.out.text.contains(THE_PRINTS_OWN)
            && self.own_name(*g) == name
            && self.p.struck.contains(base);
            'statement: loop {
            (!b.primed).then(|| (Arc::clone(&b.base), fixity.map(|(_, f)| *f), Some(no)))
            (!passes.is_empty() && self.p.way(item, passes).is_none()).then_some(item)
            ("" | "←", _) => None,
            ("←", Tm::Lam(binders, body)) => match &binders[..] {
            (&shape, self.in_view(ast, op))
            (0..MOST_PRIMES).any(|k| c.bring(w, &each_part_primed(name, k), Some(name)));
            (_, Rank::Tail | Rank::Arrow | Rank::Alone) => false,
            (alike.iter()).all(|parameter| self.bound[*parameter as usize].early.is_some());
            (at.start, std::cmp::Reverse(at.end))
            (b.layer, b.early) = (Layer::Block, Some(Early::Opened(tok)));
            (b.layer, b.primed) = (Layer::Block, primed);
            (c.where_.iter().enumerate())
            (g.sealing.unfolding.iter()).for_each(|(at, g)| self.unfolded(*g, *at));
            (mark.skip, mark.label) = (u32::from(dot), Some(tok));
            (name, operator)
            (None, _) => false,
            (None, _) => return,
            (None, Head::Global(g, passes)) => match self.p.way(*g, passes) {
            (None, None) => {
            (None, Some((whole, _))) => format!("{BEHIND_PACKAGE}{whole}"),
            (ScopedKind::Function { name, clauses, .. }, ScopedKind::Open { names, .. })
            (self.by_name.get(first_name(s))).map_or(0, |alike| alike.iter().filter(hides).count())
            (self.declared_in).extend(minted.iter().map(|it| (it.1, block.id)));
            (self.node).replace((ast.tree(), ast.as_built(t), a_name && ast.as_built(t) == t));
            (self.p.noted.own).extend(parts_of(&opened.name).map(str::to_string));
            (self.p.noted.own).extend(parts_of(name).map(str::to_string));
            (self.p.noted.whole_in_a_term).extend((!takes_nothing).then_some(g));
            (self.p.noted.written).extend(parts_of(&b.base).map(str::to_string));
            (self.record.iter()).any(|(_, own)| own.contains(&no))
            (self.shared.iter()).any(|(g, text)| text == name && self.fellows(shared, *g, item));
            (Some((text, _)), _) => text.clone(),
            (Some(_), Some((g, minted))) => {
            (Some(levels), None) => {
            (Some(no), _) => self.in_view(ast, head) == Some(no),
            (tree, node, false) => About::Head(tree, node),
            (tree, node, true) => About::Node(tree, node),
            (Want::Any, _) | (_, Rank::Atom) => true,
            (Want::Argument, Rank::Operator(o)) if !o.leads && !o.trails => {
            (Want::Atom | Want::Argument | Want::Operand(_, Side::Last), Rank::Tail) => ends,
            (Want::Atom | Want::Argument, _) => false,
            (Want::Head, rank) => matches!(rank, Rank::Spine),
            (Want::Operand(..), Rank::Times) => false,
            (Want::Operand(over, side), Rank::Operator(o)) => over.takes_bare(side, o),
            (Want::Projected, _) => self.takes_the_dot(ast, t),
            (Want::Sequence, _) | (Want::Operand(..), Rank::Items | Rank::Spine) => true,
            ));
            ));
            ),
            );
            );
            *from != Source::Module
            *kept = (here, ast.marks(MADE));
            *name = free;
            *self.parts.entry(part.to_string()).or_default() += 1;
            ..Printing::default()
            ..TokAnn::default()
            .any(|g| *g != item && (self.header.means)(name, *g));
            .any(|g| g.ast.a_name_passes())
            .as_mut()
            .chain(texts(first).into_iter().filter(shared))
            .chain(to_the_row)
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .count()
            .enumerate()
            .expect("an opener has its group");
            .filter(|(built, written)| built != written);
            .filter(|(in_the_tree, all)| in_the_tree == shared && all.contains(&item))
            .filter(|(text, _)| !self.p.covered.contains(text))
            .filter(|k| own.is_none_or(|own| rank(*k) < rank(own)))
            .filter(|leaf| {
            .filter(|no| !self.bound[*no as usize].primed)
            .filter(|parameter| self.bound[*parameter as usize].base == base)
            .filter_map(|(k, (leaf, _))| (!in_scope(k)).then_some(*leaf))
            .find(|(_, other)| self.bound[*other as usize].base == base);
            .find(|(name, (_, items))| items[..] == [g] && fits(name))
            .flat_map(of)
            .flat_map(|(_, all)| all)
            .group
            .groups()
            .is_some_and(|at| row.whole[..at as usize] == *PRIM_PREFIX);
            .is_some_and(|before| !crate::fmt::together(before, first))
            .is_some_and(|own| own > from && !(self.rows.leads_down)(module(from), module(own)))
            .iter()
            .last
            .map(std::ptr::from_ref)
            .map(|(_, no, _, built)| (Arc::clone(built), Arc::clone(&settled[*no as usize].0)))
            .map(|(_, parameter)| *parameter)
            .map(|(b, name)| (Arc::clone(name), place_of(b)))
            .map(|(name, _)| name.as_str())
            .map(|k| alike[k])
            .map(|projection| {
            .map(|tok| tk.text(tok).to_string()))
            .own
            .p
            .partition(|way| self.is_shut(&row, way));
            .rposition(|o| o.head == head && o.labels == labels && o.field == field)
            .take_while(|(open, id)| open.id == **id)
            // (A `×` in a `×` is a component that is itself a product. Under another operator, a component's name would be
            // (A bare name that a line brings goes by the whole name, which they may share: it may be brought for one of them alone.)
            // (a blank line follows a block)
            // (a call that is the tactic's name alone)
            // (a closed operator begins and ends with a part of its own, so among an application's arguments it is one operand)
            // (A line given as data has no glob: its last name `*` is an item's. In a text that name is escaped, or the line would be one.)
            // (a line that says which it brings is written in that form, whatever came of it)
            // (a module that is given levels ends the path, or stands before the list)
            // (A module whose path is one name is written by that name, with a line or without; but by none that begins as a whole path does. Where
            // (a name that passes levels to the type passes none to a constructor)
            // (a part that is a name of the module or of its header too could be read as that name: spec §2.4, R1)
            // (a reader takes the section's token for a section only if nothing is spelled so)
            // (a section fills places at the two ends of the name alone, one at least, and leaves one open)
            // (a whole name whose first name, its library's or the prelude's, is hidden)
            // (all but the definition that the line itself makes of its value)
            // (also where only places at the end are open: the name applied to the rest is another kernel term, equal by η alone)
            // (an item that is named by its module's path stands in no operator form)
            // (an update's `t.0x1` is the field `1` of `t`, and `t.«0x1»` a field of that name)
            // (behind its module's name a constructor's name means all that share it there)
            // (each group but the outermost is the one item of the group around it)
            // (in a `where` block its clause has declared the name)
            // (In a text the path behind `use` names a module, and anything else stands in the list of a `from` line, alone and with an `as` name too.)
            // (In operator form the part `←` would be taken for something else: first in a bracket `(← a)` is a nested action, or is refused as ambiguous, and in a
            // (its parts are counted while it is in view, [`Pen::new`]: they leave with its block)
            // (no blank line stands between such a line and the next, or the group)
            // (the binders after it that share its type)
            // (the elaborator tells a blank as antt prints one, `?0`, from a `_` by the text at its place)
            // (the leaves of a line begin alike, so what covers the first name for one of them sends the line to the libraries)
            // (the rest stands after the statement: a host that gives all that it builds one place has built no block)
            // (the value of a line has no name in the print)
            // (under the first spelling that is free for it; one that a line brings for a fellow counts as free, so that the fellows meet under one)
            // (what no walk can respell stays in the way, and so does what the header brings or the module has declared under the token's spelling)
            // (what reaches as far right as it can may end a sequence)
            // (what the name meant until now is hidden)
            // (written by the opened name)
            // above, where a reader would refuse it.
            // bound to the end of the whole sequence.)
            // so many spellings are taken, the module gets no line, and its items stay whole.)
            // statement of a `do` block `a ← b` is a bind. A section's token is one word, `←◌⇢`, and is read.)
            // The name is respelled if no text could bring it here: the module has declared it, a line of this block or of one around it brings it, a
            // variable in scope has it (`scope/open.rs`, `open_line`). And if an earlier walk found it in the way of a later group's names, or the print has written it
            [binders, members, g.names_opened()].concat()
            _ => &[],
            _ => &[],
            _ => (TokKind::Rw(Rw::RBrack), Rw::RBrack.spelling()),
            _ => below_it || self.applied.as_a_line.is_some() || passes.begins_below(0),
            _ => false,
            _ => g,
            _ => Mark::Is(Stands::Label),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => OpShape::Unwritten,
            _ => return false,
            _ => Rw::LBrack.spelling(),
            _ => self.by_the_best_way(g),
            _ => self.whole_path_of(g),
            _ => Telescope::OfARecord,
            _ => text,
            _ => Vec::new(),
            _ => way.text(&row.whole),
            _ if at == ast.span(*f) && at.end <= ast.span(*rest).start => {
            _ if covered => _ = self.brought.insert(name.to_string(), (from, Vec::new())),
            _ if filled == args.len() => OpShape::Prefix,
            _ if whole => self.p.home.mounts.written(&row.whole),
            a_type: false,
            about,
            about: _,
            above.extend(words.map(|line| format!("  {line}")));
            above.push(does_not_read_back(&name, refusal));
            above.push(format!(
            above.push(format!(
            above.push(format!("in {what} its author wrote:"));
            above: Vec::new(),
            actions: Map::default(),
            alike
            ann: Vec::new(),
            antt_text::atoms::canonical(gives).into_owned()
            ArgPat::Explicit(p) => self.pat(p, true, binds),
            ArgPat::Named(field, p) => {
            Assoc::Left => Rw::Infixl,
            Assoc::Non => Rw::Infix,
            Assoc::Right => Rw::Infixr,
            at,
            at,
            at.map(|at| (Arc::clone(name), at))
            at_a_words_place: Set::default(),
            b.primed = !b.fixed;
            base,
            before_a_constructor: false,
            before_a_dot: false,
            begins: self.spelled_by_group.len().saturating_sub(1),
            behind(a).is_some()
            binders: (bound.into_iter())
            blank: false,
            blank_before: !kind.is_virtual() && std::mem::take(&mut self.blank),
            bound: Vec::new(),
            brings: None,
            brings: Some((name.to_string(), w.item, w.kind, w.fixity)),
            by_id: Map::default(),
            by_name: TextMap::default(),
            by_tok: Map::default(),
            c.chosen.insert(free.clone());
            candidates.iter().all(|c| items.contains(c))
            ClauseLhs::Alias => self.member(name, c.span),
            ClauseLhs::Patterns { pats, head_parts } => {
            Cof::And(a, b) => self.parenthesized(tight > 1, |pen| {
            Cof::Eq(r, s) => {
            Cof::Forall(i, body) => self.parenthesized(tight > 0, |pen| {
            Cof::Or(a, b) => self.parenthesized(tight > 0, |pen| {
            Cof::Var(id) => self.variable_of_a_formula(*id, from),
            continue;
            continue;
            covered: covered.iter().cloned().collect(),
            crate::names::shown(&self.own_name(constructors[0]))
            declared: None,
            declared_at,
            depth: 0,
            depth: self.p.blocks.len(),
            Dim::One => self.number(1),
            Dim::Var(id) => self.variable_of_a_formula(id, from),
            Dim::Zero => self.number(0),
            does_not_read_back: false,
            early: None,
            ends: None,
            false => "",
            false => (TokKind::Name, name.into_owned()),
            false => crate::names::written(self.label_text(tok)),
            false => DeclSort::Other,
            false => None,
            false => None,
            false => self.unhide(&base, Some(no)),
            false => self.waiting.push((under.to_vec(), said, line)),
            false => Text::Of(no),
            false => TokKind::Name,
            false => TokKind::Name,
            false => TokKind::Name,
            false => whole,
            false if tk.tokens().kind(tok) == TokKind::QName => {
            field,
            field: self.label_text(n.field).to_string(),
            fields,
            fields: &[],
            first_name(name) == name && items.contains(&g) && items.iter().any(|other| *other != g);
            fixed,
            fixities: Vec::new(),
            fixity: fixity.or(row.and_then(self.rows.fixity_of_a_field)),
            for (at, t) in (0..).map(TmRef).zip(g.ast.terms()) {
            for (id, name, at, label) in &block.binders {
            for (leaf, stands) in all {
            for (name, at) in &block.levels {
            for field in under.iter() {
            for first in inner_groups.into_iter().skip(1).rev() {
            for n in names {
            for part in parts_of(&name) {
            for part in parts_of(base) {
            for place in &mut self.out.places[places..] {
            for t in g.ast.terms_mut().filter(|_| !bounds.is_empty()) {
            format!("{its_type}.{own}")
            format!("{}.{own}", row(sort).whole).into()
            found = own.into_iter().collect();
            from,
            from,
            from,
            gave_out: None,
            generated,
            Gives::Items(items) => {
            Gives::Module(name) => {
            Gives::Module(name) if last(&path) == name => {}
            GlobalKind::Con { .. } => {
            GlobalKind::Con { sort }
            GlobalKind::Con { sort } => Some(sort),
            GlobalKind::Con { sort } if self.p.brought.get(&own).is_some_and(others) => {
            GlobalKind::Field { record, .. } => Some(record),
            group: Box::new(group.clone()),
            h,
            head = *f;
            head = *f;
            head,
            Head::Con(candidates) => candidates,
            Head::Con(candidates) => match candidates[..] {
            Head::Con(candidates) => match candidates[..] {
            Head::Con(candidates) => self.constructor(candidates, from),
            Head::Con(candidates) if whole => {
            Head::Derived(it) => {
            Head::FromOutside(g) => self.meant_from_outside(*g, from),
            Head::Global(g, _) => alone(*g)?,
            Head::Global(g, _) => Mark::Is(self.item(*g)),
            Head::Global(g, passes) => match self.p.way(*g, passes) {
            Head::Global(g, passes) if !passes.is_empty() => {
            Head::Global(g, passes) if passes.is_empty() => std::slice::from_ref(g),
            Head::Hole {
            Head::Hole {
            Head::Hole { .. }
            Head::Hole { .. } => self.word(TokKind::Hole, Text::Fixed("?")),
            Head::Local(_)
            Head::Local(id) => Mark::Uses(*self.by_id[id].last().expect("it is in force")),
            Head::Local(id) => of_bound(*self.by_id.get(id)?.last()?)?,
            Head::Local(id) => self.by_id.get(id).and_then(|v| v.last().copied()),
            Head::Local(id) => self.local(*id, from),
            Head::Local(id) if self.actions.contains_key(id) => {
            Head::Opened { .. } => unreachable!("the session's check found none left"),
            Head::Placeholder => self.rw(Rw::Underscore),
            Head::Placeholder if crate::token::is_a_printed_blank(self.host_text(from)) => {
            Head::ProjOf { of, field } => match self.opened_at(ast, *of, *field) {
            Head::ProjOf { of, field } => {
            Head::ProjOf { of, field } => {
            Head::ProjOf { of, field } => {
            Head::Sibling(tok) | Head::Where(tok) => Mark::Uses(self.by_tok[tok]),
            Head::Sibling(tok) | Head::Where(tok) => of_bound(*self.by_tok.get(tok)?)?,
            Head::Sibling(tok) | Head::Where(tok) => self.by_tok.get(tok).copied(),
            Head::Sibling(tok) | Head::Where(tok) => self.member(*tok, from),
            heads_a_term: false,
            here
            hidden => {
            home,
            id: *id,
            id_of[*mark] = PlaceId((first_id + k) as u32);
            if !fields.iter().any(|(f, _)| *f == tok) {
            if !path.is_empty() {
            if !respelled.is_empty() {
            if (hiders.is_empty() && !self.a_row_hides(&text, g)) || own {
            if (self.rows.shares_its_name)(g) {
            if anew {
            if args.contains(&None) {
            if bare && waits {
            if child.public {
            if first < self.words.len() {
            if first.unfoldable {
            if k < shared {
            if k > 0 {
            if k > 0 {
            if let (None, Some((module, passes))) = (path, given) {
            if let (true, [g]) = (stays, applied) {
            if let Err(why) = self.opens_a_block(rows, minted, (under, k, own.start)) {
            if let Gives::Module(name) = &line.gives {
            if let GlobalKind::Con { sort } = row.kind {
            if let Some(&no) = pen.by_tok.get(&n.name) {
            if let Some(&no) = self.by_tok.get(tok) {
            if let Some(&no) = self.by_tok.get(tok) {
            if let Some(id) = id {
            if let Some(its_type) = self.p.some_way(sort).filter(|_| whole) {
            if let Some(rename) = &leaf.rename {
            if let Some(Text::Own(name)) = self.words.get_mut(first).map(|it| &mut it.text) {
            if n.name != n.field || primed {
            if own {
            if public {
            if self.at_a_words_place.contains(&(k, &src[start..])) {
            if the_line && !leaves.is_empty() {
            if under.is_empty() {
            if with_next > self.open_of(next) {
            in_view(s) + usize::from(self.a_row_hides(s, g) || cannot_stand(s) || is_shut(s))
            it.1 == *passes && [passes.steps(), it.1.fewest()].contains(&passes.fewest())
            items.push(head);
            joins: false,
            k += 1;
            k += run;
            kind,
            kind,
            kind: kind_of_name,
            label: _,
            label: false,
            label: None,
            labels,
            layer: Layer::Local,
            leaf: leaf(format!("{module}.{}", w.rest), rename),
            leaf: leaf(path, rename),
            left.extend(self.unhide(&token, None));
            let (_, said, line) = self.waiting.remove(0);
            let (above, (text, places)) =
            let (down, others): (Vec<_>, Vec<_>) = (ways.iter())
            let (entries, a_set) = (
            let (id, no) = self.scope.pop().expect("the loop's condition");
            let (item, passes) = match head {
            let (name, at) = &settled[no as usize];
            let (name, tok) = (Arc::clone(&pen.p.opened[k].name), pen.p.opened[k].tok);
            let (new, old) = (&self.bound[no as usize], &self.bound[earlier as usize]);
            let (Tm::Head(head) | Tm::OpApp { op: head, .. }) = t else {
            let (true, Some(Some(id))) = (b.joins, b.declared) else {
            let (word, start) = (toks.toks[m.word as usize].span, base + at[m.word as usize]);
            let a_line = matches!(g.kind, ScopedKind::Open { .. });
            let all: Vec<String> = refused.iter().map(named).collect();
            let an_item = match first.form {
            let applied: &[GlobalId] = match op {
            let as_built = |no: &u32| Arc::clone(&self.bound[*no as usize].base);
            let at = range(&self.marks[*k]);
            let b = &binders[k];
            let b = &mut pen.bound[no as usize];
            let b = &mut pen.bound[no as usize];
            let b = &mut self.bound[*nearer as usize];
            let b = &self.bound[**b as usize];
            let b = &self.bound[no as usize];
            let bare = of_a_pi && b.name.is_none() && b.kind != BinderKind::Cof;
            let base = &self.bound[no as usize].base;
            let base = Arc::clone(&b.base);
            let binders = key.1.into_iter().map(|it| it.0).collect();
            let bound = ast.level_bounds().iter().find(|it| it.0 == k);
            let bounds = its.filter(|it| !it.is_empty()).unwrap_or(around);
            let brought = (value.clone()).map(|value| pen.brought(n, value, (found, own)));
            let clashes = |other: &u32| pen.bound[*other as usize].layer != Layer::Member;
            let earlier: Vec<u32> = (self.nearer(&base, None).into_iter())
            let early = |no: &u32| self.bound[*no as usize].early.is_some();
            let filled = args.iter().map(Option::is_some).collect();
            let filled: Vec<bool> = args.iter().map(Option::is_some).collect();
            let first = &line[0].0.0;
            let first = first.filter(|it| it.0 == ModuleId::OF_THE_LINE)?;
            let first = first_name(text);
            let first = member.unwrap_or(g).modules.first();
            let first = self.words.len();
            let first = self.words.len();
            let fixity = self.fixities.iter().rev().find(|(b, _)| *b == no);
            let found = pen.fields.get(nth).and_then(|field| field.row);
            let free = |name: &String| {
            let given = first.applied.as_ref().and_then(|(names, passes)| {
            let gives = (leaf.rename.as_ref()).map_or(last, |rename| rename.canonical());
            let gives = leaf
            let gives_way = if new.fixed && !old.fixed { earlier } else { no };
            let hidden = pen.found(first_name(&first.path)).is_some();
            let hiders = self.unhide(first_name(&text), None);
            let hides = |(from, _): &(Source, _)| *whole || *from == Source::Module;
            let its = g.ast.levels_at_least(usize::MAX).ok();
            let its_type = self.by_the_best_way(sort).expect("no constructor");
            let k = self.levels.len() as u32;
            let keep = self.open_of(under).max(self.open_of(next));
            let kept = |part: &str| parts_of(&b.base).any(|old| old == part);
            let key = crate::incr::key::GroupKey::scoping_fault_and_binders(tk, &no_name, g, stack);
            let known = self.p.operators.get(&one)?;
            let last = ends && items.is_empty();
            let last = leaf.path.rsplit('.').next().unwrap_or(&leaf.path);
            let last = leaf.path.rsplit('.').next().unwrap_or(&leaf.path);
            let levels = passes.levels().iter().flatten().map(Level::of_the_kernels);
            let line = |said: &String| format!("{}\n", format!("-- {said}").trim_end());
            let m = &self.marks[mark];
            let member = g.below().next().filter(|_| g.modules.is_empty());
            let members = if a_line { Vec::new() } else { g.members() };
            let mut bound = Vec::new();
            let mut here = Vec::new();
            let mut inner_groups = Vec::new();
            let mut left = self.unhide(&name, own);
            let mut name = b.base.to_string();
            let mut row = true;
            let mut todo = match part {
            let name = &spellings[no];
            let name = crate::names::shown(&name);
            let name = pen.label_text(n.name);
            let name = self.own_name(item);
            let named = |name: &String| format!("`{}`", crate::names::shown(name));
            let no = pen.new_bound(name, true, false, Where::Nowhere);
            let no = pen.new_bound(name.into(), false, false, Where::Nowhere);
            let no = self.bound(*tok, true);
            let of_blocks = (self.p.blocks.iter()).flat_map(|b| b.respelled.iter().cloned());
            let open = (ways.iter().chain([&Spelling::Whole]))
            let operator = Operator::named(&name, fixity.map(Fixity::for_the_printer));
            let own = &of.whole[of.own.unwrap_or(0) as usize..];
            let own = (own.iter())
            let own = outer..outer + *nlevels as usize;
            let own = pen.fields.get(nth).and_then(|field| field.fixity);
            let own = self.in_view(ast, op);
            let own = self.p.home.short(&row.whole).len() < row.whole.len();
            let own = || self.p.operator_of_its_own(one, &filled);
            let path = format!("{}.{}", row.module, row.rest);
            let path = match (path.strip_suffix(".*"), path) {
            let path = match behind(&line[0]).filter(|_| line.len() > 1) {
            let path = path.map(|path| given.map_or(path, |it| it.0));
            let primed = pen.p.respelled.contains(&Early::Opened(n.name))
            let public = first.public;
            let public = public && !NO_LINE_IS_PUB_IN_THIS_TEST.get();
            let respelled: Vec<_> = of_blocks.chain(own).collect();
            let rooted = match hidden || line.iter().any(|one| one.1) {
            let row = (self.rows.row)(*c);
            let run = 1 + binders[k + 1..].iter().take_while(|b| b.repeats).count();
            let serves = !self.p.shares_its_operator(one) && has_a_form_for(&known.0, &filled);
            let shown = crate::names::shown(&name);
            let Some((label, p)) = field else {
            let Some(free) = primed(last).take(spellings).find(free) else {
            let Some(path) = path else {
            let stands = found.map_or(Stands::Label, |id| pen.item(id));
            let stands = match &m.what {
            let start = src.len();
            let stays = left
            let takes = matches!(g.ast.get(value), Tm::RecordLit(_));
            let text = best.text(&row.whole);
            let text = |way: &Spelling| match way {
            let under = &entry[0].1.under;
            let under = todo[0].blocks().first() == Some(&ModuleId::OF_THE_LINE);
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let what = if lists.is_some() { "this line" } else { &name };
            let whole = format!("{}{}", pen.p.home.prefix, child.name);
            let why =
            let why = if takes { NO_MODULE_LINE } else { NO_USE_LINE };
            let with_next = (under.iter().zip(next)).take_while(|(a, b)| a == b).count();
            let words = at.text(rows.tk.src()).trim_end().lines();
            LetPat::Instance(x) => {
            LetPat::Name(x) | LetPat::Arguments(x) => bound.extend(self.binder(*x, false)),
            LetPat::Record(labels, ps) => self.record_pat(labels, ps, &mut bound),
            LetPat::Tuple(ps) => self.tuple_pats(ps, &mut bound),
            Level::Blank => self.rw(Rw::Underscore),
            Level::Max(a, b) => self.parenthesized(tight > 0, |pen| {
            Level::Num(n) => self.number((*n).into()),
            Level::Param(k) => {
            Level::Plus(l, n) => self.parenthesized(tight > 1, |pen| {
            levels: levels.into_iter().filter_map(kept).collect(),
            levels: Vec::new(),
            list_from: usize::MAX,
            Mark::Is(stands),
            marks: Vec::new(),
            marks_of: Default::default(),
            match &binders[k] {
            match &w.text {
            match (&leaf.rename, brought) {
            match (b.name, b.kind) {
            match ast.get(item) {
            match ast.get(of) {
            match ast.get(projection) {
            match ast.get(t) {
            match b.generated {
            match g.ast.get(value) {
            match self.p.further {
            match self.rows.around.and_then(|around| around.way_to(&path)) {
            matches!(brought, Stands::Module(_)) || leaf.form == Some(LeafForm::Module)
            matches!(g.ast.get(*value), Tm::RecordLit(fields) if fields.is_empty())
            minted,
            minted: minted.to_vec(),
            name,
            name.starts_with(antt_text::atoms::HOLE) || name.ends_with(antt_text::atoms::HOLE);
            name: self.label_text(n.name).into(),
            names_what_unfolds: false,
            next_is: None,
            next_kind: None,
            no.expect("a group mentions as its own only a name that is in view"),
            node: None,
            None => !(self.header.taken)(word) && !self.chosen.contains(word),
            None => crate::names::written(name).into_owned(),
            None => false,
            None => match head {
            None => self.label(tok, false, Stands::Label),
            None => self.projected_from(ast, openee, usize::MAX),
            None => self.texts.push((w.item, name.to_string())),
            None => self.tuple_pats(parts, binds),
            None => {
            of_blocks: 0..0,
            of_opened: Vec::new(),
            of_the_group.extend(self.spelled.sorted().cloned());
            OfTheWhole::NotRead => self.says(
            OfTheWhole::Refused(refusal) => self.does_not_read_back("this print", refusal),
            OfTheWhole::Still(name, how) => {
            one(self, x);
            one(self, x);
            op: Head::Con(all), ..
            open.map(text).collect()
            open: Vec::new(),
            opened.name = Arc::clone(&spellings[no as usize]);
            opened: Vec::new(),
            operators: (std::mem::take(&mut self.operators).into_iter())
            operators: Default::default(),
            OpShape::Infix(name, o) => {
            OpShape::Prefix | OpShape::Unwritten => {
            OpShape::Section(token, o, first, last) => {
            Origin::Generated { hint, .. } => (hint, true),
            Origin::Given { name, .. } => (name, false),
            Origin::Written(_) => (self.rows.tk.text(tok), false),
            other => matches!(other, Tm::App(..)),
            other => matches!(other, Tm::Proj(..) | Tm::ProjN(..) | Tm::Tuple(_)),
            outer = own.end;
            p,
            part(pen, p);
            Part::Group { group, .. } => Some(&**group),
            Part::Group { group, .. } => Some((&mut **group, Default::default())),
            Part::Group { group, minted, .. } => match &group.kind {
            parts: TextMap::default(),
            past.clear();
            Pat::Con { con, span, pats } => self.parenthesized(atom && !pats.is_empty(), |pen| {
            Pat::Hyp(x, h) => {
            Pat::Record(_, labels, ps) => {
            Pat::Tuple(ps) => {
            Pat::Var(t) | Pat::Anon(t) => binds.extend(self.pattern_binder(*t)),
            path.insert_str(0, BEHIND_PACKAGE);
            PatHead::Con(candidates) => self.constructor(candidates, from),
            PatHead::Def(g) | PatHead::As(g, _) => self.global(*g, from),
            PatHead::Rest => {}
            PatHead::Sibling(tok) => self.member(*tok, from),
            pen.begins_an_import(path.is_some());
            pen.closes();
            pen.cof(&f.cof, 0, f.cof_span);
            pen.cof(&t.cof, 0, t.cof_span);
            pen.enter(None, no);
            pen.enter(None, no);
            pen.items(entry, one);
            pen.label(**label, false, Stands::Label);
            pen.label(n.field, false, stands.clone());
            pen.line(DeclSort::Import);
            pen.line(DeclSort::Import);
            pen.list_behind_use(line, |pen, one| {
            pen.name(kind, Text::Own(text.into()), what, from)
            pen.name(TokKind::Name, Text::Of(no), what, from)
            pen.of_opened.push(no);
            pen.opened.extend(brought.map(|opened| (opened, no)));
            pen.p.taken.insert(gives.to_string());
            pen.path_of_a_line(&format!("{rooted}{path}"), given.map(|it| it.1));
            pen.rw(Rw::Eq);
            pen.rw(Rw::MapsTo);
            pen.rw(Rw::MapsTo);
            pen.rw(Rw::Mod);
            pen.rw(Rw::Use);
            pen.spelled.contains(name)
            pen.tm(ast, f.body, Want::Any, true);
            pen.under(t.dim, |pen| pen.tm(ast, t.body, Want::Any, true));
            pen.written(
            primed: false,
            record: None,
            refused,
            respelled: respelled.collect(),
            return Err(TOO_DEEP.to_string());
            return Err(why);
            return false;
            return false;
            return false;
            return false;
            return false;
            return Held::AsBuilt;
            return Held::No;
            return Held::No;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(name.to_string());
            return Ok(text.to_string());
            return Ok(Vec::new());
            return self.cannot_be_read_back(|| why.to_string());
            return self.global(*one, from);
            return self.rw(Rw::Underscore);
            return Vec::new();
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            rows,
            Rw::Data => Telescope::Parameters,
            said: std::mem::take(&mut self.said),
            scope: Vec::new(),
            ScopedKind::Data(d) => {
            ScopedKind::Function { name, .. } if g.sealing.bundle => {
            ScopedKind::Function { name, ty, clauses } => {
            ScopedKind::Mutual(members) => members.first().unwrap_or(g),
            ScopedKind::Mutual(members) => {
            ScopedKind::Open {
            ScopedKind::Open { names, openee, .. } if names.is_empty() => {
            ScopedKind::Record(r) => &r.fields,
            ScopedKind::Record(r) => {
            ScopedKind::Ruleset { name, list } => {
            seen_by_other_groups: false,
            self.above.push(said);
            self.arrow();
            self.before_a_constructor = false;
            self.before_a_constructor = true;
            self.blank = !crate::fmt::together(before, sort);
            self.block(|pen| {
            self.blocks.truncate(keep);
            self.bound[gives_way as usize].primed |= !self.bound[gives_way as usize].fixed;
            self.bound[no as usize].at = Where::Mark(self.marks.len() as u32);
            self.bound[no as usize].fixed = true;
            self.bound[no as usize].primed = true;
            self.bound[no as usize].primed = true;
            self.bound[written as usize].early = Some(early);
            self.by_id.entry(id).or_default().push(no);
            self.by_name.get_mut(base).expect("it is in view").pop();
            self.cannot_be_read_back(|| A_HOLE_IN_A_USE.to_string());
            self.cannot_be_read_back(|| A_HOLE_IN_AN_OPEN.to_string());
            self.cannot_be_read_back(|| format!("it names `{shown}`, which no text can write"));
            self.cannot_be_read_back(|| hidden(&base));
            self.cannot_be_read_back(|| hidden(first));
            self.cannot_be_read_back(|| NO_SHARED_NAME.to_string());
            self.cannot_be_read_back(|| twice_in_one_telescope(&base));
            self.cannot_be_read_back(|| {
            self.closes();
            self.closes();
            self.constructors.insert(name.to_string());
            self.constructors.insert(name.to_string());
            self.ends = Some((self.ends.map_or(sort, |(first, _)| first), sort));
            self.enter(Some(id), no);
            self.enter_all(bound);
            self.gave_out = if self.depth >= MOST_DEEP {
            self.given.retain(|it| it.1 <= keep);
            self.goes_back_to(before);
            self.is_bare_though_built_apart(all);
            self.items(&Vec::from_iter(levels), |pen, l| {
            self.label(tok, false, Stands::Label);
            self.lacks_under(&said, &line);
            self.last = None;
            self.last = Some(DeclSort::Import);
            self.last = Some(DeclSort::Import);
            self.last = Some(DeclSort::Other);
            self.last = Some(DeclSort::Other);
            self.leaves_all_but(keep);
            self.left_out("the `mod … where` line", &why);
            self.left_out("the header", &why);
            self.left_out("the header", &why);
            self.left_out_under(Some(&blocks), &name, &why);
            self.left_out_under(Some(&blocks), &name, why);
            self.levels.push(no);
            self.levels[first_level..].to_vec(),
            self.line(DeclSort::Line);
            self.next_kind = Some(antt_ide::TokenKind::Projection);
            self.opened.retain(|o| o.depth <= keep);
            self.opens(TokKind::LBrace, Some(Sep::Comma), false);
            self.opens(TokKind::LParen, None, false);
            self.opens(TokKind::LParen, None, false);
            self.operators.insert(g, (name.into(), fixity));
            self.out.incomplete |= matches!(how, How::Refused(_));
            self.out.text.insert_str(text, &above);
            self.out.text.push('\n');
            self.p.constructors.contains(&**base) || self.by_name.get(base).is_some_and(declared);
            self.p.declared.insert(name.to_string());
            self.p.last = None;
            self.p.last = None;
            self.p.matches(name, (self.rows.row)(id).pattern);
            self.p.noted.alone_in_sections.insert((*g, filled));
            self.p.noted.looked_up.insert(*g);
            self.p.noted.operators.insert(*g);
            self.p.noted.own.insert(name.to_string());
            self.p.noted.own.insert(opened.name.to_string());
            self.p.noted.shut.insert(g);
            self.p.noted.whole.insert(g);
            self.p.noted.written.insert(b.base.to_string());
            self.p.opened.push(opened);
            self.p.out.places.push(Place {
            self.p.out.text.push('\n');
            self.p.says(&said);
            self.p.taken.insert(opened.name.to_string());
            self.parenthesized(bound.is_some() && toks.len() > 1, |pen| {
            self.parts.push(Part::Said(std::mem::take(&mut self.said)));
            self.push(TokKind::VSep, Text::Fixed(""));
            self.push(TokKind::VSep, Text::Fixed(""));
            self.rows.tk.span(tok),
            self.rw(Rw::Abbreviation);
            self.rw(Rw::Axiom);
            self.rw(Rw::Colon);
            self.rw(Rw::Eq);
            self.rw(Rw::Pub);
            self.rw(Rw::Rest);
            self.rw(Rw::Underscore);
            self.rw(Rw::Unfoldable);
            self.rw(Rw::Unfolding);
            self.rw(Rw::Where);
            self.said.clear();
            self.says(line);
            self.shared_and_noted(applied);
            self.spelled.extend(parts_of(&b.base).map(str::to_string));
            self.spelled.extend(parts_of(&name).map(str::to_string));
            self.spelled.insert(b.base.to_string());
            self.spelled.insert(name.clone());
            self.src = tk.src().to_string();
            self.stands_in_the_way(&earlier, None);
            self.stands_in_the_way(&left, own);
            self.tm(ast, *a, Want::Atom, false);
            self.tm(ast, *a, Want::Atom, false);
            self.tm(ast, ty, Want::Any, true);
            self.word(TokKind::Name, Text::Fixed("pattern"));
            self.writes_what_waits(&blocks);
            shared == name && all.contains(&a) && all.contains(&b)
            skip: 0,
            Some(&no) => self.binds(no, tok),
            Some((_, g)) => Some((Head::global(*g), Vec::new())),
            Some((before, items)) if *before == from => items.push(g),
            Some((by, value)) => pen.applied_line(g, by, value),
            Some((first.2, !first.1.is_empty()))
            Some((from, items)) if items.contains(&g) => {
            Some((name, _)) if filled == args.len() && parts_of(&name).any(|p| p == "←") => {
            Some((name, _)) if filled == args.len() && parts_of(&name).any(|p| self.p.names(p)) => {
            Some((name, o)) if filled == args.len() => OpShape::Infix(name, o),
            Some((name, o)) if filled > 0 => {
            Some(_) => bare_ways.iter().any(|way| *way.text(&row.whole) == *s),
            Some(_) => self.shared.push((w.item, name.to_string())),
            Some(_) if filled == args.len() && self.is_meant_whole(ast, t) => OpShape::Prefix,
            Some(_) if filled == args.len() && self.p.prefix_alone => OpShape::Prefix,
            Some(labels) => self.record_pat(labels, parts, binds),
            Some(match (!serves).then(own).flatten() {
            Some(no) => {
            Some(shared) => self.free_beside_its_fellows(word, name, shared, w.item),
            Some(Spelling::Through(path)) => self.p.home.mounts.written(path),
            Some(Step::Terms(by)) => self.given.iter().any(|it| it.0.0 == *by),
            Some(whole) => format!("{BEHIND_PACKAGE}{}", crate::names::written(whole)),
            sorts: vec![None],
            spelled: TextSet::default(),
            Spelling::Behind(_, from) => *from,
            Spelling::Whole => first_name(&row.whole).len() as u32 + 1,
            spellings.push(name.into());
            src.push(' ');
            stands,
            stands: row.map_or(Stands::Label, |id| self.item(id)),
            stands: Stands::Global(Arc::clone(&w.place)),
            stands: Stands::Module((*module).into()),
            start + m.skip..start + (word.end - word.start)
            t = *by;
            t = *by;
            t = *by;
            Text::Own(text.into()),
            Tm::App(..) => Rank::Spine,
            Tm::App(..) => self.spine(ast, t, ends),
            Tm::App(..) if self.statement(ast, t).is_some() => Rank::Tail,
            Tm::App(..) if self.statement(ast, t).is_some() => self.do_block(ast, t),
            Tm::App(f, Arg::Levels(_)) => matches!(g.ast.get(*f), Tm::App(..)),
            Tm::Back(e) => {
            Tm::Brought { .. } => unreachable!("followed above"),
            Tm::Brought { by, .. } => self.tm(ast, *by, Want::Any, ends),
            Tm::Coe {
            Tm::Cof(c) => {
            Tm::Com {
            Tm::Dim(d) => self.dim(*d, from),
            Tm::Elim {
            Tm::Ext(dims, ty, faces) => {
            Tm::F => self.rw(Rw::F),
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Head(_)
            Tm::Head(_) => true,
            Tm::Head(h) => matches!(h, Head::Local(_) | Head::ProjOf { .. }),
            Tm::Head(h) => {
            Tm::Head(Head::Global(g, _)) => {
            Tm::I => self.rw(Rw::I),
            Tm::InS(e) => self.former(ast, "in_s", &[*e], from),
            Tm::Lam(..) | Tm::Let { .. } | Tm::Unfold(..) => Rank::Tail,
            Tm::Lam(binders, body) => {
            Tm::Let { pat, ty, val, body } => {
            Tm::Numeral(digits) => {
            Tm::OpApp { .. } => self.op_app(ast, t, ends),
            Tm::OpApp { args, .. } => match self.op_shape(ast, t, false) {
            Tm::OutS(e) => self.former(ast, "out_s", &[*e], from),
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
            Tm::PatVar(_) | Tm::PatAnon(_) | Tm::PatHyp(..) | Tm::PatTuple(_) | Tm::PatNest(_) => {
            Tm::Pi(..) | Tm::Ext(..) => Rank::Arrow,
            Tm::Pi(binders, cod) => {
            Tm::Prf(c) => {
            Tm::Proj(..) | Tm::ProjN(..) => self.projections(ast, t),
            Tm::Proj(of, field) => self.opened_as(ast, *of, *field).is_some(),
            Tm::Proj(of, field) if self.opened_at(ast, *of, *field).is_some() => {
            Tm::RecordLit(fields) | Tm::RecordUpdate(_, fields) => {
            Tm::RecTy(fields, _) if fields.is_empty() && !std::mem::take(&mut self.a_type) => {
            Tm::RecTy(fields, labels) => {
            Tm::Refused(_) => {
            Tm::Sub(..)
            Tm::Sub(ty, faces) => {
            Tm::Sys(_) => Rank::Alone,
            Tm::Sys(faces) => self.faces(ast, faces),
            Tm::Tactic {
            Tm::Tactic {
            Tm::Tactic { .. } | Tm::V(_) | Tm::Vin(_) | Tm::Vproj(_) | Tm::InS(_) | Tm::OutS(_) => {
            Tm::Text(quoted) => self.word(TokKind::Text, Text::Own((**quoted).into())),
            Tm::Times(_) => Rank::Times,
            Tm::Times(components) => {
            Tm::Tuple(es) => {
            Tm::Type(l) => {
            Tm::Unfold(unfolding, body) => {
            Tm::V(parts) => self.former(ast, "V", parts, from),
            Tm::Vin(parts) => self.former(ast, "vin", parts, from),
            Tm::Vproj(parts) => self.former(ast, "vproj", parts, from),
            todo.extend(g.below());
            todo.extend(g.below_mut().map(|below| (below, bounds.clone())));
            tok: n.name,
            TokKind::HoleOpen => "{!",
            TokKind::HoleOpen => (TokKind::HoleClose, "!}"),
            TokKind::LBrace => "{",
            TokKind::LBrace => (TokKind::RBrace, "}"),
            TokKind::LInstance => "⦃",
            TokKind::LInstance => (TokKind::RInstance, "⦄"),
            TokKind::LParen => "(",
            TokKind::LParen => (TokKind::RParen, ")"),
            toks.toks.push(Token {
            toks: std::mem::take(&mut self.ann),
            true => (TokKind::ProjName, format!(".{name}")),
            true => at.text(self.rows.tk.src()),
            true => crate::names::label(self.label_text(tok)),
            true => DeclSort::Import,
            true => format!("{BEHIND_PACKAGE}{whole}"),
            true => match Name::atom(name) {
            true => match Name::of_canonical(name) {
            true => self.lacks_under(&said, &line),
            true => Text::Own(self.rows.tk.text(tok).into()),
            true => TokKind::QName,
            true => TokKind::QName,
            true => TokKind::QName,
            true => Vec::new(),
            true if whole => format!("{BEHIND_PACKAGE}{text}"),
            TuplePat::Name(t) | TuplePat::Anon(t) => binds.extend(self.pattern_binder(*t)),
            TuplePat::Record(labels, ps) => self.record_pat(labels, ps, binds),
            TuplePat::Tuple(ps) => self.tuple_pats(ps, binds),
            unreachable!("a statement's head")
            unreachable!("asked of an operator's application");
            unreachable!("asked of an operator's application");
            unreadable: None,
            variables
            waits = !bare;
            what,
            Where::Mark(mark) => Some(id_of[mark as usize]),
            Where::Nowhere => None,
            Where::Place(at) => Some(at),
            while b.primed
            while let Some(g) = todo.pop() {
            while let Tm::App(f, _) = g.ast.get(value) {
            word,
            words: Vec::new(),
            {
            {
            {
            | Head::Derived(_)
            | Head::FromOutside(_) => return None,
            | Head::Opened { .. }
            | Head::Placeholder
            | Tm::Back(_) => Rank::Items,
            | Tm::Coe { .. }
            | Tm::Cof(_) => Rank::Atom,
            | Tm::Com { .. }
            | Tm::Dim(_)
            | Tm::Elim { .. }
            | Tm::F
            | Tm::Hcom { .. }
            | Tm::I
            | Tm::Numeral(_)
            | Tm::Prf(_)
            | Tm::Proj(..)
            | Tm::ProjN(..)
            | Tm::RecordLit(_)
            | Tm::RecordUpdate(..)
            | Tm::RecTy(..)
            | Tm::Refused(_)
            | Tm::Text(_)
            | Tm::Tuple(_)
            | Tm::Type(_)
            |(_, items): &(Source, Vec<GlobalId>)| !candidates.iter().any(|c| items.contains(c));
            || !self.unhide(first_name(&text), None).is_empty()
            || (an_operator
            || self.a_row_hides(&text, g);
            || self.found(library).is_some()
            || self.p.declared_by_some_group.contains(library)
            || self.p.modules.contains(library)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => self.open_line(ast, *openee, names, *defines),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } else if self.words.len() > MOST_WORDS {
            } else {
            })
            })
            })
            }),
            }),
            }),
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
            },
            },
            },
            },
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
        !(self.header.taken)(name) && !self.chosen.contains(name)
        !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE);
        "`{name}` is hidden in it by a nearer `{name}` that cannot be respelled, and the surface language has no way yet to say which is meant"
        "`{}` reads back as another kernel item than was built (no verdict changes): this print writes {}, and a record's item holds its parameters' names, those of the `mod _` blocks around it too. To keep the item, rename them where they are built.",
        "both it and a `mod _` block around it have an implicit parameter `{name}`: rename one where it is built. (Text finds an implicit parameter by its name, so the print can rename neither, and no text has both.)"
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
        &self.noted
        (
        (!(self.header.taken)(word) || stated_for_a_fellow)
        (!passes.is_empty()).then_some(())?;
        (0..alike.len())
        (0..alike.len()).min_by_key(rank).map(|k| alike[k])
        (at, from, stands, kind) == (&other.at, &other.from, &other.stands, &other.kind)
        (b.fixed, b.declared, b.joins, b.layer) = (!b.generated, Some(id), joins, layer);
        (b.label, b.primed) = (label, primed);
        (binders, levels): (&[Binder], &[TokIx]),
        (brought.chain(behind).map(|text| (text, false)))
        (c.where_.iter()).for_each(|w| self.declare_all(w, Layer::Block));
        (constructors.iter()).any(|c| self.p.declared_in.get(c).is_some_and(open))
        (fits && !hidden).then(|| {
        (head, mut labels): (Head, Vec<String>),
        (minted, fields): (&[(TokIx, GlobalId)], &[FieldOpened]),
        (minted, fields): (&[(TokIx, GlobalId)], Option<FieldsOpened>),
        (name, refused, said): (&str, &[String], &[String]),
        (out, self.blocks.len(), self.last, self.waiting.clone())
        (pen.above, pen.does_not_read_back) = (above, matches!(how, How::Refused(_)));
        (public, kw): (bool, Rw),
        (row, fixity): (Option<GlobalId>, Option<Fixity>),
        (row.clone(), name.map(|name| format!("{name}.{}", row.rest)))
        (row.own)
        (self
        (self.applied.way(g, passes)).filter(|_| in_force)
        (self.blocks.iter().zip(under))
        (self.brought.get(name)).is_some_and(|(from, _)| *from != Source::Prelude)
        (self.brought.sorted())
        (self.children, self.uses) = (children.to_vec(), uses.to_vec());
        (self.given).extend(lists.map(|it| (it.0, self.blocks.len())));
        (self.groups().find_map(line), all)
        (self.last, self.header_goes_on) = (Some(DeclSort::Other), true);
        (self.last, self.waiting) = (last, waiting);
        (self.modules).extend(brought.map(|(leaf, _)| given_by(leaf)));
        (self.modules).extend(children.iter().map(|child| child.name.clone()));
        (self.nearer(name, None).iter()).any(|no| self.bound[*no as usize].fixed)
        (self.operators).extend(plain.filter(|it| *it.0 != *name).map(|it| (g, it)));
        (self.out.incomplete, self.header_goes_on) = (true, false);
        (self.p.noted.shared).insert((name.clone(), candidates.to_vec()));
        (self.p.noted.written).extend(self.spelled.sorted().cloned());
        (self.p.opened.iter())
        (self.words[first..].iter()).any(|w| matches!(w.kind, Hole | NamedHole | HoleOpen))
        (under, k, from): (&Scoped, usize, usize),
        (what, why): (&str, &str),
        )
        );
        );
        );
        );
        *self = Printing {
        + at_an_end(name.ends_with(antt_text::atoms::HOLE), filled.last());
        .collect()
        .next()
        .split(" (written out as bytes")
        .unwrap_or(refusal);
        // (a `mutual` block's wrapper lists no blocks: its members do, all the same ones)
        // (A block looks the two names up where it stands: no binder of a statement of its own is found. So a statement whose head is such a binder is none of this
        // (a field is a variable of its record's body, and outside it no bare name)
        // (a further walk may mend it; if none does, the surface has no way yet to say which of the names alike is meant)
        // (a generated binder hides nothing, since it is respelled; unless it cannot be)
        // (a host gives them in whatever order it has them)
        // (a leaf comes to a constructor or a field by a row of its own, and not through its type)
        // (a line brings a bare name)
        // (a line that opens a term stands behind the function that holds the term, and is written in its place, with its names' fixities)
        // (a line that waits is not overtaken)
        // (a name of the list itself, or the names that follow one another in one group, under the whole path of that group)
        // (a name that is to mean the item alone is free of its fellows too)
        // (a name that the prelude or a line brings for each of them)
        // (a nearer name is spelled like it, or one in view like a part of it)
        // (a reader holds the fixities of one name against one another only where the name has an open end)
        // (a shortcut other than the line's own is nothing that a text can say)
        // (A λ over the open places is no section: antt elaborates the two differently. The walk goes on over what is filled, for what it notes. In the first walk the
        // (an earlier layer first; within a layer, what came into view last)
        // (As for one item: the first text that no name hides which cannot give way, else a whole path behind `package.`. A line's name for a module comes before its name for an item.)
        // (Asked of a bare name, this lets it pass as a path's first name. Not if it is itself a way to `g`: bare, it means what was brought.)
        // (behind a path, or a name that a module has too, the dot would lead on into a module)
        // (by another name that means it alone, if it has one, where its name is one that constructors share, or has no form for this application)
        // (from a value that the line defines, a use projects by that definition's id)
        // (if the group is left out, the headers that were opened for its sake are taken back)
        // (in operator form the name is not written, and a stated line may bring it for one of them alone)
        // (its parts are written as they are: so a name in view keeps its spelling from here on)
        // (Leaves that follow one another, bear the same marks and bring names from behind one path share a line, `from a.b use c, d`. Their order stays.)
        // (no blank line stands between a block's header and its first line)
        // (no block is open while the line's own header is written, if it is written as a block)
        // (no name serves them all, and the one that is written means something else here)
        // (no text binds a name twice in one list: one of the two is respelled, the later one unless it cannot be)
        // (no text declares a name that an `open` line has brought into the block, or that a parameter of a block around it has, whether or not anything
        // (no text may bind a part of an operator in scope, or the name of a level parameter in scope)
        // (No way is free: the best one is cleared, if it can be. An own item is not written whole here: inside its `module _` blocks that would mean it at
        // (one table, over one text, for every group of an entry)
        // (respelled, it is no part any more)
        // (the `module` line stands for it, and is written already)
        // (the block's fixity lines are in force in the body too)
        // (the block's other `open` lines are left out: each use of what they bring is a projection in the tree)
        // (the body sees every function of the block, which is written after it; each of those sees itself and the ones before it)
        // (the closer is written in when it is there)
        // (the kernel's item for a record holds its parameters' names, so one that is respelled makes another item, which no reader of the text sees)
        // (the lines above the group are written when it is known that the group is: [`Pen::finish`])
        // (the parser needs an argument, and reads levels alone as a line that gives no terms)
        // (The parser refuses a hole's token there, and with it the whole text: `parse.rs`, `open_decl`. A front end may build one: it is a hole in a body.)
        // (The print is written from the tree alone. Whoever comes from an author's file looks for the author's words.)
        // (Two data types of the module may share a constructor's name. Bare, it means them all: one that is meant alone is written behind its type. So is one whose name is
        // (under its own name, which is the one that the block looks up, whatever the row is called by which a line comes to it)
        // (what a further walk goes by is noted of a group that is left out too)
        // (what an earlier group's walk wrote is here under the spelling that it got there)
        // (what has been brought already is not brought again: with its fellows, or for a `do` block; but for a section of one of the fellows alone, which wants a name that means that one)
        // (what hides it cannot be respelled: then it is, if it can be; but a record's parameter, whose name the kernel's item holds, waits for a further walk that can)
        // (what is no atom gets no line, and the module's items stay whole)
        // (what is said of the print's own lines ends here, if stated ones follow)
        // (what is unfolded is the item, whatever its name passes: so such a name serves where no path leads)
        // (what it binds is no part of a list of binders that it stands in)
        // (what was a statement of a `do` block, and cannot be written as one for want of the bare name: a line of the print's own may bring that)
        // (where a further walk respells the block's parameter, this walk goes on, for what it notes)
        // (where no blank line stands between what came last and the group, none stands above the group's `--` lines: `antt fmt` keeps none there)
        // (Where no path leads to the item's module: through one that passes the item on, as in a goal. The search is spared while a line may still be chosen for the item.)
        // `path`, which is the leaf's whole path or what is left of it in a list, and the leaf's `as` name
        // A line that is given as data begins at the libraries. A reader of the text looks for its first name in the module's own scope first: so the path
        // And where it means the type that `g` stands behind, `use Prim.{Dec as yes}`: [`Pen::a_row_hides`] lets that pass, for the first name of a path behind the type.
        // block's: it begins a block of its own, as the last statement of this one.)
        // brought nothing, which the header refused or did not come to: what a host states there may be no name at all, and is to cost no other leaf its reading.
        // hidden by a name that cannot be respelled, such as a constructor of the type that is being declared.)
        // mentions that one: it gives way. An implicit parameter cannot: there the reader's refusal stands above the group)
        // operator may only lack the line that will bring it; and a header that fails there would cost the notes of every group under it.)
        // other arguments. For an item of the prelude's nothing is cleared, since `package.Prim.x` is always free: a given name stays.)
        // stands behind `package.` where a child, a name that another line gives or a declaration of the module is spelled like that name.
        // the places, by where they begin, the wider first
        // the words as a text, one space apart, and as that text's tokens
        // TODO: write what [`Ast::write_out_what_names_pass`] leaves
        // unfold that the prelude brings: a reader unfolds by a bare name only what a line of the header or the module itself gives the right to (`scope/blocks.rs`, `unfolded`).
        // What a leaf's last name stands behind, if the leaf can share a line. One with an `as` name has a line of its own. So has one that
        // Where a bare name for `g` cannot stand though it means `g`. A tactic's name that is a part of an operator in scope: in parentheses it takes no list and no option. A name to
        /// another that was not admitted
        /// of an `open` line, the fields that the session found for its names
        /// the host's comment on it, line by line ([`Kept::says`])
        /// the ids that the session gave its names
        /// those of its declarations that antt refused as they were built, by their names in the module's report: each was rejected, or was skipped for the sake of
        /// what the session calls it
        0..=2 => format!("{name}{}", "'".repeat(k)),
        2 * (self.blocks.len() - usize::from(the_line))
        _ => of.whole,
        a != b && self.header.shared.iter().any(both)
        applied: Default::default(),
        args: &[Option<TmRef>],
        as_a_line: bool,
        assoc: Assoc::Right,
        ast: &'x Ast,
        ast: &Ast,
        ast: &Ast,
        ast: &Ast,
        ast: &Ast,
        ast: &Ast,
        ast: &Ast,
        at: Span::default(),
        b.primed = b.generated && (b.primed || taken);
        behind.extend((!bare && w.named).then_some(w));
        best.map_or_else(|| self.own_name(first), |(text, _)| text)
        best.unwrap_or_else(|sort| {
        binds: &mut Vec<(BinderId, u32)>,
        bound
        c.bring(w, own, None);
        c.lines.push(Line {
        children.sort_by(|a, b| a.name.cmp(&b.name));
        children: &[crate::session::Child],
        children: &[crate::session::Child],
        chosen: TextSet::default(),
        cleared: bool,
        crate::names::shown(name),
        defines: Option<TokIx>,
        else {
        else {
        false => primed_at(name, k),
        false => TokKind::LBrace,
        fields: Option<FieldsOpened>,
        first: Option<(&Scoped, &[(TokIx, GlobalId)])>,
        fixity: Option<Fixity>,
        fn behind(((leaf, brought), _): &(Leaf, bool)) -> Option<&str> {
        for (id, no) in binders {
        for (k, (.., nlevels)) in under.modules.iter().enumerate() {
        for (k, line) in lines.iter().enumerate() {
        for (k, mark) in order.iter().enumerate() {
        for (k, w) in self.words.iter().enumerate() {
        for (k, x) in all.iter().enumerate() {
        for (k, x) in all.iter().enumerate() {
        for (leaves, own) in [(stated, false), (own, true)] {
        for (mut opened, no) in std::mem::take(&mut self.opened) {
        for (no, b) in self.bound.iter().enumerate() {
        for (projection, anew) in chain.into_iter().rev().zip(anew) {
        for (tok, fixity) in &g.fixities {
        for (tok, fixity) in c.where_.iter().flat_map(|w| &w.fixities) {
        for (value, _, names, fixities) in (0..c.where_.len()).filter_map(of_a_term) {
        for _ in anew.iter().filter(|it| **it) {
        for a in atoms {
        for a in atoms {
        for at in of_an_author {
        for b in &self.bound {
        for b in &self.bound {
        for b in self.bound.iter().filter(|b| b.early.is_none() || b.label) {
        for block in &blocks {
        for child in children {
        for g in applied.iter().filter(|g| !self.p.operators.contains_key(g)) {
        for k in 0..pen.p.opened.len() {
        for line in &applied.giving {
        for line in leaves.chunk_by(together) {
        for mark in order {
        for name in (self.bound.iter().map(|b| &b.base)).chain(&spellings) {
        for part in &mut self.parts {
        for part in parts_of(&base) {
        for said in std::mem::take(&mut self.above) {
        for tok in g.declared_names() {
        for tok in toks {
        form: None,
        format!("`{built}` as `{written}`")
        found.then_some((statement, head))
        from: Source,
        g: &Scoped,
        g: GlobalId,
        given.collect()
        GlobalKind::Con { sort } => {
        group.close = TokIx(at);
        group: &Scoped,
        group: Box<Scoped>,
        header,
        Held::AsBuilt
        how: &How,
        if !above.is_empty() {
        if !g.sealing.opaque {
        if !g.sealing.unfolding.is_empty() {
        if !gives_way {
        if !of_an_author.is_empty() {
        if !open_ended || fellows.all(|other| other.fixity == w.fixity) {
        if !past.is_empty() && !self.bound[no as usize].fixed && !waits() {
        if !past.is_empty() {
        if !refused.is_empty() {
        if !self.above.contains(&said) {
        if !self.bound[no as usize].fixed {
        if !self.by_a_name(field) {
        if !self.of_the_open_blocks(all) {
        if !self.said.is_empty() {
        if !self.under_the_line[0].is_empty()
        if !self.unhide(first, None).is_empty() {
        if !the_files {
        if !words().all(free) {
        if (self.p.last).is_some_and(|before| crate::fmt::together(before, first)) {
        if *how == How::LeftOut {
        if alike.is_empty() {
        if applied.len() > 1 {
        if as_a_line {
        if binder == label && !self.p.respelled.contains(&early) {
        if dot {
        if found.len() < hiders.len() || matches!(own, Some(Early::Opened(_))) {
        if functions().next().is_some() {
        if g.ast.derives_nothing() {
        if g.sealing.axiom {
        if g.sealing.pattern {
        if g.sealing.unfoldable {
        if header.stated.iter().any(|(m, _)| m == module) {
        if hiders.is_empty() {
        if in_force(name, fixity) && !covered {
        if keep < self.blocks.len() {
        if kept.0 != here {
        if last.replace(DeclSort::Other).is_some() {
        if layer == Layer::Member && joins && b.fixed {
        if let ([g], true) = (applied, args.contains(&None)) {
        if let (OpShape::Infix(..) | OpShape::Section(..), Some(no)) =
        if let (OpShape::Section(..), Head::Con(all)) = (&shape, op)
        if let [one] = candidates {
        if let Err(why) = pen.finish() {
        if let Err(why) = pen.finish() {
        if let Err(why) = pen.finish() {
        if let Err(why) = written {
        if let GlobalKind::Con { sort } = row.kind
        if let How::Refused(refusal) = how {
        if let Mark::Binds(no) = what {
        if let Some(&(_, earlier)) = alike {
        if let Some((_, Head::Global(g, passes), name)) = self.was_a_statement(ast, t)
        if let Some((name, own)) = self.record.take() {
        if let Some(before) = last.replace(sort) {
        if let Some(block) = self.blocks.iter().find(gives) {
        if let Some(id) = id {
        if let Some(item) = g.ast.terms().find_map(lacks) {
        if let Some(mark) = self.marks.last_mut() {
        if let Some(name) = self.p.renamed.get(&g)
        if let Some(of_the_group) = self.p.spelled_by_group.last_mut() {
        if let Some(ty) = ty {
        if let Some(why) = self.gave_out.map(str::to_string).or(self.unreadable.take()) {
        if let Tm::OpApp { op, args, .. } = ast.get(t)
        if lists.is_some_and(|it| Some(it.0) == self.applied.parameters) {
        if marked {
        if matches!(kind, GlobalKind::Con { .. }) {
        if matches!(shape, OpShape::Unwritten) {
        if name.contains('@') {
        if name.is_empty() {
        if no_way {
        if of_a_pi && waits {
        if own.is_empty() {
        if passes.is_some_and(Passes::is_same) {
        if past > 0
        if public {
        if self
        if self.a_hole_since(first) {
        if self.a_hole_since(first) {
        if self.gave_out.is_none() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.header_goes_on {
        if self.header_goes_on {
        if self.p.brought.contains_key(library)
        if self.rows.tk.tokens().kind(tok) == TokKind::Rw(Rw::Underscore) {
        if self.sorts.len() == 1 {
        if self.src.len() != tk.src().len() {
        if texts.is_empty() && self.p.brought.get(&best).is_some_and(others) {
        if toks.is_empty() {
        if w.behind_its_type || w.instance {
        if whole
        if whole && self.is_shut(&row, &Spelling::Whole) {
        if wrapped {
        if wrapped {
        if written_out {
        in_scope: &dyn Fn(usize) -> bool,
        inside(self);
        inside(self);
        inside(self);
        inside(self);
        is_apart_from_its_blocks((ast, &kept.1), t, self.rows.tk.tokens().minted)
        item: GlobalId,
        its.find_map(|it| Some(self.way(g, &it.1)?.0))
        k => format!("{name}'{k}"),
        kind: GlobalKind,
        labels.extend(n.under.iter().map(|f| self.label_text(*f).to_string()));
        labels: Option<&Labels>,
        left
        left.retain(|nearer| {
        let (_, fixity) = self.operators.get(&g)?;
        let (ast, in_view, in_scope) = (&g.ast, self.scope.len(), self.levels.len());
        let (at, _, takes, _) = self.lists().find(|(_, g, def, value)| {
        let (base, generated) = match self.rows.tk.origin(tok) {
        let (built, written) = (crate::names::shown(built), crate::names::shown(written));
        let (first, others) = named.split_first().expect("the session's check found one");
        let (first_level, first) = (self.levels.len(), self.scope.len());
        let (from, in_view) = (ast.span(t), self.scope.len());
        let (head, labels) = self.projected_from(ast, of, most)?;
        let (id, binders, nlevels) = &under.modules[k];
        let (id, no) = self.binder(tok, false)?;
        let (kind, text) = match dot {
        let (kind, text) = match self.words[open].kind {
        let (levels, bound) = pen.block_header(&under.ast, (binders, levels), as_a_line);
        let (mut head, mut items) = (t, Vec::new());
        let (mut k, mut waits) = (0, false);
        let (mut kept, here) = (self.marks_of.borrow_mut(), std::ptr::from_ref(ast).addr());
        let (mut of, mut chain) = (t, Vec::new());
        let (mut src, mut toks) = (String::new(), Tokens::default());
        let (mut wanted, mut todo) = (Vec::new(), Vec::from_iter(self.groups()));
        let (mut way, past) = self.p.home.written_where(&row.whole, row.own, &hidden);
        let (name, fixity, own) = match op {
        let (shut, open): (Vec<_>, Vec<_>) = (self.p.home.ways_to(&row.whole, row.own).into_iter())
        let (statement, head, name) = self.was_a_statement(ast, t)?;
        let (tk, no_name) = (self.toks(), |_| Arc::from(""));
        let (Tm::Head(head), at) = (ast.get(*h), ast.span(*h)) else {
        let (Tm::Head(Head::Con(all))
        let (toks, opened) = (self.rows.tk.tokens(), self.p.opened.len());
        let (uses, own) = (here(uses, 0), here(own, 1));
        let (whole, mut path) = giving.module;
        let [stated, own] = self.under_the_line.clone();
        let a_field = |_: &str| matches!(row.kind, GlobalKind::Field { .. });
        let a_given_name_stays = of_the_prelude && in_view(&way.text(&row.whole)) > 0;
        let a_level = (self.levels.iter()).any(|l| *self.bound[*l as usize].base == *base);
        let a_module = |(leaf, brought): &&(&crate::session::entry::UseLine, Stands)| {
        let a_name = match ast.get(t) {
        let a_part = std::mem::take(&mut self.heads_a_term)
        let a_part = std::mem::take(&mut self.heads_a_term) && self.is_part(name);
        let a_tactic = matches!(row.kind, GlobalKind::Tactic(..));
        let about = self.next_is.take().or(self.node.map(|at| match at {
        let above = &self.spelled_by_group[begins..self.spelled_by_group.len() - 1];
        let again = self.p.respelled.contains(&Early::Parameter(id));
        let alike = list
        let alike = self.nearer(name, None);
        let alike: Vec<u32> = (self.scope[self.of_blocks.clone()].iter())
        let all = self.groups().all(|g| line(g).is_some());
        let alone = |one: GlobalId| {
        let an_operator = !w.rest.contains('.') && in_force(&w.rest, w.fixity);
        let anew: Vec<bool> = (chain.iter().rev())
        let ann = Ann {
        let applied = &self.applied;
        let applied: &[GlobalId] = match op {
        let around = self.rows.around.filter(|_| asks);
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        let as_a_line = self.applied.as_a_line.is_some();
        let as_a_line = the_line && self.applied.as_a_line.is_some();
        let asks = whole && row.own.is_some() && (self.p.further || !no_way);
        let at = g.ast.span(value);
        let at = self.push(kind, Text::Fixed(text));
        let at = self.push(kind, Text::Fixed(text));
        let at = |k: usize| parts.get(k).copied().unwrap_or_else(|| ast.span(t));
        let b = &mut self.bound[no as usize];
        let b = &mut self.bound[no as usize];
        let bare = c.texts.iter().any(|(g, _)| *g == w.item)
        let bare = match (want, self.rank(ast, t)) {
        let bare_ways: Vec<Spelling> = match row.kind {
        let base = &*self.bound[no as usize].base;
        let base = &self.bound[no as usize].base;
        let base = Arc::clone(&self.bound[no as usize].base);
        let base = Arc::clone(&self.bound[no as usize].base);
        let base = Arc::clone(&self.bound[no as usize].base);
        let base = self.p.out.text.len() as u32;
        let before = self.stands_at();
        let begins = self.blocks.last().map_or(0, |block| block.begins);
        let behind = match row.kind {
        let behind = row.and_then(|(_, text)| text.clone());
        let below_it = self.is_under_the_line && !self.blocks.is_empty();
        let best = match row.kind {
        let best = self.shared_and_noted(candidates);
        let best = self.shared_texts(candidates).into_iter().next();
        let blank = if self.last.is_some() { "\n" } else { "" };
        let blocks = g.blocks();
        let blocks = std::mem::take(&mut pen.p.blocks);
        let both = |(shared, all): &&(String, Vec<GlobalId>)| {
        let bound = self.binder(dim, false);
        let bound = self.binder(tok, !written_out)?;
        let brought = (self.p.brought.sorted().filter(for_all)).map(|(name, _)| name.clone());
        let brought = uses.iter().chain(own).filter(a_module);
        let brought_for_a_fellow =
        let by_a_module = || {
        let cannot_stand = |s: &str| match self.p.brought.get(s) {
        let close = TokIx(at);
        let covered = from == Source::Prelude && self.declared_by_some_group.contains(name);
        let declared = |alike: &Vec<u32>| {
        let defined = defines.and_then(|d| self.minted.iter().find(|(t, _)| *t == d));
        let early = Early::Parameter(self.rows.tk.binder_id(binder));
        let early = Early::Parameter(self.rows.tk.binder_id(tok));
        let early = |no: &u32| self.bound[*no as usize].early;
        let entries: Vec<_> = names.chunk_by(in_one_group).collect();
        let field = self.label_text(field);
        let fields: &[(TokIx, TmRef)] = match &g.kind {
        let fields: Vec<_> = labels.iter().zip(ps).map(Some).chain(rest).collect();
        let filled = args.iter().filter(|a| a.is_some()).count();
        let first = first_name(name);
        let first = in_order(self.rows.row, candidates)[0].1;
        let first = pen.scope.len();
        let first = self.words.len();
        let first = self.words.len();
        let first_id = self.p.out.places.len();
        let fits = in_force(&name, fixity) && atoms::holes(&name) == args.len();
        let fits = |name: &str| in_force(name, *fixity) && has_a_form_for(name, filled);
        let fixed = label;
        let for_all = |(_, (_, items)): &(&String, &(Source, Vec<GlobalId>))| {
        let for_itself = !with_its_fellows && w.applied;
        let formless = |(known, _): &(Arc<str>, _)| !has_a_form_for(known, filled);
        let found = match (self.found(name), head) {
        let free = |(name, fixity): &(Arc<str>, Option<Fixity>)| (Arc::clone(name), *fixity, None);
        let free = |(text, whole): &&(String, bool)| {
        let free = |word: &str| match shared {
        let from = match way {
        let from = self.applied.ways.partition_point(|it| it.0 < g);
        let from = self.ways.partition_point(|it| it.0 < g);
        let functions = || {
        let given = self.lists().filter_map(|(_, g, def, mut value)| {
        let given_by = |leaf: &crate::session::entry::UseLine| {
        let gives = |it: &&Block| !(it.levels.is_empty() && it.binders.is_empty());
        let gives_way =
        let giving = self.p.applied.giving.iter().find(|it| it.by == by).cloned();
        let group = self.ann[open]
        let groups = self.parts.iter_mut().filter_map(|part| match part {
        let hidden =
        let hidden = !cleared
        let hidden = a_given_name_stays
        let hidden = |s: &str| {
        let hidden: Set<*const crate::session::entry::UseLine> = (uses.iter().chain(own))
        let hides = |b: &&u32| {
        let home = &self.p.home;
        let id = (self.minted.iter().find(|(t, _)| *t == tok)).map(|(_, g)| *g);
        let id = self.rows.tk.binder_id(tok);
        let in_force = match passes.steps().first() {
        let in_one_group = |a: &(usize, &OpenedName), b: &(usize, &OpenedName)| {
        let in_view = self.scope.len();
        let in_view = self.scope.len();
        let in_view = self.scope.len();
        let in_view = |s: &str| {
        let indent = self.p.margin();
        let is_shut = |s: &str| shut.iter().any(|way| *way.text(&row.whole) == *s);
        let its = (self.ways[from..].iter().take_while(|it| it.0 == g)).find(same)?;
        let joins = !matches!(g.kind, ScopedKind::Open { .. });
        let keep = keep.max(usize::from(self.applied.as_a_line.is_some()));
        let kept = |no: u32| {
        let kind = match name.contains('.') {
        let kind = match name.contains('.') {
        let kind = match path.contains('.') {
        let kind = u32::try_from(n).map_or(TokKind::BigNumeral, TokKind::Numeral);
        let kind_of_name = self.next_kind.take();
        let lacks = |t: &Tm| {
        let last = path.rsplit('.').next().unwrap_or(module);
        let last = self.leaf.path.rsplit('.').next().unwrap_or_default();
        let last = self.sorts.last_mut().expect("a block stands open");
        let last = self.sorts.last_mut().expect("a block stands open");
        let last = |path: &str| path.rsplit('.').next().unwrap_or_default().to_string();
        let leads_on = std::mem::take(&mut self.before_a_dot)
        let leaf = |pen: &mut Pen<'_>, path: &str, ((leaf, brought), _): &(Leaf, bool)| {
        let levels = &g.levels[outer.min(g.levels.len())..];
        let levels = &under.levels[from..from + *nlevels as usize];
        let library = first_name(&path);
        let line = format!("{margin}-- {said}");
        let line = format!("{what} is left out of this print (no verdict changes): {why}");
        let line = |g: &Scoped| {
        let list = self.scope.get(self.list_from..).unwrap_or(&[]);
        let list_around = std::mem::replace(&mut self.list_from, usize::MAX);
        let lists = match &g.kind {
        let margin = " ".repeat(self.margin());
        let meant = items.contains(&g) || behind.is_some_and(|owner| items.contains(&owner));
        let module = (self.header.path)(&w.module);
        let module = |upto: u32| &row.whole[..upto as usize - 1];
        let modules = applied.lines.iter().filter(|it| it.brings.is_none());
        let most = self.p.opened.iter().map(|o| o.labels.len()).max()?;
        let mut above = self.said.clone();
        let mut binds = Vec::new();
        let mut bound = Vec::new();
        let mut children: Vec<_> = children.iter().collect();
        let mut fellows = (wanted.iter()).filter(|other| c.fellows(name, other.item, w.item));
        let mut found: Vec<Early> = hiders.iter().filter_map(early).collect();
        let mut head = t;
        let mut here = |all: &[(&crate::session::entry::UseLine, Stands)], whose: usize| {
        let mut id_of = vec![PlaceId(0); self.marks.len()];
        let mut its = self.applied.ways[from..].iter().take_while(|it| it.0 == g);
        let mut k = 0;
        let mut labels = Vec::new();
        let mut left = self.nearer(name, behind);
        let mut order: Vec<usize> = (0..self.marks.len()).collect();
        let mut outer = 0;
        let mut past = match self.bound[no as usize].primed {
        let mut pen = Pen {
        let mut pen = Pen::new(self, rows, &[]);
        let mut pen = Pen::new(self, rows, &[]);
        let mut pen = Pen::new(self, rows, minted);
        let mut pen = Pen::new(self, rows, minted);
        let mut spellings = Vec::with_capacity(self.bound.len());
        let mut todo = Vec::from_iter(groups);
        let mut todo = Vec::from_iter(self.groups());
        let mut tried: TextMap<Arc<str>, u32> = TextMap::default();
        let mut word = antt_text::show::Chain::default();
        let name = format!("`{}`", crate::names::shown(name));
        let name = match (self.rows.row)(g).kind {
        let name = match (texts.iter().find(free), texts.iter().find(|it| it.1)) {
        let name = match dot || self.is_a_bare_number(tok) {
        let name = self.shared_name(candidates);
        let name = self.spelling(g);
        let name = Some(&names[&*row.module]).filter(|name| !name.is_empty());
        let named = in_order(self.rows.row, candidates);
        let named = self.new_bound("T".into(), false, true, Where::Nowhere);
        let names: Vec<_> = names.iter().enumerate().collect();
        let new = std::mem::take(&mut self.fixity_lines_of_this_group);
        let no = self.bound(binder, false);
        let no = self.bound(tok, false);
        let no = self.bound(tok, label);
        let no = self.by_id.get(&id).and_then(|v| v.last().copied());
        let no = self.by_tok.get(&tok).copied();
        let no = self.new_bound(base.into(), fixed, generated, Where::Nowhere);
        let no_way = open.is_empty();
        let node_around =
        let of = match kw {
        let of = |g: &Scoped| {
        let of_a_pi = of == Telescope::Pi;
        let of_a_term = |k: usize| match (&c.where_[k].kind, &c.where_.get(k + 1)?.kind) {
        let of_an_author = g.what_antt_read();
        let of_bound = |no: u32| {
        let of_the_module = |at: u32| row.whole[..at as usize] == *self.p.home.prefix;
        let of_the_prelude = row
        let Ok((text, at)) = crate::fmt::laid_out(&src, &toks, &ann, indent, self.rows.stack)
        let one = |pen: &mut Self, &(nth, n): &(usize, &OpenedName)| {
        let open = self.open.pop().expect("a bracket stands open") as usize;
        let open = |id: &ModuleId| self.p.blocks.iter().any(|it| it.id == *id);
        let open: Vec<ModuleId> = self.blocks.iter().map(|b| b.id).collect();
        let open_ended =
        let others =
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let others: Vec<_> = others.iter().map(texts).collect();
        let out = (self.out.text.len(), self.out.places.len());
        let out_of_stack = self.rows.stack.exhausted();
        let outside = self.bound.len() as u32;
        let own = &row.whole[row.own.unwrap_or(0) as usize..];
        let own = behind.and_then(|no| alike.iter().position(|b| *b == no));
        let own = crate::names::written(&atoms::canonical(own)).into_owned();
        let own = hidden.as_ref().and_then(early);
        let own = row.whole.starts_with(&*self.p.home.prefix);
        let own = self.own_name(g);
        let own = w.whole.rsplit('.').next().unwrap_or(&w.whole);
        let own = whole.rsplit('.').next().expect("a path has a name");
        let parts = self.parts.iter().enumerate();
        let path = (header.path)(module);
        let pen = self;
        let Place {
        let place_of = |b: &Bound| match b.at {
        let plain = self.operators.remove(&g);
        let primed = !fixed && (unbindable || again || struck);
        let primed = |k| with_its_parts_primed(&w.rest, k);
        let public = !g.private
        let range = |m: &Marked| {
        let rank = |k: &usize| (self.bound[alike[*k] as usize].layer, std::cmp::Reverse(*k));
        let rank = |k: usize| (self.bound[alike[k] as usize].layer, std::cmp::Reverse(k));
        let read_otherwise =
        let reads = match g.ast.get(value) {
        let rename = match *name != last {
        let rename = match Some(name) != w.rest.rsplit('.').next() {
        let respelled = (bound.iter())
        let rest = labels.rest.then_some(None);
        let row = (self.p.together.iter()).find(|(row, _)| row.all == candidates);
        let row = (self.rows.row)(g);
        let row = (self.rows.row)(g);
        let row = (self.rows.row)(g);
        let row = (self.rows.row)(g);
        let said = format!(
        let said = std::mem::take(&mut self.said);
        let said = std::mem::take(&mut self.said);
        let same = |it: &&Way| {
        let settled = pen.finish()?;
        let settled: Settled = (self.bound.iter().zip(&spellings))
        let several = |(_, items): &(Source, Vec<GlobalId>)| items.len() > 1;
        let shape = self.op_shape(ast, t, false);
        let shared =
        let shared = self.open_of(&blocks);
        let shared = |(name, _): &(Arc<str>, _)| self.brought.get(&**name).is_some_and(several);
        let shared = |text: &_| others.iter().all(|theirs| theirs.contains(text));
        let Some((first, last)) = self.ends else {
        let Some((from, items)) = self.p.brought.get(first_name(name)) else {
        let Some(alike) = self.by_name.get(name) else {
        let Some(giving) = giving.filter(|_| reads) else {
        let Some(name) = w.shared.as_deref().filter(|name| !name.contains('.')) else {
        let spellings = self.spellings();
        let stated_for_a_fellow = (self.header.shared.iter())
        let struck = generated
        let taken = self.p.taken.contains(base) || self.p.declared_by_some_group.contains(base);
        let taken = |pen: &Pen<'_>, name: &str| {
        let takes_nothing = self.names_what_unfolds || self.before_a_constructor;
        let text = match &through {
        let text = match kind {
        let text = match self.bound[no as usize].label && self.is_a_bare_number(tok) {
        let text = self.as_written(name);
        let text = self.as_written(path);
        let text = text.into_owned();
        let text = Text::Own(self.as_written(name).into());
        let texts = self.shared_texts(candidates);
        let texts = |(_, c): &(Arc<str>, GlobalId)| -> Vec<(String, bool)> {
        let the_line = *id == ModuleId::OF_THE_LINE;
        let the_line = self.applied.as_a_line.is_some() && !self.blocks.is_empty();
        let through = around.and_then(|it| it.way_to(&it.as_asked(&row.whole, a_field)));
        let tk = self.rows.tk;
        let Tm::App(f, Arg::Explicit(rest)) = ast.get(t) else {
        let Tm::App(h, Arg::Explicit(e)) = ast.get(*f) else {
        let Tm::Head(head) = ast.get(arrow) else {
        let Tm::OpApp { op, args, .. } = ast.get(t) else {
        let Tm::OpApp { op, parts, args } = ast.get(t) else {
        let to_the_row = row.and_then(|(row, _)| {
        let together = |a: &(Leaf, bool), b: &(Leaf, bool)| {
        let unbindable = a_level || self.is_part(base);
        let under = match &g.kind {
        let under = under.unwrap_or(&open);
        let value = match defined {
        let variables = self.scope[first..].iter();
        let waits = || {
        let what = match op {
        let what = self.looked_up_by_a_block(ast, head);
        let whole = (self.p.home.mounts.written(&(self.rows.row)(g).whole)).into_owned();
        let whole = home.mounts.written(home.prefix.trim_end_matches('.'));
        let whole = matches!(way, Spelling::ByName | Spelling::Whole);
        let whole = |path: &str| (self.p.home.mounts.written(path).into_owned(), true);
        let with_its_fellows = c.shared.iter().any(|(g, _)| *g == w.item);
        let without_the_block = self.scope.len();
        let word = self.push(kind, text);
        let words = || std::iter::once(name).chain(parts_of(name));
        let written = match (self.applied.as_a_line, first) {
        let written_out = self.p.respelled.contains(&early);
        level: crate::fixity::TIMES_LEVEL,
        levels: &[TokIx],
        lines: Vec::new(),
        loop {
        loop {
        match &c.lhs {
        match &g.kind {
        match (self.host_text(at), ast.get(*rest)) {
        match *under == *open && self.waiting.is_empty() {
        match ast.get(t) {
        match ast.get(t) {
        match ast.get(t) {
        match at.holds_in(self.rows.tk.src()) {
        match c {
        match con {
        match d {
        match giving.gives {
        match h {
        match hidden {
        match l {
        match labels {
        match lists {
        match name.strip_prefix(BEHIND_PACKAGE) {
        match op {
        match p {
        match p {
        match p {
        match pat {
        match said {
        match self.brought.get_mut(name) {
        match self.by_tok.get(&tok) {
        match self.in_view(ast, head) {
        match self.operator(ast, op, args, cleared) {
        match shape {
        match shared {
        matches!(self.rows.tk.origin(x), Origin::Generated { by, .. } if crate::scope::nested_action_of(by).is_some())
        matches!(self.rows.tk.tokens().kind(tok), TokKind::Numeral(_))
        minted: &[(TokIx, GlobalId)],
        minted: Vec<(TokIx, GlobalId)>,
        n: &OpenedName,
        name
        name.starts_with(antt_text::atoms::HOLE) || name.ends_with(antt_text::atoms::HOLE);
        name: &str,
        name: &str,
        name: String,
        name: String,
        name: TokIx,
        names.entry(module).or_default();
        names.insert(module, given.to_string());
        names: &[OpenedName],
        names: &[OpenedName],
        no
        None => giving_way(name, k),
        None => one_line,
        Ok(())
        Ok(match hidden {
        Ok(settled)
        one: impl Fn(&mut Self, &(usize, &OpenedName)) + Copy,
        one_of(self.rows.row, candidates)
        op: &Head,
        Opened {
        openee: TmRef,
        order.sort_by_key(|k| {
        own: &[(&crate::session::entry::UseLine, Stands)],
        own: &dyn Fn(GlobalId, &Passes) -> Option<usize>,
        params: &[Binder],
        parts.filter_map(|(k, part)| match part {
        parts: &[TuplePat],
        pat: &LetPat,
        path,
        pats.iter().for_each(|p| self.arg_pat(p, &mut binds));
        pattern: &dyn Fn(GlobalId) -> bool,
        pen
        pen.fields = fields;
        pen.leaves(&own);
        pen.leaves(&uses);
        pen.of_blocks = first..pen.scope.len();
        pen.p.blocks = blocks;
        pen.push(TokKind::VOpen, Text::Fixed(""));
        Piece::Atom(atom) => format!("{atom}{prime}"),
        Piece::Hole => atoms::HOLE.to_string(),
        public: false,
        refused: Vec<String>,
        refused: Vec<String>,
        rename,
        respelled.join(", ")
        return rounds;
        row.whole[row.own.unwrap_or(0) as usize..].to_string()
        rows: &Rows<'_>,
        rows: &Rows<'_>,
        rows: &Rows<'_>,
        rows: &Rows<'_>,
        said: &[String],
        said: Vec<String>,
        self.a_type = matches!(ast.get(t), Tm::RecTy(fields, _) if fields.is_empty());
        self.again_under_other_names = *how == How::Again;
        self.ann.last_mut().expect("just pushed").ends_a_head = true;
        self.ann.last_mut().expect("just pushed").glued = dot;
        self.ann.push(TokAnn {
        self.ann[at as usize].group = Some(GroupAnn { close, sep, spaced });
        self.ann[at as usize].spaced_closer = group.spaced;
        self.applied = applied.clone();
        self.arguments(&g.ast, value, false);
        self.arguments(ast, t, ends);
        self.begins_a_section(as_a_line);
        self.begins_an_import(matches!(giving.gives, Gives::Items(_)));
        self.binds(no, binder);
        self.binds(no, tok);
        self.block(|pen| {
        self.blocks.clear();
        self.blocks.clear();
        self.blocks.push(Block {
        self.blocks.truncate(open);
        self.bound.len() as u32 - 1
        self.bound.push(Bound {
        self.bound[bound.1 as usize].early = (!written_out).then_some(early);
        self.bound[no as usize].primed |= read_otherwise && !self.bound[no as usize].fixed;
        self.brings(Source::Line, name, g, kind, None);
        self.by_name.entry(base).or_default().push(no);
        self.by_tok.insert(tok, no);
        self.chosen.extend(words().map(str::to_string));
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.closes();
        self.comes_up();
        self.comes_up();
        self.comes_up();
        self.comes_up();
        self.comes_up();
        self.comes_up();
        self.comes_up();
        self.declared(name);
        self.declared_by_some_group.extend(names);
        self.depth += u32::from(self.gave_out.is_none());
        self.depth -= 1;
        self.does_not_read_back = true;
        self.each_name_has_its_line(g);
        self.each_name_has_its_line(g);
        self.ends();
        self.ends_the_head();
        self.ends_the_head();
        self.enter(None, named);
        self.enter(None, no);
        self.enter_all(bound);
        self.fixities.push((no, fixity));
        self.fixity_lines.extend(new);
        self.fixity_lines_of_this_group.clear();
        self.former_named(name, from);
        self.further = true;
        self.gave_out.is_some()
        self.given.retain(|it| it.1 <= open);
        self.global((self.rows.of_prim)(name), from);
        self.global(g, from);
        self.header_goes_on &= lists.is_some() && blocks.len() == 1;
        self.heads_a_term = matches!(
        self.heads_a_term = true;
        self.is_under_the_line = blocks.first() == Some(&ModuleId::OF_THE_LINE);
        self.items(&fields, |pen, field| {
        self.items(faces, |pen, f| {
        self.items(ps, |pen, p| pen.tuple_pat(p, binds));
        self.items(tubes, |pen, t| {
        self.labeled_parts(labels, ps, |pen, p| pen.tuple_pat(p, binds));
        self.lacks("the module stopped here, and this print with it: the module's report says why");
        self.lacks(&does_not_read_back(what, refusal));
        self.lacks(said);
        self.last = None;
        self.last = Some(DeclSort::Other);
        self.leaf.rename.as_ref().map_or(last, Name::canonical)
        self.leave(in_view);
        self.leave(in_view);
        self.leave(in_view);
        self.leave(in_view);
        self.leave(in_view);
        self.leave(without_the_block);
        self.leaves_all_but(0);
        self.leaves_all_but(shared);
        self.left_out_under(None, what, why);
        self.left_out_under(under, what, why);
        self.level_names(ast, levels);
        self.level_names(ast, levels);
        self.levels.truncate(in_scope);
        self.line(DeclSort::Def);
        self.line(DeclSort::Import);
        self.line(DeclSort::Import);
        self.line(DeclSort::Other);
        self.line(match as_a_line {
        self.line_begins = (self.out.text.len(), self.out.places.len());
        self.lines.push(Line {
        self.list_behind_use(&entries, |pen, entry| {
        self.list_from = around;
        self.list_from = around;
        self.list_from = around;
        self.list_from = list_around;
        self.list_of_an_open(names, one);
        self.local(id, from);
        self.makes_way_for_a_section(ast, t);
        self.marks.push(Marked {
        self.met.extend(last.written.sorted().cloned());
        self.name(
        self.name(kind, text, Mark::Is(brought.clone()), from);
        self.name(TokKind::Name, text, Mark::Binds(no), self.rows.tk.span(tok));
        self.name(TokKind::Name, Text::Fixed("←"), what, ast.span(arrow));
        self.name(TokKind::Name, Text::Of(named), Mark::Binds(named), from);
        self.name(TokKind::Name, Text::Of(no), Mark::Uses(no), from);
        self.name(TokKind::Name, Text::Own(text.into()), what, from);
        self.names(name)
        self.names_what_unfolds = false;
        self.names_what_unfolds = true;
        self.next_is = self.whole(ast, arrow);
        self.next_is = Some(About::Name(tok));
        self.next_kind = Some(antt_ide::TokenKind::OperatorPart);
        self.next_kind = Some(antt_ide::TokenKind::OperatorPart);
        self.node = node_around;
        self.number(0);
        self.number(fixity.level.into());
        self.of_opened.truncate(opened);
        self.one_list(|pen| pen.enter_all(binds));
        self.open.push(at);
        self.opened.retain(|o| o.depth <= open);
        self.opens(TokKind::LBrace, None, false);
        self.opens(TokKind::LBrace, Some(Sep::Semi), true);
        self.opens(TokKind::LBrace, Some(Sep::Semi), true);
        self.opens(TokKind::LParen, None, false);
        self.opens(TokKind::LParen, None, false);
        self.opens(TokKind::LParen, None, false);
        self.opens(TokKind::LParen, Some(Sep::Comma), false);
        self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
        self.opens(TokKind::Rw(Rw::LBrack), Some(Sep::Bar), true);
        self.operators.get(&g).is_some_and(formless)
        self.operators.get(&g).is_some_and(shared)
        self.operators.remove(&g);
        self.out
        self.out.places.truncate(places);
        self.out.text += &format!("{blank}{}\n", line.trim_end());
        self.out.text += THE_PRINTS_OWN;
        self.out.text.push('\n');
        self.out.text.truncate(text);
        self.p.last = Some(last);
        self.p.noted.in_the_way.extend(found);
        self.p.opened.truncate(opened);
        self.p.out.incomplete |= self.does_not_read_back;
        self.p.out.text += &text;
        self.p.parts.contains(name) || self.parts.get(name).is_some_and(|n| *n > 0)
        self.parenthesized(!bare, |pen| pen.form(ast, t, ends || !bare));
        self.parenthesized(a_part || leads_on, |pen| {
        self.parenthesized(a_part, |pen| {
        self.parts.extend(parts_of(name).map(str::to_string));
        self.parts.iter().filter_map(|part| match part {
        self.parts.push(Part::EndsEarly);
        self.parts.push(Part::Group {
        self.parts.push(Part::LeftOut(what, why, under, said));
        self.parts[..=at].rotate_right(1);
        self.path_of_a_line(&path, None);
        self.prefix_alone = *how == How::Prefix;
        self.push(kind, text);
        self.push(TokKind::Eof, Text::Fixed(""));
        self.push(TokKind::VClose, Text::Fixed(""));
        self.push(TokKind::VClose, Text::Fixed(""));
        self.push(TokKind::VOpen, Text::Fixed(""));
        self.renamed.insert(g, text.into());
        self.respelled.absorb_copies(early);
        self.rows.tk.text(tok).trim_start_matches('.')
        self.rows.tk.tokens().kind(field) != TokKind::ProjName
        self.rw(if of_items { Rw::From } else { Rw::Use });
        self.rw(kw);
        self.rw(kw);
        self.rw(match fixity.assoc {
        self.rw(Rw::Arrow);
        self.rw(Rw::As);
        self.rw(Rw::Colon);
        self.rw(Rw::Colon);
        self.rw(Rw::Colon);
        self.rw(Rw::Do);
        self.rw(Rw::Eq);
        self.rw(Rw::Eq);
        self.rw(Rw::Eq);
        self.rw(Rw::In);
        self.rw(Rw::Let);
        self.rw(Rw::Let);
        self.rw(Rw::Mod);
        self.rw(Rw::Open);
        self.rw(Rw::Record);
        self.rw(Rw::Record);
        self.rw(Rw::Type);
        self.rw(Rw::Use);
        self.rw(Rw::Where);
        self.said = said.to_vec();
        self.said = said.to_vec();
        self.said.clear();
        self.said.extend(words.lines().map(str::to_string));
        self.says(said);
        self.says_together(above);
        self.says_together(said);
        self.scope.push((id, no));
        self.seen_by_other_groups = false;
        self.seen_by_other_groups = false;
        self.seen_by_other_groups = true;
        self.seen_by_other_groups = true;
        self.sorts.pop();
        self.sorts.push(None);
        self.spares_parentheses = !matches!(how, How::Again | How::Prefix);
        self.spelled.insert(first.to_string());
        self.spelled.insert(first_name(&path).to_string());
        self.spelled.insert(first_name(name).to_string());
        self.spelled_by_group.push(Vec::new());
        self.stands_in_the_way(&alike, None);
        self.stands_in_the_way(&past, Some(no));
        self.struck.extend(struck.sorted().cloned());
        self.taken.contains(name) || self.parts.contains(name)
        self.taken.extend(modules.map(|it| it.name().to_string()));
        self.taken.insert(name.to_string());
        self.telescope(ast, binders, Telescope::Parameters);
        self.telescope(ast, params, of);
        self.tm(ast, c.body, Want::Any, true);
        self.tm(ast, e, Want::Any, true);
        self.tm(ast, head, Want::Head, false);
        self.tm(ast, of, Want::Projected, false);
        self.tm(ast, openee, Want::Sequence, false);
        self.tm(ast, t, want, ends);
        self.tm(ast, ty, Want::Any, true);
        self.tm(ast, ty, Want::Any, true);
        self.tm(ast, val, Want::Any, true);
        self.together = rows.to_vec();
        self.toks.catch_up(tk.tokens());
        self.under(dim, |pen| pen.tm(ast, line, Want::Any, true));
        self.unreadable.get_or_insert_with(why);
        self.uses(
        self.uses(named, from);
        self.uses(no.expect("the session's check found each use bound"), from);
        self.uses_as(no, from, Mark::Uses(no));
        self.word(kind, Text::Own(n.to_string().into()));
        self.word(kind, Text::Own(text.into()));
        self.word(TokKind::Dot, Text::Fixed("."));
        self.word(TokKind::Name, Text::Own(own.into()));
        self.word(TokKind::Rw(r), Text::Fixed(r.spelling()));
        self.words.len() as u32 - 1
        self.words.push(Word { kind, text });
        self.writes_what_waits(&[]);
        self.writes_what_waits(&[]);
        self.writes_what_waits(&[]);
        self.writes_what_waits(&[]);
        self.writes_what_waits(&blocks);
        self.writes_what_waits(&blocks);
        self.written(&name, Mark::Is(self.item(g)), from);
        self.written(&name, Mark::Is(self.item(g)), from);
        self.written(&name, Mark::Is(self.one_of(candidates)), from);
        shared || !(meant || by_a_module())
        shared: &str,
        shared: Vec::new(),
        so_named: &dyn Fn(GlobalId) -> bool,
        Some(&self.p.opened[self.opened_at(ast, of, field)?])
        Some((&its.2, its.3))
        Some((at, _)) => format!("{}…", &one_line[..at]),
        Some((id, no))
        Some((self.rows.tk.binder_id(tok), no))
        Some(_) => with_its_parts_primed(name, k),
        Some(About::Node(ast.tree(), ast.as_built(t)))
        Some(bound)
        Some(no)
        Some(takes)
        spellings
        Stands::Global(name_in_a_place(self.rows.row, g))
        std::iter::from_fn(|| todo.pop().inspect(|g| todo.extend(g.below())))
        std::mem::take(&mut self.spelled_by_group)
        t: TmRef,
        texts: Vec::new(),
        tk: Toks<'_>,
        todo.reverse();
        Toks::new(&self.src, &self.toks)
        true
        true => TokKind::LInstance,
        true => with_its_parts_primed(name, k),
        ty: Option<TmRef>,
        ty: TmRef,
        ty: TmRef,
        under: Option<&[ModuleId]>,
        under: Option<Vec<ModuleId>>,
        unfoldable: false,
        use crate::names::Origin;
        use crate::names::Origin;
        use crate::trees::lower::{MADE, is_apart_from_its_blocks};
        use TokKind::{Hole, HoleOpen, NamedHole};
        uses: &[(&crate::session::entry::UseLine, Stands)],
        uses: &[crate::session::entry::UseLine],
        val: TmRef,
        wanted
        what: String,
        while k < binders.len() {
        while k < binders.len() {
        while let Some((g, around)) = todo.pop() {
        while let Some((under, ..)) = self.waiting.first() {
        while let Some(g) = todo.pop() {
        while let Some(item) = items.pop() {
        while let Tm::App(f, _) = ast.get(head) {
        while let Tm::App(f, _) = ast.get(head) {
        while let Tm::Brought { by, .. } = ast.get(t) {
        while let Tm::Brought { by, .. } = ast.get(t) {
        while let Tm::Brought { by, .. } = ast.get(t) {
        while self.scope.len() > len {
        why: &'static str,
        word: &str,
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
        {
        | Tm::OpApp {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } else if let Some(passes) = passes {
        })
        })
        })
        })
        })
        }) = ast.get(t)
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
    "-- the `use` lines below are this print's own: the module states none of them";
    "a hole stands among the arguments that it gives to a module, and no text can write that";
    "a hole stands in the value that it opens, which a front end can build and no text can write";
    "a level in it is raised by more than a numeral of a text can say";
    "it gives arguments to a module, and this print cannot write them as a `use` line";
    #[cfg(test)]
    #[inline(never)]
    (0..).map(move |k| primed_at(name, k))
    (c.lines, (c.texts, together.collect()))
    (c.texts).extend(named.map(|w| (w.item, format!("{}.{}", names[&*w.module], w.rest))));
    )
    )
    )
    ) -> (Vec<u32>, Parameters) {
    ) -> bool {
    ) -> Held {
    ) -> Opened {
    ) -> Option<(Arc<str>, Operator)> {
    ) -> Option<(Statement<'x>, &'x Head, &'static str)> {
    ) -> Option<GlobalId> {
    ) -> Result<(), String> {
    ) -> Vec<(BinderId, u32)> {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    ) {
    // (A name that constructors share is brought for each of them; but an open-ended one not with two fixities, which no header may give such a name.)
    // (each module can take a spelling from all the others)
    // (then the operators: a module's name gives way to a part of one)
    // (what a `do` block looks up: the block writes no name that could be qualified)
    // (what stands in parentheses there are numbers for whoever looks into it, which hang on the session's ids)
    // ---- binders and patterns
    // ---- declarations
    // ---- levels, dimensions, cofibrations
    // ---- names
    // ---- operators
    // ---- terms
    // ---- the end of a walk
    // ---- the names that `open` lines bring
    // ---- words, brackets, lines
    // each module's name in the print; an empty one is yet to be chosen
    /// ([`Noted::in_sections`]). To be called before [`Pen::rank`] is asked of `t`, whose answer this changes.
    /// ([`Noted`]), and the group is left out of the print.
    /// ([`Pen::makes_way_for_a_section`]). (A line can bring those of other modules.)
    /// [`Applied::ways`], where the line that gives it is in force.
    /// [`Ast::write_out_what_names_pass`], in each group, but for what has a way, and for what is marked `pattern`, whose calls are read by their text.
    /// [`crate::ast::over_bounds`] of what each name passes, by the bounds of its group.
    /// [`crate::scope::Scoper::read_once_with`]
    /// [`crate::scope::Scoper::with_homes`]
    /// [`crate::scope::Scoper::with_loaded`]
    /// [`crate::scope::Scoper::with_private_links`]
    /// [`crate::session::ModuleReport::placed`] of the module's report says what it is a place of, in the host's own terms.
    /// [`Kept::applied`]
    /// [`Pen::binder`] for a variable of a pattern, where a text reads a constructor's name, or a name that the group declares, as
    /// [`Pen::opened_at`], as what the line brought.
    /// [`Pen::operator`].
    /// [`Pen::shared_name`], noted for whoever chooses the print's own lines ([`Noted::shared`]).
    /// [`Pen::spelling`] without its rule for the module's own constructors: the name that the print has given `g`, else the best way that the header and the module's own
    /// [`Pen::was_a_statement`], if a `do` block that stands here would look the same head up, so that `t` can be written as a statement again.
    /// [`Place::about`]
    /// [`Place::kind`], where the printer decides it
    /// [`Place::label`]
    /// [`Printing::lacks`], right under the host's comment `above` on what is lacking.
    /// [`Printing::left_out_under`] of a group that the session did not take, on which the host's comment is `said`.
    /// [`Printing::left_out`] of a group that stands in the blocks `under`, outermost first; `None`: they are not known, and are taken for those that stand open. The line
    /// [`Printing::will_declare`]
    /// [`Self::brings`], of a name that passes levels: it is the operator's name at those alone ([`Applied::ways`]).
    /// [`Self::free`] of `word`, which is `name` or a part of it, for `item`. A constructor may share `name` with its fellows, those with which the tree has it under `shared`: a
    /// [`Self::record_pat`], each part written by `part`.
    /// [`Self::tm`] where a reader takes what stands for a type.
    /// [`Self::way`], at any levels.
    /// `((p , q) : A)` or `(record { x = p } : A)`. The type stands under none of the pattern's names: they come into force when the caller enters `binds`.
    /// `(a +◌)`: the section's token, and whether an operand stands before it and after it
    /// `(i. A)`
    /// `(x y : A) {z : B} [ φ ]`: each binder comes into force after its type. In a function type an unnamed domain is written `A →`, and an
    /// `(← e)`, for the use of its variable.
    /// `--` lines with no blank line between them.
    /// `[ φ ↦ e | … ]`
    /// `[ φ ↦ j. u | … ]`
    /// `a + b` hangs on every name in scope that begins like `◌+◌` (`fixity.rs`, `led_fixity`), and on whether other constructors share the name. If that mends it, it stays so.
    /// `a + b`: the operator's bare name
    /// `a, f.{b}, …`, each name written by `one`, which is given its number too.
    /// `a.b`, or `a.b {ℓ}`.
    /// `as x` behind a field's label, which is written as `written`, where the tree has a binder apart from it. Else the label is a pun ([`Pen::pun`]): where it is found in the way, a
    /// `b ← e`, with the node of the head, which stands at the `←`, and the rest
    /// `e`, and the rest
    /// `far`: no import has a name for it that passes nothing. Each once, in the order met; for a derived name, its data type.
    /// `i. e`: the binder `dim`, a dot, and what `inside` writes under it.
    /// `infixl 6 ◌+◌`, on the line that has begun, above what declares the name.
    /// `inside`, in parentheses if `wrapped`.
    /// `let p : ty = val`, written. It gives what `p` binds, which is not in force yet.
    /// `let T : Type 0 = record {} in T`: by itself `record {}` may be the type's value.
    /// `mod _`, or `mod` and the module's own last name for the line whose body is the file.
    /// `name` as a text writes it. What stands behind `package.` is a whole name.
    /// `no` comes into view, and into force under `id` if it is a variable.
    /// `no` joins the parameters of the `module _` blocks around it in one telescope: it is an inner block's parameter, or a data type's. No text has a name twice
    /// `open t use f, g as h, k.{x}`, whose names are in force once the walk has ended well.
    /// `pub keyword Name {ℓ} (params) : ty where`
    /// `record { x = p; y = q }`
    /// `t` as a variable or a definition with at most `most` projections: the head, and the labels in order.
    /// `t` is headed by a constructor of a block that stands open, and takes nothing from it.
    /// `unfoldable`, `abbrev` and `axiom`, as a text needs them: there a definition is abstract unless it is marked.
    /// `unfolding g h`
    /// `use` lines for `leaves`, each with whether its path stands behind `package.`.
    /// `where`-bound function has none
    /// `whole`: [`Pen::is_meant_whole`].
    /// `◌+◌ a b`
    /// `⟪◌⟫`), or begin with it (`⟪◌`). So not where the group is tried again.
    /// A `--` line of the print's own.
    /// A `--` line of the text says that a group is left out of it, that one does not read back as it stands there, or that the module stopped before its end.
    /// A `--` line that says what the print lacks.
    /// A `do` block is sugar, and is gone from the tree (`scope/expr.rs`, `expr_do`): `b ← e` and the rest are `◌>>=◌ e (λ b. rest)`, with the head placed at the `←`; `e` and
    /// a `use` line, the module's or the print's own
    /// a `where` function, or a name that an `open` line brings
    /// a binder in the group that is tried again ([`How::Again`]).
    /// A chain of projections: what they are from, and the labels. A long one has brackets, before whose closers a line may be broken ([`antt_text::show::Chain`]).
    /// A cofibration; `tight`: 0 where any may stand, 1 to the left of `∨` and beside `∧` on its right, 2 to the left of `∧`.
    /// a comment of the host's that no group follows ([`Printing::says_after_all`])
    /// A comment of the host's that no group follows: it stands at the end of what is printed, in no block.
    /// a constructor's bare name that these share, in the order of their names: elaboration picks one
    /// A constructor's name: one constructor's, or the bare name that several share.
    /// a copy of the table that the groups' names are in: its owner, the plug-in, has let it go by the time the module is printed
    /// a declaration of the module's
    /// A form that is written as a tactic's call, under the name `name` of `Prim`.
    /// A form's word and the atoms that follow it.
    /// a function type's domains
    /// a group that has passed the session's check
    /// A group whose names are in view. `outer` of its level parameters are those of the blocks around it.
    /// a keyword's form or a restriction: items that no further item may follow
    /// A level; `tight`: 0 where any level may stand, 1 to the left of `⊔`, 2 where an atom is wanted.
    /// A line above the group says that no whole path is written for them.
    /// A line of a `data` or a `record` block begins, which no blank line parts from the line before it.
    /// A line of this sort begins: a new item of the innermost block.
    /// a line stands for it: antt's own scope checker would read it as something other than what was built
    /// a line that says that this is left out, and why ([`Printing::left_out_under`]); the `module _` blocks that it stands in, outermost first, if they are known; and the
    /// a module, by its whole name
    /// A name that a `use` line brings, which no variable in view hides.
    /// a name that an `open` line brought: a kernel item holds its variables' names, but no name that an `open` line brings. Else those of `hiders` that
    /// A name that no scope resolves, such as a field's or a named argument's, which stands for `stands`. `dot`: behind the dot of a
    /// a name that the group in hand declares
    /// a name that the print does not resolve, such as a field's in a projection or a named argument's
    /// A new binder or declared name, spelled as the token `tok` says. `label`: text finds it by its spelling.
    /// A new entry of `bound`: a variable, which keeps its spelling until something says otherwise.
    /// A part of an operator's name, or a section's token.
    /// A pattern in an argument's place: `p`, `{x}` or `{x = p}`, the two last also in `⦃ ⦄`.
    /// A pattern; `atom`: where one item stands.
    /// a place of that module, as [`Place::from`] is of the printed one
    /// a product's named components
    /// a record's parameters
    /// a section that the print cannot write as one where it stands: the group is left out
    /// a sequence of items: an arrow's domain
    /// a test has the header's `use` lines written without their `pub`, to see that whoever reads the print back tells ([`tables_differ`])
    /// a test's own number in the place of [`MOST_ROUNDS`]
    /// A use of `no`, which stands for `what`.
    /// a use of an item, by its whole name
    /// a use of it
    /// A use of the binder or declared name `no`.
    /// A use of the item `g`.
    /// A use of the module's own item `g` by the module's whole path, which means it as other modules see it ([`Head::FromOutside`]): inside the item's blocks no
    /// A use of the name that the token `tok` declares in this group.
    /// A use of the variable `id` in a formula, a dimension's or a cofibration's, which as a whole stands at `from`: the tree has no place for the variable
    /// A use of the variable `id`.
    /// a use of what that place declares or binds
    /// a variable of a `module _` block's header; or of a pun, `{x}` or a field's label, which its own group's walk cannot respell either ([`Pen::pun`], [`Pen::bound_apart`])
    /// a variable or a level parameter is bound here
    /// a variable, a parameter of a `module _` block among them
    /// A walk that begins under the blocks that stand open.
    /// A word that stands for nothing.
    /// A word that stands for something.
    /// a λ, a `let`, an `unfold … in`, a `do` block: it reaches as far right as it can
    /// After [`Self::brings`]: a pattern reads `name` as it reads a constructor's, if it is `marked` `pattern`.
    /// an application
    /// An application of an operator.
    /// An application: a head and the arguments after it.
    /// an author's `do` block looked it up under its own name ([`Noted::looked_up`])
    /// an earlier group's walk wrote; or, if one of them cannot be respelled so, `hidden`, if such a walk wrote it.
    /// An explicit argument of an application: one item, or a closed operator in operator form. (The sequence in which it stands is sorted into operands by the names in
    /// An opening bracket. `sep`: what stands between the items in it, if it holds a list. `spaced`: a space follows it.
    /// an operand of this operator at this place
    /// An operator's name that means `g` and nothing else, if the header brings one or the module has declared one: the first in the order of spellings that has a form for an application of
    /// and it was read as one field throughout.
    /// antt's own scope checker refuses something in it that is no group's, with these words
    /// any expression
    /// arrow follows the last bracket before one, and the last of all. Elsewhere an unnamed binder is written `(_ : A)`.
    /// at a place of the print so far
    /// at the top of the module or of a `module _` block
    /// at this mark of the walk
    /// at which byte of that the name begins under which it was declared
    /// at which places of `scope` stand the parameters of the `module _` blocks that stood open when the walk began
    /// back, for the line that stands for it.
    /// be, a further walk over the module respells the block's parameter; if that cannot be respelled either, the group is left out. (A record's parameters and fields
    /// Brings the item `w` bare, as `name`, if that and the parts of it are free. `shared`: the name stands for the one that the tree has for it and its fellows, and is
    /// brought. `in_scope`: whether the path of the leaf of that number begins with another line's name. `own`: the leaves that the print has beside those that the module states ([`lines`]).
    /// by item, the best first
    /// by where they begin; none lies within another
    /// Called on entry to each function of the walk that calls itself: whether the walk has met a bound, here or earlier. If not, it
    /// Called where a function leaves that asked [`Pen::gives_out`] and was told no.
    /// compared by: it is how the types come to the place.
    /// constructors that share a row, and the text that means that row behind a name for its module, if the module has one
    /// counted with the names in view: [`Pen::parts`].) A reader takes a bare name so spelled for the part: so no binder is spelled so, and a name that is stands in parentheses.
    /// decides the parentheses. With `cleared`, a name in view that is spelled like the operator, or like a part of it, does not hide it.
    /// each of them that is meant alone.
    /// each with its path behind the module and its name here
    /// each with whether text finds it by its spelling, so that no walk can respell it
    /// else that an author wrote is written from the tree.)
    /// Every spelling of the module's own: what it declares, binds and opens, by the names in the tree and by those in the print, with the
    /// every spelling that an earlier walk met anywhere in the module: nothing is respelled to one of them
    /// Every spelling that the walk met: the names in the tree, with the parts of those that are shaped like an operator's, and the first name of every
    /// for all of which a reader takes it, is brought under a name of its own besides, unless it has one that can.
    /// for each block that stands open, the sort of its last line
    /// for each group so far, in their order: every spelling that its walk met, with those of the headers that were opened for it ([`Printing::spelled_by_group`])
    /// For each group, in their order: every spelling that its walk met.
    /// for each of [`Printing::opened`], its entry of `bound`
    /// From here on `name` can be written bare, denotes `g`, which is of this kind, and has this fixity. But a name of the prelude's that the module will declare or open denotes nothing
    /// From here on each set of constructors is written by its text, where the tree has them under one name.
    /// From here on the item `g` is written as `text`, which a line makes mean it. A name that the print chose for a module is hidden by nothing in the module; a stated
    /// from which place of `scope` on stand the binders of the list in hand ([`Pen::one_list`]); past its end, if none is in hand
    /// further walk writes it out, `f as f'`.
    /// give an operator a name of any shape.
    /// host's comment on it
    /// how a place names it ([`name_in_a_place`])
    /// How an application of an operator is written: in operator form; as a section, by this token; prefix, if every place is filled; or not at all. `cleared`: as for
    /// how an editor colors the name, as it colors such a name in a text; `None` for an author's bytes ([`Stands::Written`])
    /// how each item that has been seen to is written
    /// How each of `bound` is spelled: by its name or hint; or, if it is to be respelled, as `x'`, `x''`, `x'3` and so on ([`giving_way`]), the first that
    /// How far what is written now is indented.
    /// how long the text and the list of places were where that line begins
    /// how many blocks stood open where the line stands: it leaves with the innermost
    /// How many level parameters the `module` line has and whether it binds terms, if a group stands under it; and whether all do.
    /// How many level parameters the `module` line has, if it is written as a line of the header: every group stands under it, and if it binds terms a group takes them ([`Self::parameters`]).
    /// how many names in view have each part ([`parts_of`])
    /// How many of the blocks `under`, from the outermost on, stand open.
    /// how many of the walk's functions that call themselves stand open ([`Pen::gives_out`])
    /// How the bare name is written that the constructors `candidates` share: by the best text that the module has for every one of
    /// How the item `g` is written where the walk stands.
    /// If `t` is a section, respells the nearer names that are spelled like its operator, a part of that or its token, those that can be ([`Pen::unhide`]), and notes the rest ([`Pen::stands_in_the_way`]): a
    /// If a text can write the application of `op` at the places `args` in operator form here: the operator's bare name, and what
    /// If that mends it, it stays so.
    /// ill typed as it was built need not be so as it is read: a host can say what no text says, that a `0` is a number and never an end of the interval.
    /// in a `mutual` block, which says for all its members what unfolds, and whether they are all private
    /// in a `where` block: no mark, and its clause's level parameters
    /// In the group in hand a closed operator that is an argument stands bare. A reader may take it otherwise: another operator may go on at its first part (`◌⟪◌⟫` beside
    /// is nobody's in the group or the module, no part of an operator's name there, and not struck. So is each part of a respelled operator's name that the old name did not have.
    /// is spelled like one stand in parentheses.
    /// is the reason only where it alone is one.
    /// It cannot be respelled: text finds it by its spelling, or its spelling is written already. Once set it stays set, and the name is never `primed`.
    /// it could not read the text, or some of it, on this run
    /// it is a bare name of the module once the group has ended
    /// it is declared here, and this is its whole name, `lib.M.x`; a constructor's stands behind its data type's, `lib.M.List.[]`. A
    /// it is declared, with this id if it has one; `None`: it is bound
    /// it is marked `instance`: brought bare, it would be a candidate in the print and not in the module
    /// it is marked `pattern`
    /// it is one of several constructors that the tree has under one name: that name ([`Noted::shared`])
    /// It is to be respelled. Once set it stays set.
    /// It is written again, under the next names of the supply: it did not read back as it was built, and what it spelled is struck ([`Printing::strikes`]).
    /// it is written, from its tree
    /// it is written, under a line that says with what words antt's own scope checker refuses it
    /// it stands in, so that it may reach as far right as it can.
    /// it still reads this group otherwise, in this way, after the last round ([`MOST_ROUNDS`])
    /// it was written by its whole name ([`Noted::whole`])
    /// its first group's place in `spelled_by_group`
    /// its name, or the hint for one
    /// its own; and in one that is not its own, where it follows an earlier line into it.
    /// its whole name
    /// its whole name, `lib.M.x`
    /// its word is not written, or not yet
    /// itself.
    /// join them too, but the kernel refuses a record with a name twice among them.)
    /// Lays out what the walk made, adds it to the print, and takes the names that it declared into the module's. If it cannot be printed, nothing is written, and why comes
    /// Leaves the innermost blocks until `keep` stand open.
    /// line stands. So what is listed is what the reader refuses or could not read, and a `--` line says so of each, above it
    /// line, of the print's own or a stated one, may have brought it for one of those already.
    /// Lines on groups that are left out, which wait until it is known what comes next ([`Printing::left_out_under`]), in their order.
    /// module's name may be.
    /// name that is being declared a reader takes no dot.
    /// name that it wrote. (Not what it respelled a name to: a further walk may choose that again.)
    /// name, are hidden only where a member of the item covers the path.) A bare name under which the header brings several constructors means them all, so it hides
    /// names give, else the whole name. `Err`: the data type behind which the constructor `g` is to be written.
    /// No group follows: what the host has said since the last one stands by itself.
    /// No way is left to write a name so that a reader finds what is meant, because of `hiders`. A further walk over the module respells `hidden` itself, if that is
    /// none. They come from the check of the groups themselves, and not from the text.
    /// of an `open` line, the fields that the session found for its names; empty if it found none
    /// of its own, is not to be spelled like one of them: a declaration or a `module _` block's parameter anywhere in the module, since those are in view of other groups;
    /// of what was declared in blocks with parameters, the outermost of these
    /// One clause of the function that the token `name` declares, with its `where` block.
    /// One group that has passed the session's check, with the ids that the session gave its names. `name`: what the session calls
    /// one item
    /// one of them says that it does not read back, so that the print lacks something
    /// One of them was declared in a block that stands open. There its bare name stands at the block's variables.
    /// One part of a tuple pattern or of a record's.
    /// only `use` lines stand below that line so far, so the next one needs no blank line
    /// only a further walk over the module can respell it: an earlier group's walk wrote it, or it is a pun
    /// or at the end (but in a print that is a refused header alone). A group that is not listed may yet read back wrong: the scope checker elaborates nothing.
    /// or the module has declared is spelled like `name`, or like its first name as a reader takes it ([`first_name`]), and means neither `g` nor the type that `g` is written behind. (A
    /// Other names did not mend it, so it is written once more, under its first names, with each operator that has all its arguments in prefix form, `◌+◌ a b`. What a reader makes of
    /// out on both sides before the trees are compared: `print/net.rs`.)
    /// part of an operator's name among those.
    /// parts of those that are shaped like an operator's name. (Not a label, which is looked up in a type and not in the scope.)
    /// projection.
    /// projections: `scope/means.rs`, `head`. But a name that the header gives a module comes before what `use` lines and the prelude bring: a path to `g` behind it, and its first
    /// Puts first the group that takes the parameters of the `module` line as a text's line does, if there is one, and gives its definition. `so_named`: whether a definition is named [`crate::scope::PARAMETERS`].
    /// reader looks the first name of a path up as a term's before it takes it for a library's or the prelude's, and then reads the rest as
    /// restricts that item, and a section's open place takes in what stands there.
    /// Says in the print that `what` does not read back as it stands there ([`does_not_read_back`]).
    /// Says in the print that `what` is left out of it, and why: where the print stands, but after the lines that wait.
    /// Says in the print that it ends before the module does: the module's plug-in stopped, or was not asked to begin.
    /// Says that at the end of the print.
    /// scope; where a keyword's form wants one item, the parser cuts one off before that.)
    /// section has no other form than the operator's. Where something stays in the way, the operator is noted, so that a line of the print's own brings it under another name
    /// Sees to it that no nearer name is read where `name` is written. `behind`: which of the names in view is meant; `None`: none of
    /// shorter way says that. A constructor whose name others have goes behind its type.
    /// spelling. Where it is found in the way, a further walk writes it out, `{x = x'}`, and respells the variable alone ([`Pen::stands_in_the_way`]).
    /// stands in those blocks. If they are the ones that stand open, and no line waits, it is written at once. Else it waits until it is known
    /// stands one level deeper until the function calls [`Pen::comes_up`]. The print's own bounds are asked first, so that the stack
    /// statement: `let p = e` and the rest are `let p = e in rest`.
    /// Takes back what has been written, and the blocks that have been opened, since [`Printing::stands_at`] gave what is handed over: the headers that were opened for a group
    /// Takes out of view all but the first `len` names of `scope`.
    /// text finds it by its spelling
    /// Text that its author wrote, byte for byte as the module's source has it at [`Place::from`]: what was refused as it was read, of which the tree has no more than that. (All
    /// that and binds nothing.
    /// that, blocks are left which neither it nor what comes next stands in. It stops at a line that stands in a block of `next` whose header is yet
    /// the `--` lines that stand right above what the walk makes, if that is printed
    /// The `Group::arguments` definitions whose value applies a global, each with its blocks and that global.
    /// The `where` that ends a declaration's head ([`TokAnn::ends_a_head`]).
    /// the `←`, and `e`. Each is written where its variable is used, which is once.
    /// the arena that [`Pen::is_meant_whole`] was last asked of, by its address, and its marks
    /// The arguments of the application `t`.
    /// The binder whose name is the token `tok`, written. It is not in force yet ([`Pen::enter`]). `None` for a `_`.
    /// The binders of a λ, which come into force one after another.
    /// The binders that come into view in `inside` make one list: a λ's, a telescope's, the patterns of a clause or of a case.
    /// The block that the keyword just written opens, filled by `inside`.
    /// the brackets that stand open: each one's opener
    /// the bytes of the print
    /// The closer of the innermost open bracket.
    /// the color of the next name that is written, where the form that it stands in decides it ([`Place::kind`])
    /// The constructors for which a name that they share has been brought, each with that name. It is no way to cite one of them alone: a reader would find them all.
    /// The declared field that a projection's or a record term's label names, by its whole name, `lib.M.R.f`, if the types were recorded ([`Printed::types`])
    /// the definition that [`crate::build::Group::parameters`] made; the `module` line is written in its place
    /// the first name of every name written
    /// The first walk met a section that it could not write ([`Pen::op_app`]). A line that is chosen after that walk may bring the operator, so the walk does not count it against
    /// the first word of a call's argument, with a word that another shape of the tactic has at that place: spelled so, it is escaped
    /// the fixities of those of `bound` that have one
    /// the fixity lines that the print has so far, those of `where` blocks apart: the name, the fixity
    /// the fixity that a record's body declares for the field of that row
    /// the fixity that the row gives the item
    /// The form that `t` is, with no parentheses around it.
    /// the group in hand is tried again ([`How::Again`]): its binders keep clear of what is struck too
    /// the group in hand is tried with no operator form but a section's ([`How::Prefix`])
    /// the group in hand stands under that line
    /// The group is left out if a name in it passes something and no line in force brings it so.
    /// the group yet, and a further walk is owed.
    /// The group's print would be read as something other than what was built, for this reason, and the walk has no way to mend that: the group is left out.
    /// the group, for the line that stands for it if it is left out. `refused`: what antt refused of it as it was built ([`Part::Group`]), which a line above it says. `said`: the host's comment on it, which stands above all that. What is
    /// The groups of the module declare or open these names, which are given or written: a later group's among them. A declaration with a generated name is not spelled like one of
    /// The groups of the text that antt's own scope checker still reads otherwise than they were built, each by what the session calls it, with how; `(module)`
    /// The groups that `Group::parameters` or `Group::arguments` made, each with its index among the parts, its definition and its value.
    /// The head `op` as a name in view, if it is one: a variable, a name of the group's, a name that an `open` line in force brings.
    /// The header of a `mod _` block, or the file's `mod … where` line. Returns what it binds: its level parameters and its variables.
    /// The host's comment on the group that it submits next: `words`, line by line.
    /// the host's comment on the part in hand, until it is written: above the group, or above the line that stands for it
    /// The item `g` on an `unfolding` line or after `unfold`.
    /// the items of other modules that the header gives no way to write, so that they were written by their whole names
    /// The items of the separated group that was just opened.
    /// The items of which the tree has a section that is theirs alone, each with which places of that section are filled. One whose name cannot write the section, or is shared by constructors,
    /// the items that an author's `do` blocks looked up under the items' own names, and that a block in the print would not find. (A line can bring those of other modules.)
    /// The items that the tree applies as operators, and that the module's text cannot: those of other modules that no line brings, and any whose section stands where its name stays hidden
    /// The label that the token `tok` names. (antt's own token of a projection holds the dot.)
    /// the label's token, by which `field` comes to the place
    /// the last of them met anywhere in the module.
    /// the leaves that are written under the `module` line, since they name its level parameters, each with whether its path stands behind `package.`: those that the module states, and the print's own
    /// The level parameters `toks` come into scope, written in braces if there are any.
    /// the level parameters in scope
    /// the line that says that the module stopped ([`Printing::ends_early`])
    /// The line that stands for the group `g`, whose definition `by` lists `value` ([`Giving`]).
    /// the lines in force that give terms ([`Giving::by`]), each with how many blocks stood open where it stands
    /// the lines of the print's own that give some of those ways
    /// the lines that the host has said since the last part ([`Kept::says`]): they stand above the next one
    /// The list behind the `use` of a `from` or `open` line.
    /// the module that the path begins with, by its whole name
    /// the module that the path begins with, by its whole name
    /// The module's header, as its plug-in gave it.
    /// The module's header: a `mod` line for each child that is given for it, by name, and the `use` lines, on which each leaf stands with what it
    /// The module's source at `at`; nothing if that is no range of it.
    /// the module's source, which the groups' spans point into: an entry's text, or the buffer of a built module's stretches
    /// the module's whole name, and the path by which the line names it
    /// The module's whole path to its own item `g`, behind `package.` where a nearer name would be read in its place.
    /// the module, by its whole name; the prelude's is `Prim`
    /// the module, under this name
    /// the modules that the stated lines bring, each with its name in the module; empty if that name passes levels
    /// The name `n` for a field of a value, and the field's row, if it is known.
    /// The name `name`, dotted or not, of what no binder of the walk binds, as a text writes it.
    /// the name as the print's line spells it
    /// the name is a data type's, before `.c`
    /// the name that an `open` line gives a field, by that name's token
    /// the name that is being written stands on an `unfolding` line or after `unfold` ([`Pen::unfolded`])
    /// the name that is written next is a definition's, and the dot of a projection follows it
    /// The name that it brings.
    /// The name that the token `tok` declares comes into view. `joins`: it is a bare name of the module once the group has ended.
    /// The name under which `g` was declared.
    /// the name's token in the tree
    /// the names for modules that are brought by stated lines which are written without their levels
    /// The names in view that keep the spelling `name` and that a reader finds before `behind`; before what lies behind them all, if that is `None`.
    /// The names that a group declares come into view, before any of it is written: a member of a `mutual` block may mention them all.
    /// the names that an `open` line of the walk brings, which are in force once the walk has ended well, each with its entry of `bound`
    /// The names that are written best, or only, as names that pass their arguments: operators, what stands bare among a tactic's arguments or in a set, what passes terms, and what is
    /// the names that stand for any of several constructors ([`Noted::shared`])
    /// the names that stood in the way of a later group's, when they were written already: a further walk respells them ([`Printing::again`])
    /// the names that the lines so far bring, with the parts of those that are operators'
    /// The nested actions `(← e)` of the `do` statement that is being written, each by the variable that stands for it: the node of its head, which stands at
    /// The next name that is written heads a term. Only there does a reader look for operators' parts, so only there does a name that
    /// The node `t` of `ast` as a whole, as a recorded type says it.
    /// the node whose form is being written, if its arena has a number: the arena's number, the node, and whether it is a name and no more
    /// The one name may be brought for them all.
    /// the opened value: its head, and the labels of the projections from it
    /// the operators that the module's text can write in operator form where the print stands: each one's bare name and fixity
    /// the operators that were written in operator form, with their fixities
    /// the parameters of a `module _` block or a data type, which join those of the blocks around them ([`Pen::joins_the_blocks`])
    /// The parts of every name of the module so far that is shaped like an operator's, with a fixity or without. (Those of `open` lines' names are
    /// the path by which a line names a module, as the text writes it
    /// the path comes to the item's type, and the item stands behind that: it has no row of its own there
    /// The patterns of a clause or of a case, whose variables then come into force.
    /// The place that the built tree holds for the name, or for the nearest node around it.
    /// The print begins: of a module whose items are written as `home` says. `covered`: [`Printing::covered`].
    /// the print does not hold it: a line stands for it
    /// The print holds it, as the text that scopes to its tree. (The shapes that a host can build and no text gives, and that mean the same as one which a text does give, are evened
    /// The print.
    /// The pun `x` of `{x}`: the token `tok` is an implicit argument's label and the variable that is bound to it. As it stands it cannot be respelled, since text finds the argument by the
    /// the record type with no field is written next, where a reader takes it for a type ([`Self::ty`])
    /// the rest are `◌>>◌ e rest`, with the head placed where its application to `e` stands, at the whole statement, and the rest after it.
    /// the rest of the path: a row of that module's table, or what stands behind one
    /// the row of a name that `Prim` exports
    /// the sorts of the walk's first and last lines at the top
    /// the spelling of this binder or declared name ([`Pen::bound`]), which is settled when the walk is over
    /// the spellings that are struck ([`Printing::strikes`])
    /// The spellings that the groups bind or declare, anywhere.
    /// the spellings that the module has: what its header brings, items' names and modules', what it has declared so far, and what its `open` lines have brought
    /// the stated leaves that are written as two lines: the leaf's number, the second line's path (`N.K`), and the applied module's path
    /// The table that the kept groups' names are in.
    /// The term `t` where `want` says how much may stand bare. `ends`: nothing follows it inside the bracket, or on the line, that
    /// the texts `Q.x` that mean a member of the item `Q`, and not the `x` of the module that the header brings as `Q` too
    /// The texts that the module has for every one of `candidates`, the best first, each with whether it is a whole path.
    /// the tree applies it as an operator, and the module's text cannot ([`Noted::operators`])
    /// the tree has a section of it by itself ([`Noted::alone_in_sections`]) that no name of its own in the module can write, and that a name of its row's shape can
    /// The types at the places that have any, by place, if the types were recorded ([`crate::session::CheckOptions::record_info`]); else
    /// the variables in force by id, the names that the group declares by token, and all that is in view by spelling: innermost last
    /// the walk is a further one over the module ([`Printing::again`]): the print's own `use` lines have been chosen
    /// The walk that begins is a further one over the module: it respells what the walks before it found in the way, `early`, and nothing to a spelling that
    /// the walk writes a record: its name, and its own parameters ([`another_record`])
    /// The word that begins a line which brings items of a module, or the module.
    /// The word that binds or declares `no`, whose name is the token `tok`.
    /// The word that declares the name that the token `tok` declares.
    /// them, and nothing is respelled to one.
    /// them, but something that lies behind them all. Each nearer name of that spelling is respelled. Returns those that cannot be.
    /// them, which after `use M.{nil as empty}` is `empty`. If it has none, by the name under which the first of them was declared.
    /// there, whether or not anything mentions them (`Scoper::check_not_module_param`). So `no` is respelled if a block's parameter is spelled like it. If it cannot
    /// this binder or declared name is bound or declared here
    /// those of the group in hand, which join the others if the group is printed
    /// those of them that are constructors', or marked `pattern`, which a pattern's variable cannot be spelled like
    /// those of them that name a module before a dot
    /// those of them that stand elsewhere than among names to unfold or before a constructor
    /// those of them that the header spells otherwise than they were built: as built, as written
    /// those of them that the module has declared so far: no `open` line may bring such a name
    /// those of them that the tree applies with a place left open: a section has no other form than the operator's, so such a one is brought under another name if its own is taken
    /// those of them whose every text is hidden at some place: a row that denotes just these gives another
    /// those of them whose whole names would not read back, and of such a constructor its data type
    /// to be written. No header is written for a line's sake: a block that holds nothing but a comment is no text. So a line may stand in fewer blocks than
    /// Under these spellings a group did not read back as it was built, so the next names of the supply are tried. What has a generated name, and so none
    /// until then.
    /// What `t` was in its author's text, if that was a statement of a `do` block with statements after it; with the head that the block looked up, and under which name.
    /// what `types` point into, each distinct one once: many places have one type. (Two with one text may name other items.)
    /// What a bare name stands for that the constructors `candidates` share.
    /// What a reader finds for the bare name `name` among the names in view.
    /// what a reader finds, behind every name in view, for each of them that is an item's: the items, which are several where constructors share the spelling, and where they come from
    /// What a use of the item `g` stands for.
    /// what an earlier walk over the module found in the way ([`Noted::in_the_way`]): each is respelled where it is written
    /// what arguments follow
    /// what came into view, in order
    /// what comes next ([`Printing::writes_what_waits`]).
    /// what is being bound or declared is in view of other groups: a declaration, a `module _` block's parameter ([`Printing::strikes`])
    /// What is read otherwise with anything beside it: a tactic's call takes the items that follow it, a system behind an item
    /// what it brings bare, if that is an item: the name, the item, its kind and its fixity ([`Printing::brings`])
    /// what its path stands for
    /// What kind of text `t` is written as.
    /// what stands in the print for each declaration under a generated name, and for each item that a line of the print's own is for
    /// What the `←` of a statement or of a nested action stands for: `head`, which the block looked up. (The block goes by the head's name, which is not
    /// what the dot of a projection follows
    /// what the last line written is, for the blank line before the next; `None` at the head of the text or of a block
    /// what the name stands for: the field, if the record has it
    /// what the next name that is written is, where that is not the name at the head of `node`
    /// what the scope checker that read the module's `use` lines was told, for the one that reads the print ([`Net`])
    /// What the walk so far tells whoever chooses the print's own lines.
    /// What was a `do` block, of which `t` is the first statement ([`Pen::statement`]), as a `do` block. A `let` among the statements is written as a
    /// Where the name's item is declared: the item that a use names ([`Stands::Global`]), or `field`. None if no text or host declares it.
    /// Where the print stands: how long its text and its list of places are, how many blocks stand open, what the last line is, and which lines wait.
    /// where the tree has several constructors under one name, of which the type decides: that name, and the constructors, in the tree's order.
    /// where the whole text is meant. The text has been written with that in view: for a group that was read as something else a
    /// Whether `t`, which is written next, stands bare before the dot of a projection. Of a definition its spelling decides ([`Pen::written`]). Behind a
    /// Whether `tok` is a record's label that is a number, with no marks.
    /// Whether `way` goes down from a module, or as the whole name from a library, to the module of `row` and would not read back.
    /// Whether a group above the one in hand, in the innermost block, may have written `name` for what the header brings.
    /// Whether a hole's token has been written from the word `first` on.
    /// Whether a line of the header brings the bare name `name`, or the module has declared it.
    /// Whether a module can be brought as `name`: nothing in the module is spelled so, and no line chosen so far brings it.
    /// Whether a name in some group passes something.
    /// Whether a name in view that cannot be respelled has the spelling `name`.
    /// whether a path can go down from the one module to the other: no private `mod` line bars it, and the print is read back with the lower module at hand
    /// Whether a reader of the module takes the bare name `name` for something: a name that the header brings or the module has declared, or a
    /// whether a reader of the module takes the spelling for something already, anywhere in the module
    /// Whether a reader takes the bare name `name` here for a part of an operator.
    /// Whether a reader who has passed every name in view finds something else where `name` is written for the item `g`: a bare name that the header brings
    /// whether that row is a constructor's, whose whole name a constructor of another data type has too
    /// Whether the binder whose name is the token `x` is one that the scope checker made for a nested action (`scope/expr.rs`, `nested_action`).
    /// whether the data type of that row has a constructor of that name
    /// Whether the name by which a text of the module applies `g` as an operator has no form for an application of which these places are `filled` ([`has_a_form_for`]): a stated line may
    /// Whether the name by which a text of the module applies `g` as an operator means other items too: constructors that share it, for all of which a reader takes it.
    /// whether the prelude or a stated line brings the name for the item
    /// Whether the tree has both constructors under `name` at one place, where the type decides between them.
    /// Whether the tree has the field `field` by a name that stands for the projection, and not as a projection that antt's own text wrote as one.
    /// whether the whole name of something that the module can reach begins with the spelling. What has no line is written whole
    /// which bytes of the word are meant: all from this one to the word's end
    /// which is then left out. No header is written for the sake of the line that stands for it: a block that holds nothing but a comment is no text.
    /// which modules a path of the module's text leads to; `None`: that is not known, and every path is taken to lead
    /// Which node or name of the tree it is, as a recorded type says it ([`crate::elab::Info::about`]). It is no part of what two places are
    /// Which of the `open` lines' names in force is for the field `field` of the value `of`, the latest such line first.
    /// which these places are `filled` ([`has_a_form_for`]). Whether something hides it at a place is the caller's to ask.
    /// Why the group's print would not read back as what was built, if the walk has found that it would not. The walk goes on, for what it notes
    /// why the walk has given out, if it has
    /// Writes the file's `mod … where` line, below the rest of the header, if it is written as a line. `first`: the first group, with its names' ids.
    /// Writes the header of the `k`th block that `under` stands in, whose level parameters begin at `from` among the group's; and under the `module` line what waited for it.
    /// Writes the lines that wait, in their order, now that what comes next stands in the blocks `next`. Each is written in as many of its own blocks as stand open; for
    /// written only where the tree has them all. Returns whether it is brought.
    /// written: so that name stays.)
    /// … with a place left open ([`Noted::in_sections`])
    a_type: bool,
    about: Option<About>,
    above: Vec<String>,
    actions: Map<BinderId, (TmRef, TmRef)>,
    Again,
    again_under_other_names: bool,
    Alone,
    Alone,
    ann: Vec<TokAnn>,
    Any,
    applied: Applied,
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, Cof, Dim, Face, Fixity, GlobalId, Head, Labels,
    Argument,
    Arrow,
    AsBuilt,
    at: Where,
    at_a_words_place: Set<(usize, &'static str)>,
    Atom,
    Atom,
    atoms::holes(name) == filled.len() && (all == filled.len() || (all > 0 && all == at_the_ends))
    atoms::pieces(name).map(piece).collect()
    base: Arc<str>,
    before_a_constructor: bool,
    before_a_dot: bool,
    begins: usize,
    Bind(&'x LamBinder, TmRef, TmRef, TmRef),
    binders: Vec<(BinderId, Arc<str>, PlaceId, bool)>,
    Binds(u32),
    blank: bool,
    Block,
    blocks: Vec<Block>,
    Bound,
    bound: Vec<Bound>,
    brought: TextMap<String, (Source, Vec<GlobalId>)>,
    by_id: Map<BinderId, Vec<u32>>,
    by_name: TextMap<Arc<str>, Vec<u32>>,
    by_tok: Map<TokIx, u32>,
    c.lines.sort_by(|a, b| a.leaf.path.cmp(&b.leaf.path));
    chosen: TextSet<String>,
    Clause, ClauseLhs, FieldOpened, FieldsOpened, GlobalKind, ModuleId, OpenedName, Scoped,
    constructors: TextSet<String>,
    covered: TextSet<String>,
    crate::fixity::is_operator_name(name) && (closed || fixity.is_some())
    crate::session::entry::UseLine {
    Declared(Option<Arc<str>>),
    declared: Option<Option<GlobalId>>,
    declared: TextSet<String>,
    declared_by_some_group: TextSet<String>,
    declared_in: Map<GlobalId, ModuleId>,
    depth: u32,
    depth: usize,
    does_not_read_back: bool,
    early: Option<Early>,
    ends: Option<(DeclSort, DeclSort)>,
    EndsEarly,
    field: String,
    fields: &'a [FieldOpened],
    Fixed(&'static str),
    fixed: bool,
    fixities: Vec<(u32, Fixity)>,
    fixity: Option<Fixity>,
    fixity_lines: Vec<(String, Fixity)>,
    fixity_lines_of_this_group: Vec<(String, Fixity)>,
    fn a_hole_since(&self, first: usize) -> bool {
    fn a_row_hides(&self, name: &str, g: GlobalId) -> bool {
    fn annotated_pat(
    fn applied_line(&mut self, g: &Scoped, by: GlobalId, value: TmRef) {
    fn arg_pat(&mut self, p: &ArgPat, binds: &mut Vec<(BinderId, u32)>) {
    fn arguments(&mut self, ast: &Ast, t: TmRef, ends: bool) {
    fn arrow(&mut self) {
    fn as_written(&self, name: &str) -> String {
    fn begins_a_section(&mut self, the_files: bool) {
    fn begins_an_import(&mut self, of_items: bool) {
    fn binder(&mut self, tok: TokIx, label: bool) -> Option<(BinderId, u32)> {
    fn binds(&mut self, no: u32, tok: TokIx) {
    fn block(&mut self, inside: impl FnOnce(&mut Self)) {
    fn block_header(
    fn bound(&mut self, tok: TokIx, label: bool) -> u32 {
    fn bound_apart(&mut self, label: TokIx, written: u32, binder: TokIx) -> Option<u32> {
    fn bring(&mut self, w: &Wanted, name: &str, shared: Option<&str>) -> bool {
    fn brought(
    fn by_a_name(&self, field: TokIx) -> bool {
    fn by_the_best_way(&mut self, g: GlobalId) -> Result<String, GlobalId> {
    fn cannot_be_read_back(&mut self, why: impl FnOnce() -> String) {
    fn clause(&mut self, ast: &Ast, name: TokIx, c: &Clause) {
    fn closes(&mut self) {
    fn cof(&mut self, c: &Cof, tight: u8, from: Span) {
    fn comes_up(&mut self) {
    fn constructor(&mut self, candidates: &[GlobalId], from: Span) {
    fn declare(&mut self, tok: TokIx, joins: bool, layer: Layer) {
    fn declare_all(&mut self, g: &Scoped, layer: Layer) {
    fn declared(&mut self, tok: TokIx) {
    fn dim(&mut self, d: Dim, from: Span) {
    fn do_block(&mut self, ast: &Ast, mut t: TmRef) {
    fn each_name_has_its_line(&mut self, g: &Scoped) {
    fn ends_the_head(&mut self) {
    fn enter(&mut self, id: Option<BinderId>, no: u32) {
    fn enter_all(&mut self, binders: impl IntoIterator<Item = (BinderId, u32)>) {
    fn eq(&self, other: &Place) -> bool {
    fn faces(&mut self, ast: &Ast, faces: &[Face]) {
    fn fellows(&self, name: &str, a: GlobalId, b: GlobalId) -> bool {
    fn finish(mut self) -> Result<Settled, String> {
    fn fixity_line(&mut self, no: u32, fixity: Fixity, from: Span) {
    fn form(&mut self, ast: &Ast, t: TmRef, ends: bool) {
    fn former(&mut self, ast: &Ast, name: &str, atoms: &[TmRef], from: Span) {
    fn former_named(&mut self, name: &str, from: Span) {
    fn found(&self, name: &str) -> Option<u32> {
    fn free(&self, name: &str) -> bool {
    fn free_beside_its_fellows(
    fn gives_out(&mut self) -> bool {
    fn global(&mut self, g: GlobalId, from: Span) {
    fn goes_back_to(&mut self, ((text, places), open, last, waiting): StandsAt) {
    fn group(&mut self, g: &Scoped, outer: usize, standing: Standing) {
    fn groups(&self) -> impl Iterator<Item = &Scoped> {
    fn head(&mut self, ast: &Ast, (h, whole): (&Head, bool), from: Span) {
    fn host_text(&self, at: Span) -> &'a str {
    fn in_a_line(&mut self, name: &str, brought: &Stands, from: Span) {
    fn in_view(&self, ast: &Ast, op: &Head) -> Option<u32> {
    fn is_a_bare_number(&self, tok: TokIx) -> bool {
    fn is_bare_though_built_apart(&mut self, constructors: &[GlobalId]) {
    fn is_hidden_for_good(&self, name: &str) -> bool {
    fn is_meant_whole(&self, ast: &Ast, t: TmRef) -> bool {
    fn is_part(&self, name: &str) -> bool {
    fn is_shut(&self, row: &Row, way: &Spelling) -> bool {
    fn item(&self, g: GlobalId) -> Stands {
    fn items<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
    fn joins_the_blocks(&mut self, no: u32) {
    fn keyword(&mut self, ast: &Ast, kw: Rw, atoms: &[TmRef]) {
    fn label(&mut self, tok: TokIx, dot: bool, stands: Stands) {
    fn label_text(&self, tok: TokIx) -> &'a str {
    fn labeled_parts<P>(&mut self, labels: &Labels, ps: &[P], mut part: impl FnMut(&mut Self, &P)) {
    fn lacks(&mut self, said: &str) {
    fn lacks_under(&mut self, above: &[String], said: &str) {
    fn lam_binders(&mut self, ast: &Ast, binders: &[LamBinder]) {
    fn leave(&mut self, len: usize) {
    fn leaves(&mut self, leaves: &[(Leaf, bool)]) {
    fn leaves_all_but(&mut self, keep: usize) {
    fn let_head(
    fn level(&mut self, l: &Level, tight: u8, from: Span) {
    fn level_names(&mut self, ast: &Ast, toks: &[TokIx]) {
    fn line(&mut self, sort: DeclSort) {
    fn line_of_types(&mut self, ast: &Ast, dim: TokIx, line: TmRef) {
    fn list_behind_use<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
    fn list_of_an_open(
    fn lists(&self) -> impl Iterator<Item = (usize, &Scoped, GlobalId, TmRef)> {
    fn local(&mut self, id: BinderId, from: Span) {
    fn looked_up_by_a_block(&mut self, ast: &Ast, head: &Head) -> Mark {
    fn makes_way_for_a_section(&mut self, ast: &Ast, mut t: TmRef) {
    fn margin(&self) -> usize {
    fn meant_from_outside(&mut self, g: GlobalId, from: Span) {
    fn member(&mut self, tok: TokIx, from: Span) {
    fn name(&mut self, kind: TokKind, text: Text, what: Mark, from: Span) {
    fn names(&self, name: &str) -> bool {
    fn nearer(&self, name: &str, behind: Option<u32>) -> Vec<u32> {
    fn nested_action(&mut self, ast: &Ast, arrow: TmRef, e: TmRef) {
    fn new(p: &'a mut Printing, rows: &'a Rows<'a>, minted: &'a [(TokIx, GlobalId)]) -> Pen<'a> {
    fn new_bound(&mut self, base: Arc<str>, fixed: bool, generated: bool, at: Where) -> u32 {
    fn number(&mut self, n: u64) {
    fn of_the_open_blocks(&self, constructors: &[GlobalId]) -> bool {
    fn one_list(&mut self, inside: impl FnOnce(&mut Self)) {
    fn one_of(&self, candidates: &[GlobalId]) -> Stands {
    fn op_app(&mut self, ast: &Ast, t: TmRef, ends: bool) {
    fn op_shape(&self, ast: &Ast, t: TmRef, cleared: bool) -> OpShape {
    fn open_line(
    fn open_of(&self, under: &[ModuleId]) -> usize {
    fn opened_as(&self, ast: &Ast, of: TmRef, field: TokIx) -> Option<&Opened> {
    fn opened_at(&self, ast: &Ast, of: TmRef, field: TokIx) -> Option<usize> {
    fn opens(&mut self, kind: TokKind, sep: Option<Sep>, spaced: bool) {
    fn opens_a_block(
    fn operator(
    fn own_name(&self, g: GlobalId) -> String {
    fn parenthesized(&mut self, wrapped: bool, inside: impl FnOnce(&mut Self)) {
    fn part(&mut self, ast: &Ast, op: &Head, text: &str, from: Span) {
    fn pat(&mut self, p: &Pat, atom: bool, binds: &mut Vec<(BinderId, u32)>) {
    fn pat_head(&mut self, con: &PatHead, from: Span) {
    fn path_of_a_line(&mut self, path: &str, passes: Option<&Passes>) {
    fn pattern_binder(&mut self, tok: TokIx) -> Option<(BinderId, u32)> {
    fn patterns(&mut self, pats: &[ArgPat]) {
    fn projected_from(&self, ast: &Ast, mut t: TmRef, most: usize) -> Option<(Head, Vec<String>)> {
    fn projections(&mut self, ast: &Ast, t: TmRef) {
    fn pun(&mut self, tok: TokIx) -> Option<(BinderId, u32)> {
    fn push(&mut self, kind: TokKind, text: Text) -> u32 {
    fn rank(&self, ast: &Ast, mut t: TmRef) -> Rank {
    fn record_pat(&mut self, labels: &Labels, ps: &[TuplePat], binds: &mut Vec<(BinderId, u32)>) {
    fn row(&mut self) {
    fn rw(&mut self, r: Rw) {
    fn says(&mut self, said: &str) {
    fn says_together(&mut self, lines: &[String]) {
    fn sealing_marks(&mut self, g: &Scoped) {
    fn shared_and_noted(&mut self, candidates: &[GlobalId]) -> String {
    fn shared_name(&self, candidates: &[GlobalId]) -> String {
    fn shared_texts(&self, candidates: &[GlobalId]) -> Vec<(String, bool)> {
    fn some_way(&self, g: GlobalId) -> Option<&str> {
    fn spelling(&mut self, g: GlobalId) -> String {
    fn spellings(&mut self) -> Vec<Arc<str>> {
    fn spine(&mut self, ast: &Ast, t: TmRef, ends: bool) {
    fn stands_at(&self) -> StandsAt {
    fn stands_for_an_action(&self, x: TokIx) -> bool {
    fn stands_in_the_way(&mut self, hiders: &[u32], hidden: Option<u32>) {
    fn statement<'x>(&self, ast: &'x Ast, t: TmRef) -> Option<(Statement<'x>, &'x Head)> {
    fn takes_the_dot(&mut self, ast: &Ast, mut t: TmRef) -> bool {
    fn telescope(&mut self, ast: &Ast, binders: &[Binder], of: Telescope) {
    fn the_type_with_no_field(&mut self, from: Span) {
    fn tm(&mut self, ast: &Ast, t: TmRef, want: Want, ends: bool) {
    fn tubes(&mut self, ast: &Ast, tubes: &[Tube]) {
    fn tuple_pat(&mut self, p: &TuplePat, binds: &mut Vec<(BinderId, u32)>) {
    fn tuple_pats(&mut self, ps: &[TuplePat], binds: &mut Vec<(BinderId, u32)>) {
    fn ty(&mut self, ast: &Ast, t: TmRef, want: Want, ends: bool) {
    fn type_head(
    fn under(&mut self, dim: TokIx, inside: impl FnOnce(&mut Self)) {
    fn unfolded(&mut self, g: GlobalId, from: Span) {
    fn unfolding_line(&mut self, g: &Scoped) {
    fn unhide(&mut self, name: &str, behind: Option<u32>) -> Vec<u32> {
    fn uses(&mut self, no: u32, from: Span) {
    fn uses_as(&mut self, no: u32, from: Span, what: Mark) {
    fn variable_of_a_formula(&mut self, id: BinderId, from: Span) {
    fn was_a_statement<'x>(
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
    fn whole(&self, ast: &Ast, t: TmRef) -> Option<About> {
    fn whole_path_of(&mut self, g: GlobalId) -> String {
    fn word(&mut self, kind: TokKind, text: Text) {
    fn writes_what_waits(&mut self, next: &[ModuleId]) {
    fn written(&mut self, name: &str, what: Mark, from: Span) {
    fn written_above(&self, name: &str) -> bool {
    for (module, given) in header.stated {
    for (module, name) in &mut names {
    for module in modules.chain(together.iter().map(|row| &row.module)) {
    for w in &wanted {
    for w in &wanted {
    for w in (wanted.iter()).filter(|w| w.looked_up && !w.rest.contains('.')) {
    format!(
    format!(
    format!(
    format!("{what} does not read back as it stands here (no verdict changes): {said}")
    from: Span,
    further: bool,
    gave_out: Option<&'static str>,
    generated: bool,
    given: Vec<(GlobalId, usize)>,
    Global(Arc<str>),
    Group {
    Head,
    head: Head,
    header: &'a Header<'a>,
    header: &Header<'_>,
    header_goes_on: bool,
    heads_a_term: bool,
    Helper,
    home: Home,
    id: ModuleId,
    if let Some(rounds) = ROUNDS_IN_THIS_TEST.get() {
    Infix(Arc<str>, Operator),
    Is(Stands),
    is_under_the_line: bool,
    Items(Vec<(GlobalId, String, String)>),
    Items,
    joins: bool,
    kind: Option<antt_ide::TokenKind>,
    kind: TokKind,
    Label,
    label: bool,
    label: Option<TokIx>,
    labels: Vec<String>,
    LamBinder, LetPat, Level, Passes, Pat, PatHead, Tm, TmRef, Tube, TuplePat,
    last: Option<DeclSort>,
    layer: Layer,
    LeftOut(String, &'static str, Option<Vec<ModuleId>>, Vec<String>),
    LeftOut,
    let all = filled.iter().filter(|f| **f).count();
    let at_an_end = |open: bool, place: Option<&bool>| usize::from(open && place == Some(&true));
    let at_the_ends = at_an_end(name.starts_with(antt_text::atoms::HOLE), filled.first())
    let closed =
    let fixity = Fixity {
    let free = |it: &String| !taken(it) && !parts_of(it).any(taken);
    let modules = behind.iter().map(|w| &w.module);
    let mut behind: Vec<&Wanted> = Vec::new();
    let mut c = Choice {
    let mut named: Vec<_> = named.collect();
    let mut names: std::collections::BTreeMap<&str, String> = Default::default();
    let mut spellings = (0..).map(|k| each_part_primed(name, k));
    let name = crate::names::shown(name);
    let name = crate::names::shown(name);
    let named = behind.iter().filter(|w| !names[&*w.module].is_empty());
    let named = candidates.iter().map(|c| (name_in_a_place(row, *c), *c));
    let named = in_order(row, candidates).into_iter();
    let of = row(g);
    let one_line = refusal.split_whitespace().collect::<Vec<_>>().join(" ");
    let open_ended =
    let piece = |piece| match piece {
    let prime = primed_at("", k);
    let refusal = refusal
    let respelled: Vec<String> = respelled.iter().map(shown).collect();
    let said = match one_line.char_indices().nth(MOST_OF_A_REFUSAL) {
    let shown = |(built, written): &(Arc<str>, Arc<str>)| {
    let spellings = MOST_PRIMES + names.len();
    let together = together.iter().map(|row| {
    levels: Vec<(Arc<str>, PlaceId)>,
    levels: Vec<u32>,
    Line,
    line_begins: (usize, usize),
    lines: Vec<Line>,
    list_from: usize,
    Local(PlaceId),
    Local,
    Mark(u32),
    marks: Vec<Marked>,
    marks_of: std::cell::RefCell<(usize, Vec<u8>)>,
    match instance {
    match k {
    match of.kind {
    match open_ended && atoms::alternates(name) {
    match parts_of(name).next() {
    Member { private: bool },
    Member,
    met: TextSet<String>,
    minted: &'a [(TokIx, GlobalId)],
    Module(Arc<str>),
    Module(String),
    Module,
    modules: TextSet<String>,
    MOST_ROUNDS
    mut wanted: Vec<Wanted>,
    name: Arc<str>,
    named
    named.sort_by(|a, b| a.0.cmp(&b.0));
    names_what_unfolds: bool,
    next_is: Option<About>,
    next_kind: Option<antt_ide::TokenKind>,
    No,
    node: Option<(u32, TmRef, bool)>,
    noted: Noted,
    NotRead,
    Nowhere,
    Of(u32),
    of_blocks: std::ops::Range<usize>,
    of_opened: Vec<u32>,
    OfARecord,
    OneOf(Box<[Arc<str>]>),
    open: Vec<u32>,
    Opened(TokIx),
    opened: Vec<(Opened, u32)>,
    opened: Vec<Opened>,
    Operand(Operator, Side),
    Operator(Operator),
    Operator::named("◌×◌", Some(fixity.for_the_printer()))
    operators: Map<GlobalId, (Arc<str>, Option<Fixity>)>,
    operators: std::collections::BTreeMap<Arc<str>, Option<antt_text::show::Fixity>>,
    Other,
    out: Printed,
    Own(Box<str>),
    p: &'a mut Printing,
    Parameter(BinderId),
    Parameters,
    parts: TextMap<String, u32>,
    parts: TextSet<String>,
    Pi,
    Place(PlaceId),
    Prefix,
    Prefix,
    prefix_alone: bool,
    Prelude,
    primed: bool,
    Projected,
    pub a_section_waits: bool,
    pub all: Vec<GlobalId>,
    pub alone_in_a_section: bool,
    pub alone_in_sections: Set<(GlobalId, Vec<bool>)>,
    pub applied: Applied,
    pub applied: bool,
    pub around: Option<&'a crate::elab::around::Around>,
    pub as_a_line: Option<u32>,
    pub at: Range<u32>,
    pub at: Span,
    pub available: std::sync::Arc<crate::scope::LoadedModules>,
    pub behind_its_type: bool,
    pub brings: Option<(String, GlobalId, GlobalKind, Option<Fixity>)>,
    pub by: GlobalId,
    pub children: Vec<crate::session::Child>,
    pub declared_at: Option<DeclaredAt>,
    pub field: Option<Arc<str>>,
    pub fixity: Option<Fixity>,
    pub fixity_of_a_field: &'a dyn Fn(GlobalId) -> Option<Fixity>,
    pub from: Span,
    pub gives: Gives,
    pub giving: Vec<Giving>,
    pub has_constructor: &'a dyn Fn(GlobalId, &str) -> bool,
    pub heads_a_whole_name: &'a dyn Fn(&str) -> bool,
    pub homes: std::sync::Arc<Map<crate::scope::FileId, String>>,
    pub in_a_section: bool,
    pub in_sections: Set<GlobalId>,
    pub in_the_way: Set<Early>,
    pub incomplete: bool,
    pub instance: bool,
    pub item: GlobalId,
    pub kind: GlobalKind,
    pub kind: GlobalKind,
    pub kind: Option<antt_ide::TokenKind>,
    pub leads_down: &'a dyn Fn(&str, &str) -> bool,
    pub leaf: crate::session::entry::UseLine,
    pub lines: Vec<Line>,
    pub looked_up: bool,
    pub looked_up: Set<GlobalId>,
    pub means: &'a dyn Fn(&str, GlobalId) -> bool,
    pub mod_lines: Option<std::sync::Arc<crate::session::tree::ModLines>>,
    pub module: (Arc<str>, String),
    pub module: Arc<str>,
    pub module: Arc<str>,
    pub module: Arc<str>,
    pub named: bool,
    pub of_prim: &'a dyn Fn(&str) -> GlobalId,
    pub operators: Set<GlobalId>,
    pub own: Option<u32>,
    pub own: TextSet<String>,
    pub parameters: Option<GlobalId>,
    pub parts: Vec<Part>,
    pub path: &'a dyn Fn(&str) -> String,
    pub pattern: bool,
    pub place: Arc<str>,
    pub places: Vec<Place>,
    pub private_links: Vec<String>,
    pub read_otherwise: Vec<(String, String)>,
    pub rest: String,
    pub rest: String,
    pub row: &'a dyn Fn(GlobalId) -> Row,
    pub shared: &'a [&'a (String, Vec<GlobalId>)],
    pub shared: Option<String>,
    pub shared: Set<(String, Vec<GlobalId>)>,
    pub shared_and_hidden: Set<Vec<GlobalId>>,
    pub shares_its_name: &'a dyn Fn(GlobalId) -> bool,
    pub shown: Vec<Shown>,
    pub shut: Set<GlobalId>,
    pub stack: antt_terms::StackBudget,
    pub stands: Stands,
    pub stands: Stands,
    pub stated: &'a [(&'a str, &'a str)],
    pub taken: &'a dyn Fn(&str) -> bool,
    pub text: String,
    pub through: Vec<(usize, String, String)>,
    pub tk: Toks<'a>,
    pub told: Option<Told>,
    pub types: Vec<Typed>,
    pub uses: Vec<crate::session::entry::UseLine>,
    pub ways: Vec<Way>,
    pub whole: Arc<str>,
    pub whole: Arc<str>,
    pub whole: Set<GlobalId>,
    pub whole_in_a_term: Set<GlobalId>,
    pub written: TextSet<String>,
    pub written_plain: Vec<String>,
    pub(crate) about: Option<About>,
    pub(crate) fn a_name_passes(&self) -> bool {
    pub(crate) fn again(&mut self, early: &Set<Early>, last: &Noted) {
    pub(crate) fn applies(&mut self, applied: &Applied) {
    pub(crate) fn begins(&mut self, home: Home, covered: &[String]) {
    pub(crate) fn brings(
    pub(crate) fn brings_applied(&mut self, name: &str, g: GlobalId, kind: GlobalKind) {
    pub(crate) fn does_not_read_back(&mut self, what: &str, refusal: &str) {
    pub(crate) fn done(mut self) -> Printed {
    pub(crate) fn ends(&mut self) {
    pub(crate) fn ends_early(&mut self) {
    pub(crate) fn ends_early(&mut self) {
    pub(crate) fn group(
    pub(crate) fn group(
    pub(crate) fn has(&self, name: &str) -> bool {
    pub(crate) fn headed(
    pub(crate) fn header(
    pub(crate) fn is_known_by_a_name_with_no_form_for(&self, g: GlobalId, filled: &[bool]) -> bool {
    pub(crate) fn join_with_the_bounds(&mut self) {
    pub(crate) fn left_out(
    pub(crate) fn left_out(&mut self, what: &str, why: &str) {
    pub(crate) fn left_out_under(&mut self, under: Option<&[ModuleId]>, what: &str, why: &str) {
    pub(crate) fn matches(&mut self, name: &str, marked: bool) {
    pub(crate) fn module_line(
    pub(crate) fn name(&self) -> &str {
    pub(crate) fn names_bound(&self, stack: antt_terms::StackBudget) -> TextSet<String> {
    pub(crate) fn not_taken(
    pub(crate) fn noted(&self) -> &Noted {
    pub(crate) fn operator_of_its_own(&self, g: GlobalId, filled: &[bool]) -> Option<&str> {
    pub(crate) fn parameters_first(
    pub(crate) fn says(&mut self, words: &str) {
    pub(crate) fn says_after_all(&mut self, said: &[String]) {
    pub(crate) fn shares_its_operator(&self, g: GlobalId) -> bool {
    pub(crate) fn spelled_by_group(&mut self) -> Vec<Vec<String>> {
    pub(crate) fn strikes(&mut self, struck: &TextSet<String>) {
    pub(crate) fn terms_given(&self) -> Vec<(GlobalId, Vec<ModuleId>, GlobalId)> {
    pub(crate) fn the_whole_does_not_read_back(&mut self, said: &OfTheWhole) {
    pub(crate) fn toks(&self) -> Toks<'_> {
    pub(crate) fn under_the_line(&self) -> (Option<(u32, bool)>, bool) {
    pub(crate) fn want_a_name(&self, far: &dyn Fn(GlobalId) -> bool) -> Vec<(GlobalId, Passes)> {
    pub(crate) fn will_declare(&mut self, names: impl Iterator<Item = String>) {
    pub(crate) fn write_out_what_names_pass(
    pub(crate) fn writes(&mut self, g: GlobalId, text: &str) {
    pub(crate) fn writes_together(&mut self, rows: &[(Together, Option<String>)]) {
    pub(crate) label: Option<TokIx>,
    pub(crate) static NO_LINE_IS_PUB_IN_THIS_TEST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(crate) static ROUNDS_IN_THIS_TEST: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    record: Option<(u32, Vec<u32>)>,
    Refused(String),
    Refused(String),
    renamed: Map<GlobalId, Arc<str>>,
    respelled: Set<Early>,
    respelled: Vec<(Arc<str>, Arc<str>)>,
    rows: &'a Rows<'a>,
    Said(Vec<String>),
    said: Vec<String>,
    said: Vec<String>,
    scope: Vec<(Option<BinderId>, u32)>,
    ScopedKind, Toks,
    Section(Box<str>, Operator, bool, bool),
    seen_by_other_groups: bool,
    Sequence,
    shared: Vec<(GlobalId, String)>,
    skip: u32,
    sorts: Vec<Option<DeclSort>>,
    spares_parentheses: bool,
    spelled: TextSet<String>,
    spelled_by_group: Vec<Vec<String>>,
    spellings.find(free).expect("they have no end")
    Spine,
    src: String,
    stands: Stands,
    Stands::OneOf(named.map(|(name, _)| name).collect())
    Still(String, String),
    struck: TextSet<String>,
    Tail,
    taken: TextSet<String>,
    text: Text,
    texts: Vec<(GlobalId, String)>,
    Then(TmRef, TmRef),
    Times,
    together: &[Together],
    together: Vec<(Together, Option<String>)>,
    tok: TokIx,
    toks: Tokens,
    under_the_line: [Vec<(Leaf, bool)>; 2],
    unreadable: Option<String>,
    Unwritten,
    Uses(u32),
    waiting: Vec<Waiting>,
    wanted.sort_by(|a, b| (&a.whole, &a.place).cmp(&(&b.whole, &b.place)));
    what: Mark,
    word: u32,
    words: Vec<Word>,
    Written,
    Written,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    };
    };
    };
    };
    };
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[non_exhaustive]
) -> (Vec<Line>, Texts) {
// ------------------------------------------------------------------------------- the module's state
// ------------------------------------------------------------------------------- the print's own lines
// ------------------------------------------------------------------------------- what is kept until the module is filled
// ------------------------------------------------------------------------------- what the walk makes
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! ([`Printing::group`]). It does so again where the module cites what its header brings no name for. The first time tells which items those
//! and where the print reads back, as it is meant to, and where not yet.
//! are, and every name of the module's own ([`Noted`]); `use` lines are chosen for them ([`lines`]). And again where a name that one group wrote stands
//! as a text of antt's surface language, with places. docs/printing-what-was-built.md has the design, what is promised of the bytes,
//! Every name is held against what a reader of the print finds where it stands ([`Layer`], [`Pen::unhide`], [`Pen::a_row_hides`]).
//! in the way of a later group's ([`Printing::again`]). The last time is the print.
//! It is made when a person asks ([`crate::session::print_modules`]), and nothing in antt goes by it. The entry that fills the module
//! of what. That printer lays them out ([`crate::fmt::laid_out`]). It breaks the lines as it does a file's.
//! The print of a module that a host built: the groups that it submitted through the surface builder ([`crate::build`]), written
//! The walk makes no text. It makes what `antt fmt`'s printer takes: tokens, and the side table that says which brackets are groups
//! then keeps each group that has passed the session's check, whatever its verdict ([`Kept`]). That check is what makes a group safe to
//! walk here. When the module has been filled the entry prints what it kept: the header ([`Printing::header`]), then each group
///
///
/// (`tools/nesting-floor`: under 70,000 calls in one another). By what four nested forms took a level in the dev profile,
/// [`giving_way`], but part by part also for a name such as `⟦◌⟧`.
/// [`MOST_ROUNDS`], or a test's own number.
/// [`Printing::stands_at`]
/// `name`, `name'`, `name''`, `name'3` and so on: what a name that has to give way is respelled as.
/// A `module _` block that stands open, with what its header bound.
/// A `use` line that a print has and its module does not state.
/// A binder, a level parameter, a name that the group declares, or a name that an `open` line brings.
/// A built module as a text, and what the names in that text stand for.
/// A leaf of a `use` line, with what it brought.
/// A leaf of the print's own: `use path [as rename]`.
/// A line on a group that is left out ([`Printing::left_out_under`]): the group's blocks, the host's comment on the group, the line.
/// A name that an `open` line in force brings.
/// A name that one group's walk writes and that is in view in later groups' walks. Those cannot respell it: only a further walk over the module can.
/// A name under which the tree has several constructors, for the type to decide, is brought for each of them, `from lib.A use nil` and `from lib.B use empty as nil`; where the name
/// A place of a print: its number in [`Printed::places`].
/// A statement of a `do` block that has statements after it ([`Pen::was_a_statement`]).
/// a walk that deep takes under 80 MiB of stack.
/// A word's text.
/// An item of another module that a print is to have a name for, with the best path by which a `use` line of the module can come to it.
/// An item, what its name passes, the text that means it so, and its fixity as an operator.
/// An operator that the tree applies is brought bare, `from lib.M use ◌+◌`, so that it can stand in operator form, if its name and the parts of its
/// and not on what was built: on the stack that the session was given, on how much of it the host had used, and on the build of antt.
/// behind its module's name. (Applied alone as an operator it is written in operator form, which a reader takes for them all: that group comes to its prefix form, [`How::Prefix`].) One of
/// Chooses the `use` lines that a print has beside those that its module states, so that each of `wanted` has a short name in it. It gives the
/// Constructors that the tree has under one name, and the path to a row that denotes just these.
/// gets a line at the print's end.
/// How a place names the item `g`: by its whole name. A constructor's is written behind its data type's, `lib.M.List.[]`, since two data
/// How an application of an operator is written ([`Pen::op_shape`]).
/// How deep a group's print may nest: terms, patterns, levels, cofibrations and `where` blocks in one another. It is counted, so that
/// How items, and constructors that share a row, are written under the print's own lines.
/// How many characters of a reader's refusal a line of the print shows ([`Printing::does_not_read_back`]).
/// How many spellings are tried for an operator's name ([`with_its_parts_primed`]), and for a module's beside those that other modules have taken.
/// How many walks over a module may follow the first ([`Printing::again`]).
/// How many words a group's print may have. (A tree may share a term between places, and a text writes it out at each.)
/// How much may stand bare where a term is wanted.
/// How often a module's print is written, read by antt's own scope checker, and written again otherwise ([`How`]). What is still read otherwise after the last time
/// How the print writes names that pass levels or terms.
/// in which its maker found them, which may be that in which the session loaded their modules.)
/// In which of the layers that a reader looks a bare name up in a [`Bound`] lies, in the reader's order: whatever lies in an earlier layer is found first, and
/// is not free, under the next spelling that is, an operator's name primed part by part, `from lib.A use nil as nil'` and `from lib.B use empty as nil'`. One of them that is cited alone is still written
/// least is filled, and what is filled stands at the open ends of the name alone ([`Pen::op_shape`]).
/// lines, in the order of their paths, and how each item is then written.
/// module's name: the one that a stated line gives it, since a header names a module once (none, if that name passes levels); else the one that `use lib.M` brings, the last name of
/// name are free; of two that are spelled alike, the one whose whole name comes first. One whose name is not free, and of which the tree has a section, is brought under
/// name as it was built.
/// One name of a [`Printed::text`]. A dotted name is one place, and each part of an operator is one.
/// primed part by part, `◌+'◌`: `◌+◌'` would be a second operator whose first part is `+`, with no fixity, and with both in scope a reader refuses `a + b`.
/// that name with each of its parts primed, `from lib.M use ◌+◌ as ◌+'◌`: a section can be written in no other form than the operator's. Every other item is written behind its
/// The `k`-th of [`primed`].
/// The `k`-th spelling of [`primed`] for `name`. The prime stands at the end: `x'`. An operator's name that begins or ends with a hole is
/// The bracket that opens an implicit binder, argument or pattern.
/// The built-in `×` as an operator.
/// The constructors `candidates`, which share a bare name, in the order of the names that places give them. (A tree has them in the order
/// The first spelling of `name` that is free, with each of its parts; an operator's name is primed part by part.
/// The line above the `use` lines that a print has and its module does not state.
/// The line that stands for a definition which lists terms for a module ([`crate::build::Group::arguments`]): `from M t̄ use f, g as g'`, or `use M t̄ as N`.
/// the module's path, or that name primed if it is not free, `use lib.M as M'`.
/// The operator's name `name` with the `k`-th spelling of [`primed`] for each of its parts: `◌+'◌`, `if'◌then'◌else'◌`.
/// The print of one module in the making.
/// The variables that a `module _` block's header binds ([`Pen::block_header`]): each one's id, its entry of [`Pen::bound`], whether text finds it by its spelling, and its
/// The walk over one group, or over a header.
/// The words of the line above the record `name`, some of whose parameters the print spells otherwise than they were built ([`Pen::finish`]): each as built, and as written.
/// The words of the line that says that `what` does not read back as it stands in the print, with the reader's own words, cut short.
/// Those of `together` are written behind their row's module instead, `F.nil`.
/// types of a module may share a constructor's name.
/// What [`lines`] goes by, beside the items.
/// What [`lines`] has chosen so far.
/// What a bare name stands for that the constructors `candidates` share.
/// What a line at the end of a print says of the text as a whole.
/// What a name in a print stands for.
/// What a walk leaves of each of its [`Bound`]s: how it is spelled, and its place.
/// What a walk over a module tells whoever chooses `use` lines for its print ([`lines`]).
/// What a whole name is written behind where its first name is hidden.
/// What a word, or a stretch of one, stands for, until the places are made.
/// What an author's `do` block looked up is brought bare too, `from lib.M use ◌>>=◌`, so that the block can be written as one.
/// What an entry keeps of a module that is to be printed, while the module is filled.
/// What came of writing a group.
/// What comes with each group: the table that its names are in, the session's rows, and the stack of the thread.
/// What is chosen hangs on what is handed over alone, and not on the order of `wanted`.
/// What kind of text a term is written as.
/// What stands at one place of a print.
/// What such a line brings.
/// What the loader tells a scope checker of a module's surroundings, as far as it bears on a built module's header.
/// What the print does with a group. Each is written at first; what antt's own scope checker then makes of the text decides ([`Net`]).
/// What the printer asks of the session about a row.
/// Where a [`Bound`] is bound or declared.
/// Where a bare name of the module's comes from. Of two of one spelling a reader finds the one that comes later in this order; constructors from one place share the spelling.
/// Where a group stands, which decides the marks that it takes.
/// Where an item is declared.
/// whether a group is too deep hangs on the group alone. It lies above what antt can admit on its own stack of 1 GiB
/// Whether a text can use `name` in operator form: it is an operator's name, and has a fixity or needs none.
/// Whether the operator's name `name` has a form for an application of which these places are `filled`: it has as many places; and if one is open, so that the form is a section, one at
/// which the tree has a section by itself is brought under a name of its own besides, `from lib.A use ◌∙◌ as ◌∙'◌`, if it is another module's and no stated line gives it one that can write the section.
/// Whose binders a telescope is ([`Pen::telescope`]).
/// Why a group is left out for the sake of constructors that share a name ([`Pen::constructor`]).
/// Why a group is left out for which the stack ran out before the print's own bounds were met. Alone of the reasons it hangs on the run,
/// Why a group is left out in which `name` is hidden by a nearer name of that spelling which cannot be respelled ([`Pen::uses_as`], [`Pen::written`]).
/// Why a group is left out in which a level is raised by more than one numeral of a text says ([`Pen::level`]).
/// Why a group is left out that [`Pen::applied_line`] cannot write.
/// Why a group is left out that binds `name` where a `module _` block around it has an implicit parameter of that name too ([`Pen::joins_the_blocks`]).
/// Why a group is left out that has more than [`MOST_WORDS`].
/// Why a group is left out that holds a section which the print cannot write as one where it stands ([`Pen::op_app`]).
/// Why a group is left out that nests deeper than [`MOST_DEEP`], or whose lines would be indented further than `antt fmt` goes.
/// Why an `open` line is left out in whose value a hole stands ([`Pen::open_line`]).
/// within a layer what came into view last (`scope/plain_names.rs`, `Scoper::named_spelled`). Behind them all lie the module's earlier declarations and what its header brings.
const A_HOLE_IN_A_USE: &str =
const A_HOLE_IN_AN_OPEN: &str =
const A_LEVEL_PAST_THE_GRAMMAR: &str =
const A_SECTION_THAT_IS_NOT_WRITTEN: &str = "it holds an operator with a place left open, a section, which this print cannot write here: the operator has no fixity, or cannot be written by its bare name here; or every place is open, or a place that is filled is not at an end of the name";
const MOST_DEEP: u32 = 100_000;
const MOST_OF_A_REFUSAL: usize = 160;
const MOST_PRIMES: usize = 64;
const MOST_WORDS: usize = 1 << 24;
const NO_MODULE_LINE: &str = "it takes the parameters of the file's `mod … where` line, and this print has no such line for it";
const NO_SHARED_NAME: &str = "no name here means each of the constructors that share a name in it, and that name means something else here";
const NO_USE_LINE: &str =
const THE_PRINTS_OWN: &str =
const TOO_DEEP: &str = "it nests too deeply to print";
const TOO_LONG: &str = "it is too long to print";
enum Layer {
enum Mark {
enum OpShape {
enum Rank {
enum Standing {
enum Statement<'x> {
enum Telescope {
enum Text {
enum Want {
enum Where {
fn another_record(name: &str, respelled: &[(Arc<str>, Arc<str>)]) -> String {
fn does_not_read_back(what: &str, refusal: &str) -> String {
fn each_part_primed(name: &str, k: usize) -> String {
fn giving_way(name: &str, k: usize) -> String {
fn hidden(name: &str) -> String {
fn in_order(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Vec<(Arc<str>, GlobalId)> {
fn leaf(path: String, rename: Option<Name>) -> crate::session::entry::UseLine {
fn opener(instance: bool) -> TokKind {
fn primed_at(name: &str, k: usize) -> String {
fn times() -> Operator {
fn twice_in_one_telescope(name: &str) -> String {
fn with_its_parts_primed(name: &str, k: usize) -> String {
impl Applied {
impl Choice<'_> {
impl Eq for Place {}
impl Kept {
impl Line {
impl PartialEq for Place {
impl Printing {
impl<'a> Pen<'a> {
mod net;
mod types;
pub enum Stands {
pub struct DeclaredAt {
pub struct Place {
pub struct PlaceId(pub u32);
pub struct Printed {
pub use types::{Shown, Typed};
pub(crate) const BEHIND_PACKAGE: &str = "package.";
pub(crate) const MOST_FURTHER_WALKS: usize = 4;
pub(crate) const MOST_ROUNDS: usize = 8;
pub(crate) const OUT_OF_STACK: &str = "the stack ran out on this run, which is no fault of the group; a run with more stack may print it";
pub(crate) enum Early {
pub(crate) enum Gives {
pub(crate) enum Held {
pub(crate) enum How {
pub(crate) enum OfTheWhole {
pub(crate) enum Part {
pub(crate) enum Source {
pub(crate) fn first_free(name: &str, taken: &dyn Fn(&str) -> bool) -> String {
pub(crate) fn has_a_form_for(name: &str, filled: &[bool]) -> bool {
pub(crate) fn in_force(name: &str, fixity: Option<Fixity>) -> bool {
pub(crate) fn lines(
pub(crate) fn most_rounds() -> usize {
pub(crate) fn name_in_a_place(row: &dyn Fn(GlobalId) -> Row, g: GlobalId) -> Arc<str> {
pub(crate) fn one_of(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Stands {
pub(crate) fn primed(name: &str) -> impl Iterator<Item = String> + '_ {
pub(crate) struct Applied {
pub(crate) struct Giving {
pub(crate) struct Header<'a> {
pub(crate) struct Kept {
pub(crate) struct Line {
pub(crate) struct Noted {
pub(crate) struct Printing {
pub(crate) struct Row {
pub(crate) struct Rows<'a> {
pub(crate) struct Together {
pub(crate) struct Told {
pub(crate) struct Wanted {
pub(crate) type Texts = (Vec<(GlobalId, String)>, Vec<(Together, Option<String>)>);
pub(crate) type Way = (GlobalId, Passes, String, Option<Fixity>);
pub(crate) use net::comparable;
pub(crate) use net::{AsBuilt, Kind, Listed, Net, REFUSES_IT, THE_MODULE, tables_differ};
pub(crate) use types::{Items, color_of};
struct Block {
struct Bound {
struct Choice<'a> {
struct Marked {
struct Opened {
struct Pen<'a> {
struct Word {
thread_local! {
type Leaf = (crate::session::entry::UseLine, Stands);
type Parameters = Vec<(BinderId, u32, bool, Arc<str>)>;
type Settled = Vec<(Arc<str>, Option<PlaceId>)>;
type StandsAt = ((usize, usize), usize, Option<DeclSort>, Vec<Waiting>);
type Waiting = (Vec<ModuleId>, Vec<String>, String);
use antt_text::atoms::{self, Piece};
use antt_text::show::{Home, Operator, Place as Side, Spelling, Step, first_name};
use crate::ast::{
use crate::cst::Assoc;
use crate::elab::{About, parts_of};
use crate::fmt::{Ann, DeclSort, GroupAnn, Sep, TokAnn};
use crate::hash::{Map, Set, TextMap, TextSet};
use crate::names::Name;
use crate::scope::{
use crate::session::entry::LeafForm;
use crate::session::PRIM_PREFIX;
use crate::span::Span;
use crate::token::{ESCAPE_CLOSE, ESCAPE_OPEN, Rw, TokIx, TokKind, Token, Tokens};
use std::ops::Range;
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
};
};
