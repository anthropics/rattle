







































































































                                        .is_some_and(|rows| rows.iter().any(mentioned))
                                    .is_some_and(|it| s.mentions.contains(&it))
                                    || (blanks.by_site.get(&site(r)))
                                    || own(r) && bound(r)
                                "`{word}`, which would mean something else once it is written"
                                .show_or_decline((self.base, &self.names), Declined::Name(why));
                                matches!(r.kind, Field | LevelParam | Module | Tactic)
                                || kernel_name(blanks.base, g.kernel)
                                || s.filled.written.iter().flatten().any(|it| named(it, r))
                            "in filling in its solution; try a larger --step-limit".into(),
                            (self.all[b])
                            );
                            .extend(cases.cases.iter().map(|c| (cst.expr_span(toks, c.lhs), ())));
                            let why = format!(
                            matches!(g.kernel, KernelRef::Field(_))
                            seen.push(b);
                            self.failed(b, how, Some(word));
                            self.piece_at(r.site.span.start).is_some()
                            self.rewritten.push(b);
                            w.variables.contains(v) && site(r).1 == *binder
                            || candidates.iter().any(|r| {
                            })
                        " (".into(),
                        "(".into(),
                        ")".into(),
                        "there is no kernel item of the declaration to compare an edit with",
                        (a, b) = (x.to_vec(), y.to_vec());
                        (o.site.file, o.site.span.start, o.kind) == (site(c).0, site(c).1, c.kind)
                        )
                        ..
                        .collect();
                        .collect();
                        .find(|k| !before.same(w, *k))
                        .flat_map(|(_, o)| o.iter().copied())
                        .flat_map(|e| edited.within(e.span))
                        .join(self.cst.expr_span(self.toks, *body));
                        .push((self.cst.expr_span(self.toks, *lhs), ()));
                        .push((self.decl_span(id), top.unwrap_or(n).to_string()));
                        .unit(edited.original(e.span.start))
                        .unwrap_or(usize::MAX),
                        .unwrap_or_default();
                        // (what was wrong is the text as it was before)
                        0,
                        0,
                        0,
                        0,
                        0,
                        _ => None,
                        at.end - at.start,
                        at.start,
                        atoms.extend(scrut.iter().chain(motives.iter().flat_map(|it| &it.1)));
                        between.end,
                        between.start,
                        braces,
                        candidates.iter().all(|r| own(r) && site(r).1 == binder)
                        cases,
                        close.into(),
                        continue;
                        Declined::Limit(
                        Declined::Unsolved
                        f.site.start <= at && at < syntax.end(&items[*i])
                        false => out.push((guilty, word)),
                        false => |_, _| false,
                        front.iter().partition(|b| !suspects.contains(b));
                        gone,
                        if !seen.contains(&b) {
                        if !self.rewritten.contains(&b) {
                        KernelRef::Def((names.twin)(d).map_or(d, |(h, _)| h))
                        let (x, y) = front.split_at(front.len() / 2);
                        let bound = |r: &Resolution| {
                        let mentioned = |g: &&Global| {
                        let named = |(v, binder): &(String, u32), r: &Resolution| {
                        let owners = edited.owners(e.span).into_iter();
                        let s = &blanks.all[b];
                        let words = format!("in elaborating the edited file: {}", first_line(&why));
                        motives,
                        name.start,
                        named(out, t, name);
                        names.insert(toks.span(*t).start, (items.as_slice(), i));
                        Order::after(left + 1, 0, 0),
                        Order::after(length, 2, 0),
                        Order::before(0, 0, 0),
                        Order::before(0, 0, 0),
                        Order::before(length, 1, rank),
                        Order::before(length, 2, 0),
                        Order::before(right + 1, 0, 0),
                        owners.map(|b| (b, refusal(e), edited.word(e.span)))
                        patterns
                        put(piece(offset, 0, Order::after(length, 1, 0), ")".into()));
                        put(piece(open, 0, Order::before(length, 0, 0), "(".into()));
                        put_off.extend(set.extract_if(.., |b| self.goes_last(*b)));
                        roots.extend(given_by_a_line(base, d).filter(|_| met.insert(d)));
                        s.operator() == Some(word)
                        scrut,
                        self.all[b].declined = Some(Declined::Budget);
                        self.all[b].declined = Some(Declined::Limit(words));
                        Some(Item::Name(t)) if self.name(*t) == bare(name) => Some(*t),
                        span = span.join(self.decl_span(*last));
                        String::new(),
                        true => moved.push(at),
                        true => |_, _| true,
                        underscores.insert(toks.span(*t).start, items.len() == 1);
                        use ResKind::{Field, LevelParam, Module, Tactic};
                        w.text.clone(),
                        whole.end,
                        whole.start,
                        whole.start,
                        |c: &Resolution| self.piece_at(c.site.span.start).filter(|_| own(c));
                        }
                        }
                        };
                        };
                        };
                    && (old.iter().zip(candidates)).all(|(o, c)| {
                    (0..before.decls.len())
                    (None, None) => Err(Declined::Unsolved),
                    (None, None) => {
                    (None, None) if blanks.all[b].shown_for.is_none() => true,
                    (None, Some(binder)) => {
                    (None, Some(w)) => Ok(w.text),
                    (Some(m), _) => candidates.iter().any(|r| site(r) == m),
                    (Some(why), _) => Err(why),
                    (wh.as_ref()).map(|w| within(&w.items, Some(owner), Some(unit(name))))
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ..opts
                    .collect();
                    .expect("a thread")
                    .expect("the walk")
                    .filter(|(b, ..)| front.contains(b))
                    .find(|(name, _)| name == word)
                    .find(|(v, _)| w.variables.contains(v) && *crate::names::written(v) == *word)
                    .flat_map(|e| {
                    .into()
                    .is_some_and(|w| w.items.iter().any(|(_, i)| std::ptr::eq(*i, g)));
                    .items
                    .iter()
                    .join()
                    .map(|(_, binder)| *binder);
                    .map(|(_, g)| site_of(blanks.base, g));
                    .spawn_scoped(s, || Syntax::of(&text, &toks, &cst).regions.all.len())
                    .stack_size(256 << 10)
                    .take_while(|(d, t)| d == decl && t.starts_with(&prefix));
                    // (another's text has not failed: at its place it may serve)
                    // (one that has no place is given only with its declaration's or the file's)
                    // (only the operator's own token goes, with one space after it: a comment between
                    // (Or the operator whose argument it is, which its edit writes in front.)
                    // a variable of the blank's context is bound by the binder that the elaborator
                    // else the halves
                    // In a text as a goal shows it: a binder of the text's own, a variable that is an operator, or an item that the solution mentions.
                    // in two: those that the refused text holds and the others, if that parts them;
                    // knew it by
                    // the operands stays)
                    _ => return,
                    _ => {}
                    _ if f.blank == Blank::Underscore => f.site.start <= at && at < f.site.end,
                    at != unit && apart(at)
                    b.signatures.push(n);
                    between,
                    blanks.all[t] = s;
                    break;
                    break;
                    c.delete = p.delete;
                    c.insert.push_str(&p.insert);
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
                    decl,
                    declined: Some(Declined::Unadmitted(name.clone(), *status)),
                    delete: p.delete,
                    drop_declined(self, &mut groups);
                    drop_declined(self, &mut groups);
                    Failure::Refused(e.kind.clone(), first_line(&e.plain_words()))
                    filled: f,
                    for &b in guilty {
                    for (b, how, word) in guilty {
                    for b in tried(&groups) {
                    for b in tried(&groups) {
                    for set in g.waiting.iter_mut().chain([&mut g.held]) {
                    g.held.extend(front);
                    g.waiting.pop_front();
                    g.waiting.pop_front();
                    g.waiting.push_back(Vec::new());
                    g.waiting.push_front(a);
                    g.waiting.push_front(b);
                    guilty = edited.before(at);
                    guilty = tried(groups);
                    guilty,
                    home: at,
                    if a.is_empty() || b.is_empty() {
                    if let Some(last) = wh.as_ref().and_then(|w| w.items.last()) {
                    if let Some(open) = wrap {
                    if let Some(t) = head {
                    implicits: false,
                    insert: p.insert,
                    item.map(|(_, g)| *g).filter(|g| moves(g)),
                    Item::Coe { body: it, .. }
                    Item::Elim {
                    Item::Name(t) | Item::QName(t) => {
                    Item::Underscore(t) => {
                    K::Con(c, _) | K::PathCon(c, _) => KernelRef::Con(c),
                    K::DataTy(s, _) | K::Elim(s, _) => KernelRef::Sort(s),
                    K::Def(d, _) => {
                    K::RecordTy(r, _) => KernelRef::Record(r),
                    keeps_records: match self.by_records {
                    let (mut a, mut b): (Vec<usize>, Vec<usize>) =
                    let asked = (asked.0, what, false);
                    let at = s.filled.site;
                    let at = syntax
                    let close = if wrap { "))" } else { ")" };
                    let Expr::Seq(items) = self.cst.expr(*lhs) else {
                    let gone = name.end - name.start + u32::from(space);
                    let guilty: Vec<usize> = (candidates.iter().filter_map(taken_by))
                    let head = match items.first() {
                    let head = s.operator().unwrap_or_default().to_string();
                    let how = Failure::Refused(ElabErrorKind::Scope, String::new());
                    let left = between.start - whole.start;
                    let length = offset - s.filled.site.start;
                    let length = whole.end - whole.start;
                    let mut seen = Vec::new();
                    let mut span = (self.cst.expr_span(self.toks, *lhs))
                    let n = self.toks.declared(self.text, *name);
                    let n = self.toks.declared(self.text, *name);
                    let name: &str = sig.map_or("", |n| n);
                    let open = if wrap { format!("({head}") } else { head };
                    let owner = top.unwrap_or(name).to_string();
                    let right = whole.end - between.end;
                    let sig = (b.signatures.iter().rev()).find(|n| self.defines(items, bare(n)));
                    let space = syntax.text[name.end as usize..].starts_with(' ');
                    let span = (self.toks.span(*name)).join(self.cst.expr_span(self.toks, *ty));
                    let suspects: Vec<usize> = (errors.iter())
                    let taken_by =
                    made.insert(key, out.len());
                    match guilty.is_empty() {
                    mentions: Set::default(),
                    name,
                    NameAs::Whole
                    named(out, *name, n);
                    named(out, *name, n);
                    None
                    None
                    None => &after.decls,
                    None => all_same,
                    None => false,
                    offset: p.offset,
                    out.left_sides
                    out.names.push((self.toks.span(t), n.to_string()));
                    out.push((vec![b], word));
                    out.push(p);
                    out.regions
                    out.regions.push((span, owner.clone()));
                    out.regions.push((span, top.unwrap_or(n).to_string()));
                    out.units.push((self.decl_span(id), unit(n)));
                    out.units.push((span, unit(n)));
                    out.units.push((span, unit(name)));
                    place,
                    put(piece(
                    put(piece(
                    put(piece(
                    put(piece(
                    put(piece(
                    put(piece(
                    put(piece(
                    put(piece(offset, 0, Order::after(length, 0, rank), braces));
                    put(piece(whole.start, 0, Order::before(length, 0, 0), open));
                    qualified.push(source::key(g));
                    rank,
                    record_info: true,
                    return Ok(None);
                    s.declined = Some(Declined::Place(
                    s.declined = Some(Declined::Unadmitted(name.clone(), *status));
                    s.declined = Some(if f.at_a_limit {
                    self.all[b].declined = Some(Declined::Budget);
                    self.all[b].declined = Some(Declined::Budget);
                    self.all[other].written.take_if(|_| other != b);
                    self.failed(b, how, None);
                    self.failed(guilty[0], how, Some(word));
                    self.no_place(&clash, &mut groups);
                    self.no_place(&clash, &mut groups);
                    self.rewritten.push(other);
                    self.write(other);
                    session::try_check_gathering_by_need((path, text), &module, &mut *found, asked)
                    session_wanted: false,
                    shown_for: None,
                    Some(_) => (syntax.names.get(&f.site.start)).is_some_and(|(items, i)| {
                    Some(_) => report.map_or(&[][..], std::slice::from_ref),
                    Some(_) => verdict_same && unit_same(unit),
                    Some(Place::Operator { name, .. }) => name.start <= at && at < name.end,
                    Some(within(&x.items, b.top.clone(), b.under.clone()))
                    this.failed(b, how.clone(), Some(edited.word(at)));
                    types_within: Some(Span::at(text.len() + 1)),
                    unit: String::new(),
                    whole,
                    word.to_string(),
                    wrap,
                    written: None,
                    | Item::Com { cap: it, .. }
                    | Item::Hcom { cap: it, .. }
                    | Item::RecordUpdate { of: it, .. } => atoms.push(*it),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    } else {
                    })
                    }),
                    });
                    });
                    },
                    };
                    };
                "antt left it unsolved here, though the declaration checks; there is nothing to write"
                "with it written out the file does not elaborate as before; leave it as it is".into()
                "written as `{text}` it is refused (the file as it stands is not in doubt): {words}"
                "{} is not admitted ({}{}), so an edit has nothing to be compared with; mend what `antt check` reports, or if that is a limit raise --step-limit",
                && antt_text::names::numbered_by_antt(&d.name)
                && own(&d.name).is_some()
                && tried(&groups).iter().any(|b| self.all[*b].decl.is_none())
                (
                (_, Some(name)) => syntax.owner(f.site.start) == Some(name),
                (None, _) => true,
                (s.ask(), s.place.map_or(s.filled.site, |_| Span::default())),
                (self.caught).extend(caught.map(|(module, c)| (module.to_string(), c.clone())));
                (self.held.check((path, text), of, at, &asked)).unwrap_or_else(|| {
                (Some(at), None) => match place {
                )
                ),
                *files.get(&r.site.file).unwrap_or(&r.site.file),
                *k += 1;
                .check(&edited.text, Gather::Names)
                .collect();
                .entry(unit_of(&rest, &in_blocks).to_string())
                .filter(|(_, g)| !g.waiting.is_empty())
                .filter(|c| c.stopped.is_none());
                .filter(|w| before.same_shape(w));
                .flat_map(|(_, g)| g.held.iter().copied());
                .get(d.0.as_str())
                .is_some_and(|(_, (items, i))| at < self.end(&items[*i]))
                .is_some_and(|j| unadmitted(before.decls[*j].1));
                .lookup(crate::elab::twin::wrapper_name(&c.globals.def(d)?.name)?)
                .map(|(key, _)| key.clone())
                .ok()
                .or_default()
                .or_else(|| rows_by_name.get(f.of.as_str()));
                .push((rest, digest));
                // (a text that does not parse costs no elaboration, so these are counted apart)
                // (an implicit that the text does write: a metavariable was made for it ahead of
                // (an insertion moves what follows it on its line, and with that the layout)
                // (an item that belongs to no declaration: as if the last one had moved)
                // (no name holds a NUL, so no other item has the new name)
                // (not judged: a function under it moved, which may be all that moved it)
                // (not judged: something before it was refused)
                // (not judged: the refusal lies in another unit that has something on trial)
                // (recording gives the names; the span lies past the end, so no type is printed)
                // (the check is a comparison of items: where there is none, it would pass anything)
                // (two names may begin at one place: on a `use` line, the module's part of a path and the whole path)
                // (what goes in at one place is one change)
                // a name of the unedited text means what it meant
                // its argument)
                // the units under this one that have something on trial
                0,
                _ => changes.push(Change {
                _ => NameAs::Unwritable,
                _ => {}
                _ if f.solution.is_none() && s.declined.is_none() => {
                aside = groups.split_off(&(Some(0), String::new()));
                ask: s.ask(),
                at += 1;
                at += 1;
                at: s.filled.site,
                at_a_limit,
                at_a_limit: false,
                binder: ImplicitBinder::default(),
                binder: s.filled.binder,
                blank: Blank::Underscore,
                blank: s.filled.blank,
                blanks.all.push(State {
                blocks: Default::default(),
                bound_as: Vec::new(),
                break;
                by_lines: Vec::new(),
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
                decl,
                Decl::Data(crate::cst::DataDecl { name, .. })
                Decl::Def { lhs, body, wh, .. } => {
                Decl::Fixity(_)
                Decl::Mutual(x) | Decl::Module { body: x, .. } => {
                Decl::Sig { name, ty, .. } => {
                declined: None,
                delete,
                drop_declined(self, &mut groups);
                drop_declined(self, &mut groups);
                drop_declined(self, &mut groups);
                drop_declined(self, &mut groups);
                drop_declined(this, groups);
                ElabErrorKind::ResourceLimit | ElabErrorKind::KernelRejected(ResourceLimit),
                Err(clash) => {
                Err(clash) => {
                Err(why) => s.declined = Some(why),
                Err(why) => {
                false => decl.is_none_or(|k| k <= bad),
                filled: f.clone(),
                first_of.insert(key, last);
                for b in guilty {
                for b in held {
                for b in waiting.flatten().chain(put_off.drain(..)) {
                for g in groups.values_mut() {
                format!("it contains {what}, and `antt info` found no text for it that elaborates as before")
                furthest
                furthest = furthest.max(s.end);
                g.waiting[0].push(b);
                going.partition(|b| self.all[*b].shown_for.is_some());
                groups.append(&mut aside);
                head: None,
                home: syntax.declaration_of(f.site.start).unwrap_or(f.site.start),
                id = *inner;
                if !guilty.is_empty() {
                if !right {
                if !same {
                if *status == Status::Skipped { ": it uses a definition with a hole or an error" } else { "" }
                if g.waiting.is_empty() {
                if guilty.is_empty() {
                if guilty.is_empty() {
                if n == &*crate::names::written(&f.binder.name) {
                if name.is_empty() { "a declaration of the file".into() } else { format!("`{name}`") },
                if put_off.is_empty() {
                if rank(&s) < rank(&blanks.all[t]) {
                if report.is_some_and(|r| r.errors.first().is_some_and(elsewhere)) {
                if report.is_some_and(|r| r.status == Status::Skipped) {
                if same {
                if seen == explicit && position(n).is_none_or(|p| p > rank) {
                if self.all[other].declined.is_none() && names_it {
                if top.is_none() {
                if unparsed > UNPARSED {
                if verdict_same && inner.any(|(_, t)| !unit_same(t)) {
                implicits: false,
                insert,
                let (of, at) = ((&*module, &mut *found), (&said, &Default::default()));
                let (said, asked) = (crate::ide::said_of(path), (opts, false, what));
                let apart = |u: &str| on_trial.contains(&(*decl, u.to_string()));
                let as_long = |r: &&Resolution| r.occurrence.end - r.occurrence.start == long;
                let at = self.original(occurrence.start);
                let binder = (blanks.all[b].filled.written.iter().flatten())
                let bound_as = self.filled.bound_as.get(l as usize);
                let caught = checked.all_caught().into_iter();
                let elsewhere = |e: &crate::elab::error::ElabError| {
                let errors = Vec::from_iter(reports.iter().flat_map(|r| &r.errors));
                let from = before.partition_point(|r| r.occurrence.start < at);
                let g = groups.entry((s.decl, s.unit.clone())).or_default();
                let guilty: Vec<(usize, Failure, &str)> = (errors.iter())
                let how = errors.first().map_or(Failure::Otherwise, |e| refusal(e));
                let how = Failure::Refused(e.kind.clone(), first_line(&e.plain_words()));
                let how = Failure::Refused(ElabErrorKind::Parse, e.message.finding());
                let item = items.and_then(|w| w.items.iter().find(|(name, _)| name == word));
                let item = match node {
                let items = guilty.first().and_then(|b| self.all[*b].written.as_ref());
                let k = count.entry(of.to_string()).or_insert(0);
                let long = occurrence.end - occurrence.start;
                let meant = w
                let mut guilty = edited.owners(at);
                let mut inner = (on_trial.range((*decl, prefix.clone())..))
                let n = syntax.word(*name);
                let names_it = (self.all[other].written.as_ref())
                let old = &before[from..];
                let old = &old[..old.partition_point(|r| r.occurrence.start == at)];
                let old: Vec<&Resolution> = old.iter().filter(as_long).collect();
                let opts = CheckOptions {
                let prefix = where_bound(unit, "");
                let rank = |s: &State<'_>| (s.declined.is_some(), s.shown_for.is_some());
                let refusal = |e: &crate::elab::error::ElabError| {
                let report = decl.and_then(|k| after.decls.get(k));
                let reports = match decl {
                let rest = own(&shown).unwrap_or(shown);
                let right = match (meant, binder) {
                let s = blanks.all.pop().expect("just pushed");
                let same = match decl {
                let same = old.len() == candidates.len()
                let shown = rename(&d.name).into_owned();
                let Some(front) = g.waiting.front().cloned() else {
                let Some(w) = &blanks.all[b].written else {
                let unit_same = |u: &str| before.same_unit(&world, u, &apart);
                let verdict_same = decl.is_some_and(|k| shape && world.decls[k] == before.decls[k]);
                let waiting = groups.values_mut().flat_map(|g| g.waiting.drain(..));
                level_names: Vec::new(),
                match it {
                mentions: Set::default(),
                NameAs::Declared if (self.names.qualifier)(g).is_some() => NameAs::Qualified,
                NameAs::Declared | NameAs::Qualified if (self.names.whole)(g).is_some() => {
                named: None,
                None => n.to_string(),
                None => Some(usize::MAX),
                None => {
                None => {
                number.insert(d.0.as_str(), k);
                of: s.filled.of,
                of: String::new(),
                offset,
                Ok(c) => c,
                Ok(checked)
                Ok(e) => e,
                Ok(e) => e,
                Ok(None) => continue,
                Ok(Some(p)) => s.place = Some(p),
                open.pop();
                order,
                outcome: match (s.declined, s.written) {
                owners: vec![b],
                place: None,
                Place::Braces { offset, rank, wrap } => {
                Place::Operator {
                Place::Underscore { .. } => {
                placed(req.text, e.span, &e.message.finding()),
                proved = Some(edited.text.clone());
                put(rest, digest);
                put(rest, walk.definition_as_meant(d, &given, g.limits().stack));
                put(rest, walk.record(r));
                r.site.span.start,
                renamed.insert(d.name.to_string(), format!("{of}.\0{k}"));
                return None;
                return self.decline(Declined::Long);
                return self.decline(source::cannot_be_named(bound_as));
                return;
                return;
                return;
                return;
                return;
                s.filled.binder.clone(),
                s.filled.blank,
                s.filled.of.clone(),
                seen += 1;
                self.all[b].decline(Declined::Differs);
                self.enter(&mut groups, put_off.drain(..));
                self.mentions.extend(kernel_name(base, item));
                shown: None,
                shown_for: None,
                site,
                solution: None,
                Some(&at) => out[at].owners.extend(&p.owners),
                Some((name, _)) if decl.is_some() && before.units_under(name).next().is_none() => {
                Some((name, status)) if unadmitted(*status) => {
                Some(c) if c.offset == p.offset && c.delete == 0 => {
                Some(g) => {
                Some(g) if qualified.contains(&source::key(g)) => {}
                Some(u) => where_bound(u, n),
                Some(w) => Some(
                Some(w) if before.all_same(w) => None,
                status.name(),
                std::thread::Builder::new()
                stops(self, &mut groups, e.span, how);
                stops(self, &mut groups, e.span, how);
                their_turn = true;
                true => *decl == Some(bad),
                unit: syntax.unit(f.site.start).unwrap_or_default().to_string(),
                unparsed += 1;
                words,
                written: None,
                written: Vec::new(),
                | Decl::Bundle { name, .. } => {
                | Decl::Marked { .. } => None,
                | Decl::Mod { .. }
                | Decl::Open(_)
                | Decl::Record(crate::cst::RecordDecl { name, .. })
                | Decl::Ruleset { name, .. }
                | Decl::Unfolding { .. }
                | Decl::Use(_)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                } else if let [b] = front[..] {
                } else {
                })
                }),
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
            "in the operator's signature it comes after an operand, and `antt info` writes only those before both",
            "it is a parameter of a `mod _` block that holds both this use and the declaration used; inside the block it is never written",
            "this `_` is not one that the file writes as a term",
            && self.decls.iter().zip(&other.decls).all(|(a, b)| a.0 == b.0)
            && self.units_under(name).eq(other.units_under(name))
            (!rest.is_empty()).then(|| rest.to_string())
            (given.filter_map(|(d, _)| Some((d, given_by_a_line(c, d)?)))).collect();
            (opts.cache.is_some()).then(|| session::resolver_for(path, opts.limits.stack).ok());
            (scope || self.names.doubtful.contains(&source::key(g))).then_some(*g)
            ) => Declined::Limit(format!("in elaborating the edited file: {words}")),
            ),
            ),
            ),
            );
            );
            *alone &= !atoms.contains(at);
            .all
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .filter(move |(s, _)| at < s.end)
            .filter(move |(u, _)| u.len() == unit.len() || u.starts_with(&below))
            .filter(|(_, of)| whole == Some(of))
            .filter(|(s, _)| at.start <= s.start && s.end <= at.end)
            .filter(|(s, _)| s.start <= at.start && at.start < s.end)
            .filter(|b| self.all[*b].declined.is_none())
            .filter(|f| f.blank == Blank::Underscore)
            .find(|(s, _)| s.start < s.end);
            .find(|(s, o)| s.start < at.start && !o.is_empty())
            .find_map(|text| Some(text.strip_suffix(head)?.strip_suffix('.')?.to_string()))
            .flat_map(|(_, o)| o.iter().copied())
            .flat_map(|(_, o)| o.iter().copied())
            .fold(here, |all, (its, _)| all.join(*its))
            .iter()
            .map(|(guilty, word)| {
            .map(|(s, _)| {
            .map(|f| f.site.start)
            .map(|k| &self.all[k])
            .map(|s| Filling {
            .map_or(Vec::new(), |(_, o)| o.clone())
            .rev()
            .rev()
            .sort_by_key(|s| (s.filled.site.start, s.filled.site.end));
            .take_while(move |(u, _)| u.starts_with(unit))
            .take_while(move |k| at < self.reach[*k])
            .term(&[], t)
            .with_level_names(levels.to_vec())
            // (a member of the declaration's own group is the last row of its name)
            // (a top-level declaration can be asked about at its name)
            // (an overloaded constructor's name has a row for each candidate)
            // (another blank's refusal in the same elaboration has moved the name on, and this text is written anew)
            // (it reads the same: nothing new to try)
            // (some text is elaborated more than once, in other contexts: of the metavariables that
            // (the data types of a `mutual` block are one item: it stands under each one's name)
            // (the signature's and the clause's)
            // stand for one blank, the first whose solution can be written stands for it, by `source` if any can)
            // the units that have something on trial: each is judged by its own items
            // what stops the whole file is laid to the text that holds it, or to all that is tried
            // withdraw the declaration's own edits; if it has none, all that stand before it. Of those, first the texts that are as a goal shows them
            /// one: what it declares belongs to that one
            /// the names that this block's signatures have declared so far
            /// the top-level declaration that the block lies in, if it is a `where` block or lies in
            /// the unit that the block's clause belongs to
            0 => Ok(Some(Place::Braces { offset, rank, wrap })),
            _ = levels.insert(l)
            _ => break,
            _ => Err(TOO_FEW),
            _ => None,
            _ => {}
            _ if seen < explicit => return Err(TOO_FEW),
            all.filter_map(|(id, d)| d.filter(|_| c.made(ItemRef::Def(id))))
            all: Vec::new(),
            allow_holes: false,
            assert_eq!(regions, 2);
            atoms,
            axioms: Default::default(),
            base,
            base.modules.iter().find(|m| m.file == g.site.file)?;
            base.table.home.texts(sort).find(free).map(str::to_string)
            blanks.all.push(s);
            blanks.write(last);
            by_site,
            by_statement: true,
            c.globals
            cache: self.req.cache.clone(),
            cache_below: Vec::new(),
            carry: None,
            caught: Vec::new(),
            changes: Vec::new(),
            computed_types: false,
            could_not_tell,
            crate::elab::twin::wrapper_of(base.globals.terms(), body)?,
            cst,
            declared: Texts::of(Vec::new()),
            Declined::Budget => "budget",
            Declined::Budget => "it was not settled: this answer's trial elaborations ran out first; if you asked for more than this place, ask here alone".into(),
            Declined::Differs => "differs",
            Declined::Differs => {
            Declined::Form(_) => "form",
            Declined::Form(what) => {
            Declined::Limit(_) => "limit",
            Declined::Limit(words) => format!("a resource limit was met {words}"),
            Declined::Long => "long",
            Declined::Long => format!("as text it is longer than {} bytes", source::LONGEST),
            Declined::Name(_) => "name",
            Declined::Name(which) => format!("it uses {which}"),
            Declined::Place(_) => "place",
            Declined::Place(case) => format!("`antt info` can't write it in: {case}"),
            Declined::Refused(..) => "refused",
            Declined::Refused(_, _, words) => Some(words),
            Declined::Refused(text, _, words) => format!(
            Declined::Unadmitted(..) => "unadmitted",
            Declined::Unadmitted(name, status) => format!(
            Declined::Unsolved => "unsolved",
            Declined::Unsolved => {
            decls: c.decls.iter().map(|d| (d.name.clone(), d.status)).collect(),
            Default::default();
            drop_declined(self, &mut groups);
            drop_declined(self, &mut groups);
            e.at_a_limit() || e.blames_antt(),
            elaborations: 0,
            Err(_) => return self.decline(why),
            Err(l) if a_form => {
            Err(limit) => Err(antt_text::words::in_words(&limit).to_string()),
            Err(why) => s.show_or_decline((self.base, &self.names), why),
            f
            Failure::Otherwise => Declined::Differs,
            Failure::Refused(
            Failure::Refused(kind, words) => Declined::Refused(text, kind, words),
            false => (
            false => (i64::from(at) - self.grown[last + 1]) as u32,
            fillings: Vec::new(),
            folds: None,
            for &b in owners {
            for ((decl, unit), g) in groups.iter_mut() {
            for (i, it) in items.iter().enumerate() {
            for b in if shown.is_empty() { others } else { shown } {
            for other in 0..self.all.len() {
            for rest in d.sorts.iter().filter_map(|s| own(&s.name)) {
            for_a_report: false,
            g.held.iter().chain(front.into_iter().flatten()).copied()
            g.held.retain(|b| !clash.contains(b));
            g.site.file == c.file,
            g.site.span.start,
            h,
            heads: None,
            homes.get(&g.site.file),
            if !aside.is_empty() && (spent || tried(&groups).is_empty()) {
            if !their_turn {
            if !wanted(f, s.place) {
            if !worse || unadmitted(d.1) {
            if all_same {
            if groups.values().all(|g| g.waiting.is_empty()) {
            if held.is_empty() {
            if let Err(e) = crate::parse_file(&edited.text, runs.req.limits.stack) {
            if let Some(&t) = first_of.get(&key) {
            if let Some((of, _)) = d.name.rsplit_once('.')
            if let Some(e) = &after.stopped {
            if let Some(rest) = own(&r.name) {
            if own(&d.name).is_some() {
            if pass == CLOSINGS {
            if proved.as_ref() == Some(&edited.text) {
            if s.declined.is_none() {
            if s.declined.is_some() || s.written.as_ref().map(|w| &w.text) != old.as_ref() {
            if self.moved.contains(&k) {
            if spent {
            if unadmitted(*status) && wanted(&f, place) {
            implicits_shown: false,
            interfaces: crate::interface::Taken::Mounted,
            item_encoder: Default::default(),
            items
            items,
            items,
            k = upto;
            keeps_files: |_| true,
            keeps_records: |_, _| true,
            kernel: None,
            length,
            length: u32::MAX - length,
            let (_, g) = items.iter().find(|(name, _)| name == w)?;
            let (shown, others): (Vec<usize>, _) =
            let (Some(w), Some(place)) = (&s.written, s.place) else {
            let (toks, cst) = crate::parse_file(&text, stack).expect("the text parses");
            let (top, under) = (b.top.as_deref(), b.under.as_deref());
            let after = match runs.check(&edited.text, Gather::Names) {
            let after = runs
            let all = (0..).map(DefId).zip(g.defs().iter());
            let all_same = before.all_same(&world);
            let at_a_limit = e.kind == crate::error::SyntaxErrorKind::ResourceLimit;
            let bad = match &world {
            let braces = format!(" {}", s.filled.binder.given(&w.text));
            let candidates = &rows[k..upto];
            let data = base.globals.data(c.data)?;
            let decl = owner.and_then(|n| number.get(n).copied());
            let decl = syntax.owner(at).and_then(|n| number.get(n).copied());
            let digest = walk.data(d);
            let edited = match apply(syntax.text, &self.pieces(&held, syntax)) {
            let edited = match apply(syntax.text, &self.pieces(&live, syntax)) {
            let Expr::Seq(items) = e else { continue };
            let f = Filled {
            let front = g.waiting.front().filter(|_| trying);
            let goes = |decl: &Option<usize>| match own {
            let going = (groups.iter().filter(|((decl, _), _)| goes(decl)))
            let guard = decl.or(first_unadmitted);
            let guard = decl.or(first_unadmitted);
            let held = live(&groups, false);
            let inner: Option<Open<'s>> = match self.cst.decl(id) {
            let items = &s.written.as_ref()?.items;
            let k = source::key(g);
            let KernelRef::Con(c) = g.kernel else {
            let key = (
            let key = (p.offset, p.delete, p.order, p.insert.clone());
            let last = blanks.all.len() - 1;
            let live = live(&groups, true);
            let mut s = State {
            let named = |c| self.rightly_named(&edited, c);
            let named = |out: &mut Walked, t: TokIx, n: &str| {
            let next = match now.unwrap_or(NameAs::Declared) {
            let now = self.names.name_as.borrow().get(&k).copied();
            let occurrence = rows[k].occurrence;
            let old = s.written.as_ref().map(|w| w.text.clone());
            let on_trial: std::collections::BTreeSet<(Option<usize>, String)> = (groups.iter())
            let own = (groups.iter()).any(|((d, _), g)| *d == Some(bad) && !g.held.is_empty());
            let owner = syntax.owner(f.site.start);
            let piece = |offset, delete, order, insert| Piece {
            let place = Some(Place::Underscore { alone: true });
            let plain = g.site.file == c.file || brought.contains(&(number, g.name.as_str()));
            let regions = std::thread::scope(|s| {
            let rest = name.strip_prefix(prefix.as_str())?;
            let row = (f.head.and_then(|it| by_number.get(&it)))
            let s = &blanks.all[last];
            let s = &self.all[b];
            let s = &self.all[b];
            let s = &self.all[b];
            let shape = before.same_shape(&world);
            let site = Span::new(at as usize, at as usize + 1);
            let Some((_, owners)) = self.piece_at(occurrence.start) else {
            let Some((name, status)) = guard.map(|k| &before.decls[k]).filter(|_| unmet) else {
            let Some(bad) = bad else { return };
            let Some(moved) = after.as_ref().map_or(Some(Vec::new()), named) else {
            let Some(moved) = self.rightly_named(&edited, &after) else {
            let Some(mut id) = b.rest.next().copied() else {
            let sort = &data.sorts[data.con(c).sort as usize].name;
            let spent = runs.count - first >= runs.req.rounds;
            let stops = |this: &mut Self, groups: &mut Groups, at: Span, how: Failure| {
            let unit = |n: &str| match under {
            let unmet = !met.contains(&at) && syntax.patterns.around(at).next().is_none();
            let upto = k + rows[k..].partition_point(|r| r.occurrence == occurrence);
            let word = &self.text[occurrence.start as usize..occurrence.end as usize];
            let world = (after.map(|c| World::of(&c).with_names_moved(&moved, syntax)))
            let world = World::of(&after).with_names_moved(&moved, syntax);
            let worse = number
            limits: self.req.limits,
            lists_tactics: |_| false,
            match (req.at, whole) {
            match changes.last_mut() {
            match guard.map(|k| &before.decls[k]) {
            match item {
            match made.get(&key) {
            match place {
            match place(f, row.copied(), &parts, syntax) {
            moved: Vec::new(),
            name_as.insert(source::key(g), NameAs::Qualified);
            named_first: Map::default(),
            names,
            names,
            names.terms.for_each_reachable(&[root], |_, node| {
            natives: self.req.natives,
            no_advice: false,
            None => ((self.names.qualifier)(g).or_else(|| (self.names.whole)(g))).is_some(),
            None => self.home,
            None => session::try_check_path_gathering(path, text, opts, what),
            None => std::borrow::Cow::Borrowed(n),
            normal_form_of: None,
            Ok(_) if a_form && text.ends_with(antt_text::print::CUT_MARKER) => {
            Ok(Err(refused)) => Err(refused.to_string()),
            Ok(Ok(checked)) => {
            Ok(variables) => variables,
            Ok(w) => s.written = Some(w),
            open.extend(inner);
            opens: false,
            opens: true,
            part,
            part,
            parts_of_the_goal: Vec::new(),
            passes: Vec::new(),
            patterns: Texts::of(Vec::new()),
            placed(req.text, e.span, &e.words()),
            places: None,
            progress: None,
            rank,
            rank,
            record_info: false,
            regions: Texts::of(Vec::new()),
            rest: items.iter(),
            rest: std::slice::Iter<'s, DeclId>,
            return at;
            return Err(p.owners.clone());
            return self.decline(why);
            return self.decline(why);
            return Span::new(0, self.text.len());
            return stopped(
            return;
            return;
            return;
            rewritten: Vec::new(),
            rows.by_item.insert(g.kernel, g);
            rows.shared.push((g, plain));
            runs.count,
            s.implicits = true;
            s.named_first.insert(n.clone(), span.start);
            self.all[*b].declined = Some(Declined::Place("its place overlaps another blank's"));
            self.moved.clear();
            self.moved.clear();
            self.moved.push(k);
            self.names.name_as.borrow_mut().insert(k, next);
            self.rewritten.clear();
            self.rewritten.clear();
            self.write(b);
            session_wanted: true,
            set.retain(|b| blanks.all[*b].declined.is_none());
            shows_goals: |_, _| false,
            signatures: Vec::new(),
            signatures: Vec<&'s str>,
            Some((module, mut found)) => {
            Some(_) => false,
            Some(_) => self.filled.site.start,
            Some(_) if seen < explicit => {
            Some(c.globals.def(d)?.name.clone())
            Some(Item::Levels { .. }) if at == head => at += 1,
            Some(Item::NamedArg { name, .. }) => {
            Some(Item::Proj(_)) => at += 1,
            Some(Place::Operator { name, .. }) => name.start,
            Some(r) => std::borrow::Cow::Owned(r.clone()),
            start(&items[at + 1]) as usize,
            start(&items[first]) as usize,
            stopped: None,
            syntax.end(&items[at - 1]) as usize,
            syntax.end(&items[last]) as usize,
            text += &format!("{}module _ where\n", "  ".repeat(depth));
            text = format!("({text})");
            text,
            text,
            Tm::Con(it, _) | Tm::PathCon(it, _) => row(&[KernelRef::Con(it)]),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => row(&[KernelRef::Sort(s)]),
            Tm::Def(d, _) => [d].into_iter().chain(long(d)).for_each(|d| row(&forms(d))),
            Tm::RecordTy(r, _) => row(&[KernelRef::Record(r)]),
            toks,
            top,
            top: Option<String>,
            true => (i64::from(s.start) - self.grown[last]) as u32,
            true => (r.site.file, self.original(r.site.span.start)),
            types_within: None,
            under,
            under: Option<String>,
            underscores,
            units: Texts::of(Vec::new()),
            variables,
            while let Decl::Marked { inner, .. } = self.cst.decl(id) {
            whole_types: None,
            why,
            {
            {
            || (antt_text::atoms::has_a_hole(name) && items.iter().any(|it| is(it, part)))
            || (self.names.range(..=at).next_back())
            || self.declaration_named_at(at).is_some()
            || written.is_some_and(|w| w.items.iter().any(|(_, g)| whole(g)))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if live.iter().any(|b| self.all[*b].decl.is_some())
            } else {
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
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
        "write it by hand, `f {x = …}` or `f ⦃x = …⦄`. It finds no signature with this argument, as for an earlier field of a record or a `where` helper",
        #[cfg(antt_second_reading)]
        &'w self,
        &base,
        &before,
        &rest[..end.unwrap_or(rest.len())]
        &self.text[s.start as usize..s.end as usize]
        &syntax,
        (
        (!g.private).then(|| paths.to(&home.name, &g.name))
        (&by_number, &rows_by_name),
        (0..upto)
        (base.table.home.texts(&whole).filter(free))
        (by_number, rows_by_name): (&Map<GlobalId, &'b Global>, &Map<&str, &'b Global>),
        (fillings, changes)
        (names, by_site),
        (names, by_site): (source::Names<'b>, BySite<'b>),
        (out, moved)
        (self.inserted.iter())
        (self.inserted.iter())
        (self.inserted.iter().rev())
        (self.items).extend(units.map(|it| (it.to_string(), Vec::new())));
        (self.items.range(unit.to_string()..))
        (self.regions.all.iter())
        (self.units_under(unit).filter(kept)).eq(other.units_under(unit).filter(kept))
        )
        ))
        ));
        ));
        ))?;
        ),
        ),
        );
        *dot >= from.unwrap_or(0) && !beside.contains(&Some(Made::Where))
        ..answer
        .collect()
        .collect();
        .copied()
        .count();
        .filter(|b| b.is_none())
        .filter_map(|g| g.waiting.front())
        .flat_map(|g| {
        .flatten()
        .iter()
        .ok_or(UNKNOWN)?;
        .position(|b| b.as_ref() == Some(&f.binder))
        // (a `let`'s body would take in what follows the blank, an arrow for one)
        // (a piece that several blanks want is made once)
        // (a refusal that begins at a name is laid to the name only if it is about scope, or if the
        // (a work list and not recursion: blocks nest as deep as the text does)
        // (no unit is empty otherwise, and no name holds a NUL)
        // (not behind its data type from the first: the declared name is tried before that)
        // (parsing on a large stack; only the walk on the small one)
        // (settled before anything is written anew)
        // (the first session may have filled the cache, and the two then number the files otherwise)
        // (the session was refused, or a limit was met outside any task)
        // (What such a declaration omits cannot be known.)
        // (what was refused is the text as it was before)
        // a numbered auxiliary, `f.@12`, is named by a metavariable's number, which any edit moves:
        // A written `_` of a declaration that is not admitted, which its elaboration did not reach.
        // admitted: which of them a text belongs to is not told apart.
        // asked at a declaration's name: all of that declaration's
        // blanks: a blank's text can be written anew after it was held.)
        // Each declaration's index in `Checked::decls`. Of several of one name, one that is not
        // each is renamed by its place among its declaration's
        // name may mean something else here: any refusal of an application begins at its head)
        // the blanks that go last, until their turn comes; whether it has come
        // the declarations' groups, while the others are tried alone
        // the last text in whose elaboration everything came back the same. (The TEXT, not the set of
        // the part of a kernel name after the file's prefix
        // What stands in no declaration, as a `module _` block's header does, bears on any of them.
        // where a row's site lies in the unedited text, if it is the file's own
        // whether [`Blanks::failed`] has something to do for the name
        /// A block that is being walked.
        /// the operator's own token
        _ => matches!(it, Item::Times(_)),
        _ => named.passed as usize,
        _ => None,
        _ => None,
        _ => None,
        all.sort_by_key(|(s, _)| (s.start, std::cmp::Reverse(s.end)));
        antt_terms::with_large_stack(move |stack| {
        antt_text::print::Printer::of(&base.globals, antt_terms::StackBudget::UNLIMITED)
        base: &'b Checked,
        before: &World,
        between: Span,
        between: Span::new(
        blanks
        blanks
        by_a_qualifier(g).or_else(|| {
        by_item: Map::default(),
        by_item: rows,
        by_name: Map::default(),
        by_name: rows_by_name,
        by_number,
        by_number: Map::default(),
        by_records: false,
        by_site,
        by_site: Map::default(),
        caught: runs.caught,
        caught: Vec::new(),
        caught: Vec::new(),
        caught: Vec::new(),
        changes,
        changes: Vec::new(),
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        count: 0,
        crate::elab::derived::free_levels(names.terms, solution, depth, &mut |l| {
        crate::names::spelled(self.word(t))
        crate::second_reading::statuses_alone(items.values_mut());
        Decl::Module { kw, body, .. } => Some(toks.span(*kw).join(toks.span(body.kw))),
        Decl::Use(_) | Decl::Open(_) => Some(syntax.decl_span(d)),
        Decl::Use(line) if line.applied.is_none() => None,
        Declined::Place("it comes after an explicit argument that is not written here");
        DefBody::Checked(t) if made && bare(&def.name) != crate::scope::PARAMETERS => Some(t),
        doubtful,
        doubtful.insert(source::key(g));
        drop_declined(self, groups);
        elaborations: count,
        elaborations: runs.count,
        else {
        Err(e) => {
        Err(why) => return stopped(why, true, runs.count),
        false => (g.site.file, g.site.span.start),
        fillings,
        fillings: Vec::new(),
        fn renaming<F: for<'n> Fn(&'n str) -> std::borrow::Cow<'n, str>>(f: F) -> F {
        for &at in syntax.underscores.keys() {
        for &b in live {
        for (at, alone) in &mut underscores {
        for (guilty, word, item) in &wrong {
        for (k, d) in before.decls.iter().enumerate().rev() {
        for (span, n) in s.declared.all.iter().rev() {
        for b in blanks {
        for b in clash {
        for d in datas.filter_map(|(id, d)| d.filter(|_| c.made(ItemRef::Data(id)))) {
        for d in defs() {
        for d in defs() {
        for depth in 0..n {
        for e in cst.exprs() {
        for f in &base.filled {
        for g in groups.values_mut() {
        for p in self.pieces(&kept, syntax) {
        for pass in 0.. {
        for r in records.filter_map(|(id, r)| r.filter(|_| c.made(ItemRef::Record(id)))) {
        for set in g.waiting.iter_mut() {
        from = (c.offset + c.delete) as usize;
        from = (p.offset + p.delete) as usize;
        g.held.retain(|b| blanks.all[*b].declined.is_none());
        g.waiting.retain(|set| !set.is_empty());
        grown,
        grown.push(before + p.insert.len() as i64 - i64::from(p.delete));
        held,
        if !plain && by_a_qualifier(g).is_some() {
        if !s.implicits && s.shown_for.is_none() {
        if (p.offset as usize) < from {
        if cut || again || !crate::ide::is_whole(&text) {
        if g.kernel != KernelRef::Unadmitted {
        if let Some(g) = item {
        if matches!(self.place, Some(Place::Underscore { .. })) && text.contains(' ') {
        if met[g.name.as_str()] > 1 {
        if self.rewritten.contains(&b) {
        inserted,
        inserted.push((Span::new(start, out.len()), p.owners.clone()));
        Item::Name(t) | Item::QName(t) => parts.contains(&syntax.toks.span(*t).start),
        items.first().is_some_and(|it| is(it, name))
        KernelRef::Con(_) => 0,
        KernelRef::Con(con) => data(con.data),
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
        KernelRef::Record(r) => Some(c.globals.record(r)?.name.clone()),
        KernelRef::Sort(s) => data(s.data),
        last.filter(|(s, _)| at < s.end)
        leaf: &leaf,
        let (first, last) = (self.cst.first_of_a_decl(d), self.cst.last_of_a_decl(d));
        let (first, mut unparsed) = (runs.count, 0);
        let (mut k, mut moved) = (0, Vec::new());
        let (mut out, rows, before) = (Vec::new(), &after.resolutions, &blanks.base.resolutions);
        let (mut patterns, mut atoms) = (Vec::new(), Vec::new());
        let (mut put_off, mut their_turn): (Vec<usize>, bool) = (Vec::new(), false);
        let (mut roots, mut met) = (vec![solution], Set::<DefId>::default());
        let (name, status) = &self.decls[k];
        let (None, Some(t), Some(place)) = (&s.declined, s.filled.solution, s.place) else {
        let (offset, wrap) = (f.site.end, Some(f.site.start));
        let (Some(mut text), Some(solution)) = (self.filled.shown.take(), self.filled.solution)
        let (written, mut levels) = (&self.filled.written, Set::<u32>::default());
        let (wrong, moved) = edited.misnamed(after, self);
        let a_form = matches!(why, Declined::Form(_));
        let a_let = matches!(self.names.terms.get(t), antt_terms::syntax::Tm::Let(..));
        let again = tried.as_ref() == Some(&text) || matches!(why, Declined::Limit(_));
        let alone = *(syntax.underscores.get(&f.site.start)).ok_or(Declined::Place(
        let atom = matches!(place, Place::Underscore { alone } if !alone || a_let);
        let atoms: Set<u32> = (atoms.iter().map(|e| cst.expr_span(toks, *e).start)).collect();
        let before = grown.last().copied().unwrap_or_default();
        let below = where_bound(unit, "");
        let beside = [made_last(&rest[..*dot]), made_first(&rest[dot + 1..])];
        let body = base.globals.def(h)?.body.term()?;
        let by_name = (blanks.base.modules.iter()).map(|m| (m.name.as_str(), m.file));
        let by_name: Map<&str, _> = by_name.collect();
        let by_need =
        let cut = text.ends_with(antt_text::print::CUT_MARKER);
        let datas = (0..).map(DataId).zip(g.datas().iter());
        let defs = || {
        let depth = written.len() as u32;
        let end = rest.find(|c: char| c.is_whitespace() || "(){}⦃⦄".contains(c));
        let files = (after.modules.iter()).filter_map(|m| Some((m.file, *by_name.get(&*m.name)?)));
        let files: Map<_, _> = files.collect();
        let fillings = (self.all.into_iter())
        let first_unadmitted = before.decls.iter().position(|d| unadmitted(d.1));
        let forms = |d| [KernelRef::Def(d), KernelRef::Field(d), KernelRef::Sealed(d)];
        let g = &c.globals;
        let given = (0..).map(DefId).zip(g.defs().iter());
        let given: Map<_, _> =
        let h = base.globals.lookup(h)?;
        let h = crate::elab::twin::wrapper_name(&base.globals.def(d)?.name)?;
        let head = g.name.split_once('.').map_or(&*g.name, |(head, _)| head);
        let here = Span::new(name.map_or(at, |it| *it.0) as usize, at as usize);
        let home = base.modules.iter().find(|m| m.file == g.site.file)?;
        let home = base.modules.iter().find(|m| m.file == g.site.file)?;
        let in_blocks = (c.decls.iter().map(|d| &*d.name)).filter(|it| bare(it) != *it);
        let in_blocks = Set::from_iter(in_blocks);
        let indent = "  ".repeat(n);
        let is = |it: &Item, w: &str| matches!(it, Item::Name(t) if self.name(*t) == w);
        let item = word.and_then(|w| {
        let items = Vec::new();
        let kept = |(u, _): &(&String, &Vec<(String, tree::TreeDigest)>)| *u == unit || !apart(u);
        let kept: Vec<usize> = (0..self.all.len())
        let last = self.inserted[..upto]
        let long = |d| {
        let met: Set<u32> = (base.filled.iter())
        let moves = |g: &Global| match self.names.name_as.borrow().get(&source::key(g)) {
        let mut aside = Groups::default();
        let mut blanks = Blanks {
        let mut changes: Vec<Change> = Vec::new();
        let mut count: Map<String, u32> = Map::default();
        let mut first_of: Map<(Blank, (u32, Span), String, ImplicitBinder), usize> = Map::default();
        let mut furthest = 0;
        let mut groups = Groups::default();
        let mut items: std::collections::BTreeMap<String, Vec<(String, tree::TreeDigest)>> =
        let mut made: Map<(u32, u32, Order, String), usize> = Map::default();
        let mut names = std::collections::BTreeMap::new();
        let mut number: Map<&str, usize> = Map::default();
        let mut open = vec![within(file, None, None)];
        let mut out: Vec<Piece> = Vec::new();
        let mut proved: Option<String> = None;
        let mut put = |p: Piece| {
        let mut put = |rest: String, digest: tree::TreeDigest| {
        let mut qualified: Vec<source::ItemKey> = Vec::new();
        let mut renamed: Map<String, String> = Map::default();
        let mut row = |it: &[KernelRef]| named.extend(c.table.row_that_is(it).map(|it| it.0));
        let mut s = Syntax {
        let mut text = String::new();
        let mut underscores = std::collections::BTreeMap::new();
        let mut walk = tree::Walk::new(g, &rename);
        let mut walked = Walked::default();
        let n = 2_000;
        let name = self.names.range(..=at).next_back();
        let name = self.owner(at)?;
        let name = |l: u32| written[l as usize].as_ref().map(|it| it.0.clone()).ok_or(l);
        let name_as = self.names.name_as.borrow();
        let opts = CheckOptions {
        let own = |name: &str| -> Option<String> {
        let own = |r: &Resolution| r.site.file == crate::scope::FileId(0);
        let part = antt_text::atoms::atoms(name).next().unwrap_or(name);
        let parts = (base.resolutions.iter()).filter(|r| r.kind == ResKind::OperatorPart);
        let parts = Set::from_iter(parts.map(|r| r.occurrence.start));
        let path = self.req.path;
        let prefix = c.module.as_ref().map_or(String::new(), |m| format!("{m}."));
        let reach = (all.iter())
        let records = (0..).map(RecordId).zip(g.records().iter());
        let rename = renaming(|n| match renamed.get(n) {
        let rest = &self.text[at.start as usize..];
        let s = &mut self.all[b];
        let s = &mut self.all[b];
        let s = &mut self.all[b];
        let s = &mut self.all[b];
        let s = self.inserted[last].0;
        let s = self.toks.span(t);
        let scope = matches!(&how, Failure::Refused(ElabErrorKind::Scope, _));
        let site = |r: &Resolution| match own(r) {
        let Some(at) = at else {
        let Some(last) = upto.checked_sub(1) else {
        let start = out.len();
        let text = s.written.as_ref().map_or(String::new(), |w| w.text.clone());
        let theirs = regions().filter(|it| owners.contains(&&it.1));
        let token = named.at.start;
        let tried = self.written.take().map(|w| w.text);
        let units = moved.iter().map(|at| syntax.unit(*at).unwrap_or("\0"));
        let upto = self.all.partition_point(|(s, _)| s.start <= at);
        let upto = self.inserted.partition_point(|(s, _)| s.start <= at);
        let upto = self.inserted.partition_point(|(s, _)| s.start <= at);
        let variables = match levels.into_sorted().map(name).collect() {
        let wanted = |f: &Filled, place: Option<Place>| {
        let whole = format!("{}.{head}", home.name);
        let whole = req.at.and_then(|at| syntax.declaration_named_at(at));
        let whole = self.declaration_named_at(at);
        let whole = |g: &Global| name_as.get(&source::key(g)) == Some(&NameAs::Whole);
        let why = match how {
        let why = self.shown_for.take().unwrap_or(why);
        let within = |items: &'s [DeclId], top: Option<String>, under: Option<String>| Open {
        let written = self.all[b].written.as_ref();
        let wrong: Vec<(Vec<usize>, String, Option<&Global>)> = (wrong.into_iter())
        loop {
        match antt_terms::store::catch_resource_limit(|| match by_need.flatten() {
        match at < s.end {
        match items.get(at + 1).filter(|it| !part(it)) {
        match node {
        match self {
        match self {
        match self {
        match self.place {
        match source::write(&self.names, s.implicits, &s.filled, t, atom) {
        name: Span,
        name: Span::new(start(&items[at]) as usize, syntax.end(&items[at]) as usize),
        name_as: std::cell::RefCell::new(name_as),
        no_value: crate::session::names_a_module(&base.table),
        None => line.to_string(),
        offset: syntax.end(&items[at]),
        offset: u32,
        Ok(c) => c,
        Ok(parsed) => parsed,
        Order {
        Order {
        other.decls.get(k) == Some(&(name.clone(), *status))
        out
        out.push_str(&c.insert);
        out.push_str(&p.insert);
        out.push_str(&text[from..c.offset as usize]);
        out.push_str(&text[from..p.offset as usize]);
        out.sort_by_key(|p| (p.offset, p.order));
        parameters: &parameters,
        patterns.append(&mut walked.left_sides);
        qualifier: &qualifier,
        rank,
        rank,
        rank: usize,
        rank: usize,
        reason = "it lists the kernel's items after the end, never inside a group's elaboration"
        reason = "read after the end, never inside a group's elaboration"
        reason = "read after the end, never inside a group's elaboration"
        reason = "read after the end, never inside a group's elaboration"
        req,
        req,
        req: &Request<'_>,
        return Answer {
        return Err(Declined::Place(
        return Err(Declined::Place(
        return Err(NOT_BY_NAME);
        return Err(NOT_BY_NAME);
        return Err(TOO_FEW);
        return match explicit {
        return Ok(Some(Place::Underscore { alone }));
        return operator_form(f, g, (silent.min(rank), rank), token, syntax).map(Some);
        return stopped(
        return stopped(placed(req.text, Span { start: 0, end: 0 }, &why), false, 0);
        rows,
        rows.by_name.insert(g.name.as_str(), g);
        rows.by_number.insert(number, g);
        rows.by_site.entry(site_of(c, g)).or_default().push(g);
        runs.check(&edited(req.text, &changes), Gather::Names)
        s
        s.blocks(&cst.file, &mut walked);
        s.declared = Texts::of(walked.names);
        s.patterns = Texts::of(patterns);
        s.regions = Texts::of(walked.regions);
        s.show_or_decline((self.base, &self.names), why);
        s.units = Texts::of(walked.units);
        self
        self.all[b].shown_for.is_some()
        self.count += 1;
        self.declared.around(at).next().map(|(_, n)| n.as_str())
        self.declined.get_or_insert(why);
        self.decls == other.decls && self.items == other.items
        self.decls.len() == other.decls.len()
        self.enter(&mut groups, 0..self.all.len());
        self.filled.named.as_ref()?.operator.as_deref()
        self.named_first.get(name).copied()
        self.regions.around(at).next().map(|(_, n)| n.as_str())
        self.shown_for = Some(why);
        self.toks.span(first).join(self.toks.span(last))
        self.toks.span(self.cst.item_toks(it).1).end
        self.underscores.contains_key(&at)
        self.units.around(at).next().map(|(_, n)| n.as_str())
        self.written = Some(source::Written {
        shared,
        shared: Vec::new(),
        Some((
        Some((at, _)) => format!("{}…", &line[..at]),
        stack: req.limits.stack,
        stopped: None,
        stopped: Some(Stopped {
        struct Open<'s> {
        syntax: &Syntax<'_>,
        terms: base.globals.terms(),
        text += &format!("{indent}abbrev x : Type 1\n{indent}x = Type 0\n");
        text: out,
        Texts { all, reach }
        theirs.fold(at, |all, it| all.join(it.0))
        true => (crate::scope::FileId(0), g.site.span.start),
        twin: &twin,
        unit: &'w str,
        use antt_terms::ErrorKind::ResourceLimit;
        use antt_terms::globals::ItemRef;
        use antt_terms::syntax::Tm as K;
        use antt_terms::syntax::{DataId, RecordId};
        Vec::from_iter((c.table.rows_with(Some(c.file)).filter(of_no_import)).chain(others));
        while k < rows.len() {
        while let Some(b) = open.last_mut() {
        while let Some(root) = roots.pop() {
        whole: &whole,
        whole: Span,
        whole: Span::new(
        World {
        wrap: bare.then_some(f.site.start),
        wrap: bool,
        wrap: first > 0 || last + 1 < items.len(),
        wrap: Option<u32>,
        wrong.is_empty().then_some(moved)
        |c: antt_terms::syntax::ConRef| base.globals.data(c.data).map_or(0, |d| d.params.len());
        |name: &str| (g.telescope.iter()).position(|b| b.as_ref().is_some_and(|b| b.name == name));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }) {
        }),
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
    !matches!(status, Status::Admitted | Status::Axiom)
    "the application does not begin with its function's name (it is a projection, a section, an operator not written as plain `a ⊕ b`, or text that antt generated)",
    #[allow(
    #[allow(
    #[allow(
    #[allow(
    #[cfg(antt_second_reading)]
    #[test]
    &rest[..dots().find(ends).unwrap_or(rest.len())]
    (all.iter()).for_each(|(_, g)| *met.entry(g.name.as_str()).or_default() += 1);
    (base.filled).retain(|it| owner.is_none() || syntax.owner(it.site.start) == owner);
    (groups.values())
    (passed, rank): (usize, usize),
    ) -> Blanks<'b> {
    ) -> impl Iterator<Item = (&'w String, &'w Vec<(String, tree::TreeDigest)>)> {
    );
    );
    )]
    )]
    )]
    )]
    // (a file that is no module of a library is not checked, whatever its text holds)
    // (a name that another row has too may mean that one: written qualified from the first, unless the file has it by that name)
    // (An item has one spelling in all texts of the answer: so none whose first name a named block takes.)
    // (asked at a place that is neither a `_` nor a name: nothing is elaborated for it)
    // (by whichever way the answer ends, it has what its runs caught)
    // (its own and the built-in ones; in an order that does not go by the session, the file's own last)
    // (No edit adds a `use` line: that would reach what is not compared, such as declarations that are not admitted and the file's child modules.)
    // (no probe: a leaf is one level deep. `fillings/source.rs` probes at every node before it asks for
    // (the other declarations may have come from their records)
    // a name that does not begin its application is an argument of it: it needs parentheses
    // an operator's part ends the application that the head begins
    // for a constructor whose spelling another constructor of its module shares, and `N.c` is read for every constructor.
    // item on. A declared name that holds a dot (a field's `R.f`, a member's `C.encode`) is looked up by what it begins with: `Q.R` gives `Q`.
    // one, and the margin below that probe covers it. A probe here could unwind where nothing catches it)
    // Or, for a constructor, its data type as the header writes it: `Q.N`, or `N` where the header brings the type alone. The header gives no spelling
    // past the level arguments, the explicit arguments before it, and the braces of earlier ones
    // spellings that printed terms use (`antt_text::show::Home::texts`), so it may stand for a module that passes the
    // the head's name is written at the application's start: prefix form
    // the operands: the items of that sequence that the application's text reaches
    // TODO: the names that pass levels alone, `Ways::at_levels_to`
    // What to write before the declared name of another file's item: a qualifier of the file's header. It is read from the list of the header's
    ///
    ///
    /// ([`session::Checked::all_caught`]). All but the first elaborate an edited text: a check of antt's that fails there has failed
    /// ([`unit_of`])
    /// 2,000 `module _` blocks in one another are walked on a thread with 256 KiB of stack, where a
    /// [`Answer::caught`], so far
    /// [`CLOSINGS`] of closing
    /// [`Filling::ask`].
    /// `after`: the edited text's elaboration; `blanks`: the blanks and the unedited text's elaboration.
    /// `name` is an operator and its first part stands among the items.
    /// `None`: by some text's fault a name means something else in `edited` than it should ([`Edited::misnamed`]). A
    /// `Some`: its text is [`Filled::shown`], and this is why it has no other
    /// a byte offset: the blank there, the blanks of the application whose head is there, or those
    /// a limit was met, or a bug stopped the check ([`crate::elab::error::ElabError::blames_antt`]), so antt could not tell;
    /// a resource limit was met in filling in its solution, in writing that as text or in elaborating
    /// A span that touches every blank asked for at `at` ([`Request::at`]).
    /// A text with a whole path is tried only when all the others are settled, on top of them: if it fails, that costs
    /// After a text of `length` bytes that ends here.
    /// another way if one is left that may help, else decline it. A name that is refused is written
    /// another way in every text of the answer: qualified, then by its whole path.
    /// antt's own words for refusing the text, if that is the reason.
    /// application becomes `◌⊕◌ {binder = text} (a) (b)`. `whole`: the two operands and what lies
    /// as ` {binder = text}` at `offset`, number `rank` among those that go there; `wrap`: the head
    /// at one offset ([`Order`])
    /// Before a text of `length` bytes that begins here.
    /// between; `between`: from the end of the left one to the start of the right one; `wrap`:
    /// Blank `b`'s text failed, at the word `word` of it if the refusal names a place in it. Write it
    /// but for the ones that `apart` says are judged on their own.
    /// by declared name: the last row of the name
    /// by rising start
    /// by the kernel item each stands for
    /// bytes of a declaration's text.
    /// declaration that it belongs to
    /// declaration's name
    /// declared name that a text writes is written qualified or by its whole path from now on, if it can be;
    /// elaboration in which every declaration came back the same stays undeclined.
    /// else the blanks at fault are written as a goal shows them, or declined. Else the places of the names that have moved by no text's taking.
    /// else the file is no module of a library, or does not parse, or something else in it stopped the check
    /// every panic of antt's own that those elaborations caught and went on from, each with the name of its module, in their order
    /// Fills `out` from the declarations of the file and of every block within them.
    /// for each such name, the first of those places
    /// for each, the furthest end among it and those before it
    /// for the first byte of each `_` in an application sequence: whether an application may stand in its place without parentheses
    /// for the first byte of each name that stands in an application sequence: the sequence, and
    /// frame for each block would overflow.
    /// head's name, or the operator between its operands; for a blank that has no place, its
    /// how many times the file was elaborated
    /// how much longer the edited text is than the unedited one before each of `inserted`, and after
    /// in place of the `_`; `alone`: nothing stands beside it, so the text needs no parentheses
    /// in words, after the line and column where there is a place
    /// inserted text, where that was inserted.
    /// is itself an argument, so parentheses go round it and its braces, from this byte on
    /// It has no text by [`source`], for the reason `why`. The last spelling to try is the one that a goal would show; if that fails too, the first reason is given.
    /// its declaration is not admitted, so there is nothing to compare an edited text with
    /// its declaration's index in [`Checked::decls`]
    /// its neighbors none of the answer's budget. A text that stands in no declaration bears on all below it: where something fails beside it, it is tried alone.
    /// Names of the unedited text, at `moved`, mean something else here: what holds them has not come out the same.
    /// needs, `◌⊕◌ … (a) (b)` for `a ⊕ b`, and a `use` line for a name that the file does not bring in
    /// No run writes a record of the file into the cache. Over a cache the imports are opened by need, as in an editor's check.
    /// nothing solved the metavariable that stands for it
    /// of the declaration whose name is there; `None`: every blank of the file
    /// offset, none overlapping another. Besides the texts themselves: parentheses that one
    /// one declaration is asked about, so the others may come from the file's records
    /// out of every item (the type at a λ's binder, say).
    /// Put those of `blanks` that are not declined into their groups, to be tried: in each group one set.
    /// refused at such a name was written the old way, and moves the name no further
    /// something stands beside the application, so it needs parentheses of its own
    /// start of a clause, after `data` or `record`
    /// the `_`, or the application
    /// the answer's elaborations ran out before it was settled: [`Request::rounds`] of trial, or
    /// The answer's fillings, and the changes that its edits make together.
    /// The blanks `clash` cannot be written beside the others.
    /// the blanks it is there for
    /// The blanks of the last inserted text that begins before `at`.
    /// The blanks whose inserted text holds the place `at`.
    /// The blanks whose inserted text lies within `at`.
    /// the blanks whose texts were written anew since the last elaboration, because a name in them moved
    /// The byte of the unedited text that byte `at` of the edited one comes from; for a byte of an
    /// the byte to ask at for this blank and those of the same head ([`Request::at`]): the `_`, the
    /// The comparison of kernel items does not see this where antt checks a text and then keeps it
    /// the edited text; which, in words
    /// the file does not come back the same
    /// the file's text, which may be newer than the disk's
    /// the first byte of each term that a keyword form takes as one word, `a` in `coe r s (i. A) a`: an application needs parentheses there
    /// The first reason stands.
    /// the function or constructor whose argument was omitted; empty for a `_`
    /// the head is a binary operator in operator form, `a ⊕ b`, where braces cannot be written: the
    /// The innermost unit whose text holds byte `at`.
    /// The inserted text that holds byte `at` of the edited text.
    /// the items whose names have been written another way since the last elaboration: what else that elaboration
    /// the last (an edit can shorten it)
    /// the left sides of the clauses and of the cases of an `elim`: a `_` there is a pattern
    /// the most elaborations of edited text, the closing ones apart: [`ROUNDS`], except in tests
    /// The name of the top-level declaration whose text holds byte `at`.
    /// The name that token `t` spells: its text less the delimiters of an escape, `t` for `«t»`.
    /// the name's place in it
    /// The names that mean something else in the edited text than they should, each with the blanks
    /// the native extensions that every elaboration runs under
    /// the omitted argument's binder; its name is empty for a `_`
    /// The operator whose argument it is, which its edit writes in front of the operands.
    /// The pieces that put the blanks `live` into the text, in order.
    /// The reason in words, for a reader who sees only them and the blank's place.
    /// The reason's name, for a program.
    /// the solution has a form that [`source`] does not write, and the text that a goal would show does not serve; which form
    /// the solution names something that cannot be written at the blank; what
    /// the text would be longer than [`source::LONGEST`]
    /// the text's length if it ends here; `u32::MAX` less its length if it begins here
    /// the texts of all declarations, `where`-bound ones too, each with the name of the top-level
    /// the texts of the declarations and of the `where`-bound functions, each with its unit's name
    /// The top-level declaration whose name, written as what is declared, holds byte `at`.
    /// the unedited text's elaboration
    /// the unit that it stands in ([`unit_of`]); empty if none was found
    /// The units that are `unit` or lie under it, with their items.
    /// The word of the edited text that begins at `at`.
    /// there is no place in the text where it can be written; which case it is
    /// Those that hold byte `at`, the innermost first.
    /// those whose declared name another row has too, and whether the file has them by that name
    /// Try the blanks' texts until each is held or declined, then close: only what stood in an
    /// what it was solved to, as source text, or why that is not given
    /// what the fillings that have a text change in the text asked about, all together: by rising
    /// where a top-level declaration's name is written as what is declared: in its signature, at the
    /// Where the name of the top-level declaration that holds byte `at` is written first.
    /// where to ask for it if it has no place of its own: its declaration's name
    /// Whether a clause with the left side `items` defines `name`: it begins with the name, or
    /// Whether blank `b`'s text is as a goal shows it, or writes a name by its whole path.
    /// Whether byte `at` may be a place to ask at: a `_`, a name in an application, or the first
    /// Whether declaration number `k` came out the same in both, its `where`-bound functions too.
    /// Whether everything came out the same in both.
    /// whether its text writes the implicit arguments inside it
    /// Whether the two have the same declarations in the same order.
    /// Whether the unit came out the same in both: its own items, and those of the units under it
    /// whose texts are at fault; and, by their places in the unedited text, those that no text has taken.
    /// why nothing could be said of the file at all
    /// with `shown_for`: the items that its solution mentions, through what lines give, by [`kernel_name`]
    /// with the text written, alone or with the answer's other texts, some status or kernel item of
    /// with the text written, the file is refused: the text, and the refusal's kind and words
    /// Write blank `b`'s text, or decline it.
    all.extend(regions().map(|it| it.0));
    all.sort_by_key(|(_, g)| {
    all: Vec<(Span, T)>,
    all: Vec<State<'b>>,
    Answer {
    Answer {
    answer_in(req, &session::Held::new(false))
    at: Span,
    atoms: Set<u32>,
    base: &'b Checked,
    blanks.settle(runs, &syntax, &before);
    Braces {
    Budget,
    by_item: Map<KernelRef, &'c Global>,
    by_name: Map<&'c str, &'c Global>,
    by_number: Map<GlobalId, &'c Global>,
    by_records: bool,
    by_site: BySite<'b>,
    by_site: BySite<'c>,
    c.globals.terms().for_each_reachable(&solutions, |_, node| {
    caught: Vec<(String, crate::report::Caught)>,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    const TOO_FEW: Declined =
    const UNKNOWN: Declined = Declined::Place(
    count: u32,
    crate::second_reading::twin(&base, &fillings, || {
    cst: &'s Cst,
    decl: Option<usize>,
    declared: Texts<String>,
    declined: Option<Declined>,
    decls: Vec<(String, Status)>,
    delete: u32,
    Differs,
    f: &Filled,
    f: &Filled,
    filled: Filled,
    fn after(length: u32, part: u8, rank: usize) -> Order {
    fn all_same(&self, other: &World) -> bool {
    fn around(&self, at: u32) -> impl Iterator<Item = &(Span, T)> {
    fn ask(&self) -> u32 {
    fn asked_about(&self, at: Option<u32>) -> Span {
    fn before(&self, at: Span) -> Vec<usize> {
    fn before(length: u32, part: u8, rank: usize) -> Order {
    fn blocks(&self, file: &'s [DeclId], out: &mut Walked) {
    fn check(&mut self, text: &str, what: Gather) -> Result<Checked, String> {
    fn decl_span(&self, d: DeclId) -> Span {
    fn declaration_named_at(&self, at: u32) -> Option<&str> {
    fn declaration_of(&self, at: u32) -> Option<u32> {
    fn decline(&mut self, why: Declined) {
    fn defines(&self, items: &[Item], name: &str) -> bool {
    fn end(&self, it: &Item) -> u32 {
    fn enter(&self, groups: &mut Groups, blanks: impl Iterator<Item = usize>) {
    fn failed(&mut self, b: usize, how: Failure, word: Option<&str>) {
    fn finish(self, syntax: &Syntax<'_>) -> (Vec<Filling>, Vec<Change>) {
    fn goes_last(&self, b: usize) -> bool {
    fn may_hold_a_blank(&self, at: u32) -> bool {
    fn misnamed<'e>(&'e self, after: &Checked, blanks: &Blanks<'_>) -> (Vec<Wrong<'e>>, Vec<u32>) {
    fn name(&self, t: TokIx) -> std::borrow::Cow<'s, str> {
    fn new(
    fn no_place(&mut self, clash: &[usize], groups: &mut Groups) {
    fn of(c: &Checked) -> World {
    fn of(mut all: Vec<(Span, T)>) -> Texts<T> {
    fn of(text: &'s str, toks: &'s Tokens, cst: &'s Cst) -> Syntax<'s> {
    fn operator(&self) -> Option<&str> {
    fn original(&self, at: u32) -> u32 {
    fn owner(&self, at: u32) -> Option<&str> {
    fn owners(&self, at: Span) -> Vec<usize> {
    fn piece_at(&self, at: u32) -> Option<&(Span, Vec<usize>)> {
    fn pieces(&self, live: &[usize], syntax: &Syntax<'_>) -> Vec<Piece> {
    fn rightly_named(&mut self, edited: &Edited, after: &Checked) -> Option<Vec<u32>> {
    fn same(&self, other: &World, k: usize) -> bool {
    fn same_shape(&self, other: &World) -> bool {
    fn same_unit(&self, other: &World, unit: &str, apart: &dyn Fn(&str) -> bool) -> bool {
    fn settle(&mut self, runs: &mut Runs<'_, '_>, syntax: &Syntax<'_>, before: &World) {
    fn show_or_decline(&mut self, (base, names): (&Checked, &source::Names<'_>), why: Declined) {
    fn the_walk_over_a_files_blocks_takes_no_stack_for_their_nesting() {
    fn unit(&self, at: u32) -> Option<&str> {
    fn units_under<'w>(
    fn with_names_moved(mut self, moved: &[u32], syntax: &Syntax<'_>) -> World {
    fn within(&self, at: Span) -> Vec<usize> {
    fn word(&self, at: Span) -> &str {
    fn word(&self, t: TokIx) -> &'s str {
    fn write(&mut self, b: usize) {
    for (g, plain) in shared {
    for (number, g) in all {
    for c in changes {
    for g in groups.values_mut() {
    for p in pieces {
    Form(&'static str),
    format!("{line}:{column}: {message}")
    g: &Global,
    grown: Vec<i64>,
    held: &'r session::Held,
    held: Vec<usize>,
    home: u32,
    if !(first < at && at < last) {
    if bare && explicit > 0 {
    if f.blank == Blank::Underscore {
    if f.site.end < syntax.end(&items[head]) {
    if g.telescope[passed..rank].iter().any(|b| b.is_none()) {
    if let Err(why) = crate::session::resolver_for(req.path, req.limits.stack) {
    if let Some(e) = &base.stopped {
    if named.operator.is_some() {
    if rank < silent {
    if req.at.is_some_and(|at| !syntax.may_hold_a_blank(at)) {
    implicits: bool,
    insert: String,
    inserted: Vec<(Span, Vec<usize>)>,
    items: std::collections::BTreeMap<String, Vec<(String, tree::TreeDigest)>>,
    left_sides: Vec<(Span, ())>,
    length: u32,
    let (fillings, changes) = blanks.finish(&syntax);
    let (items, at) = *syntax.names.get(&token).ok_or(NOT_BY_NAME)?;
    let (items, head) = *prefix.ok_or(NOT_BY_NAME)?;
    let (line, column) = crate::span::LineMap::new(text).line_col(text, at.start);
    let (mut name_as, mut doubtful) = (Map::default(), Set::default());
    let (mut out, mut from) = (String::with_capacity(text.len()), 0);
    let (mut out, mut inserted, mut from) = (String::with_capacity(text.len()), Vec::new(), 0);
    let (mut seen, mut at) = (0, head);
    let (Some(first), Some(last)) = (first, last) else {
    let (toks, cst) = crate::parse_file(text, stack).ok()?;
    let (toks, cst) = match crate::parse_file(req.text, req.limits.stack) {
    let alone = (!owners.is_empty() || !all.iter().any(touch)).then(|| {
    let answer = answer_by(req, &mut runs);
    let bare = (head > 0 && !part(&items[head - 1])) || syntax.atoms.contains(&f.site.start);
    let before = World::of(&base);
    let brought = (c.names_of_the_header.iter()).filter_map(|it| Some((it.item?, &*it.spelling)));
    let brought: Set<_> = brought.collect();
    let by_a_qualifier = |g: &Global| -> Option<String> {
    let data = |id| Some(c.globals.data(id)?.sorts.first()?.name.clone());
    let declared = |end: &usize| in_blocks.contains(&rest[..*end]);
    let def = c.globals.def(d).filter(|_| c.made(ItemRef::Def(d)))?;
    let dots = || rest.match_indices('.').map(|(dot, _)| dot);
    let ends = |dot: &usize| {
    let explicit = g.telescope[silent..rank]
    let first = (items.iter()).position(|it| syntax.end(it) > f.site.start);
    let for_all = |(d, it): (DeclId, &Decl)| match it {
    let free = |text: &&str| !inside.contains(antt_text::show::first_name(text));
    let from = dots().chain([rest.len()]).rfind(declared);
    let g = row.ok_or(UNKNOWN)?;
    let homes: Map<_, _> = c.modules.iter().map(|m| (m.file, &m.name)).collect();
    let inside = crate::hash::TextSet::from_iter(inside);
    let inside = inside.filter_map(|it| Some(it.1.trim_end().rsplit_once('.')?.1));
    let inside = toks.in_blocks.get().into_iter().flat_map(|it| &**it);
    let last = items.iter().rposition(|it| start(it) < f.site.end);
    let leaf = |t: antt_terms::syntax::TmId, levels: &[std::sync::Arc<str>]| {
    let line = message.lines().next().unwrap_or_default();
    let made = segments(&def.name).any(|it| it == Segment::Made(Made::Generated));
    let mut all =
    let mut all = Vec::from_iter((0..).map(DeclId).zip(&cst.decls).filter_map(for_all));
    let mut base = match runs.check(req.text, what) {
    let mut blanks = Blanks::new(
    let mut grown = vec![0i64];
    let mut met: Map<&str, u32> = Map::default();
    let mut named = BTreeSet::from_iter(c.resolutions.iter().filter_map(|it| it.item));
    let mut out: Vec<usize> = (groups.values())
    let mut rows = Rows {
    let mut runs = Runs {
    let named = f.named.as_ref().ok_or(NOT_BY_NAME)?;
    let names = source::Names {
    let of_no_import = |it: &(GlobalId, &Global)| !homes.contains_key(&it.1.site.file);
    let others = (named.into_iter()).filter_map(|it| Some((it, c.table.filled(it)?)));
    let others = others.filter(|it| !of_no_import(it));
    let owner = req.at.and_then(|at| syntax.owner(at));
    let owners = Vec::from_iter(regions().filter(|it| touch(&it.0)).map(|it| &it.1));
    let parameters =
    let part = |it: &Item| match it {
    let paths = whole_paths::WholePaths::of(req, &toks, &cst, &base.table.home.mounts);
    let position =
    let prefix = (syntax.names.get(&f.site.start)).filter(|_| named.at.start == f.site.start);
    let qualifier = |g: &Global| -> Option<String> {
    let rank = (g.telescope.iter())
    let regions = || syntax.regions.all.iter();
    let Rows {
    let silent = match g.kernel {
    let solutions = Vec::from_iter(c.filled.iter().filter_map(|it| it.solution));
    let start = |it: &Item| syntax.toks.span(syntax.cst.item_toks(it).0).start;
    let stopped = |why: String, could_not_tell: bool, count: u32| Answer {
    let syntax = Syntax::of(req.text, &toks, &cst);
    let syntax = Syntax::of(text, &toks, &cst);
    let touch = |it: &Span| it.start <= at.end && at.start < it.end;
    let twin = |d: antt_terms::syntax::DefId| {
    let what = Gather::Fillings(syntax.asked_about(req.at));
    let whole = |g: &Global| -> Option<String> {
    Limit(String),
    Long,
    loop {
    match def.body {
    match g.site.file == c.file {
    match item {
    match line.char_indices().nth(300) {
    mentions: Set<std::sync::Arc<str>>,
    moved: Vec<source::ItemKey>,
    Name(String),
    named.extend(c.filled.iter().filter_map(|it| it.head));
    named.extend(c.names_of_the_header.iter().filter_map(|it| it.item));
    named_first: Map<String, u32>,
    names: source::Names<'b>,
    names: std::collections::BTreeMap<u32, (&'s [Item], usize)>,
    names: Vec<(Span, String)>,
    offset: u32,
    Ok(Edited {
    Ok(Place::Operator {
    Ok(Some(Place::Braces {
    opens: bool,
    Operator {
    order: Order,
    Otherwise,
    out
    out
    out.push_str(&text[from..]);
    out.push_str(&text[from..]);
    out.sort_unstable();
    owners: Vec<usize>,
    part: u8,
    parts: &Set<u32>,
    patterns: Texts<()>,
    Place(&'static str),
    place: Option<Place>,
    pub ask: u32,
    pub at: Option<u32>,
    pub at: Span,
    pub binder: ImplicitBinder,
    pub blank: Blank,
    pub cache: Option<session::Cache>,
    pub caught: Vec<(String, crate::report::Caught)>,
    pub changes: Vec<Change>,
    pub could_not_tell: bool,
    pub delete: u32,
    pub elaborations: u32,
    pub fillings: Vec<Filling>,
    pub fn kind(&self) -> &'static str {
    pub fn refusal(&self) -> Option<&str> {
    pub fn why(&self) -> String {
    pub insert: String,
    pub limits: antt_terms::store::Limits,
    pub natives: antt_terms::native::NativeSet,
    pub of: String,
    pub offset: u32,
    pub outcome: Result<String, Declined>,
    pub path: &'a std::path::Path,
    pub rounds: u32,
    pub stopped: Option<Stopped>,
    pub text: &'a str,
    pub why: String,
    rank: usize,
    reach: Vec<u32>,
    reason = "read after the end, never inside a group's elaboration"
    reason = "read after the end, never inside a group's elaboration"
    reason = "read after the end, never inside a group's elaboration"
    Refused(ElabErrorKind, String),
    Refused(String, ElabErrorKind, String),
    regions: Texts<String>,
    regions: Vec<(Span, String)>,
    req.limits.stack.check_thread();
    req: &'r Request<'a>,
    rewritten: Vec<usize>,
    row: Option<&Global>,
    rows
    runs.by_records = owner.is_some();
    shared: Vec<(&'c Global, bool)>,
    shown_for: Option<Declined>,
    Some((alone, all))
    stack: antt_terms::StackBudget,
    syntax: &Syntax<'_>,
    syntax: &Syntax<'_>,
    text: &'s str,
    text: &str,
    text: String,
    token: u32,
    toks: &'s Tokens,
    Unadmitted(String, Status),
    Underscore { alone: bool },
    underscores: std::collections::BTreeMap<u32, bool>,
    unit: String,
    units: Texts<String>,
    units: Vec<(Span, String)>,
    Unsolved,
    use antt_terms::globals::{DefBody, ItemRef};
    use super::*;
    use {antt_terms::syntax::Tm, std::collections::BTreeSet};
    waiting: std::collections::VecDeque<Vec<usize>>,
    written: Option<source::Written<'b>>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = rows_of(&base);
    })
    })
    }))
    });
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
    };
    };
    };
#[allow(
#[allow(
#[allow(
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Debug)]
#[derive(Default)]
#[derive(Default)]
) -> Option<(Option<Span>, Vec<Span>)> {
) -> Result<Option<Place>, Declined> {
) -> Result<Place, Declined> {
);
)]
)]
)]
// ------------------------------------------------------------------------ what is compared
// ------------------------------------------------------------------------------ the blanks
// ------------------------------------------------------------------------------ the rounds
// ------------------------------------------------------------------------------ the syntax
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! ([`tree`]). THE PROMISE of an [`Answer`]: all its edits, applied together to the text it was
//! a person would write; where it is inserted is worked out on the syntax tree. So the edited text
//! and the same kernel items. Nothing is promised of some of them without the others. What cannot
//! asked about, give a text that this antt under these limits elaborates to the same statuses
//! be shown to keep the promise is declined, with a reason ([`Declined`]).
//! EVERY EDIT IS CHECKED BEFORE IT IS GIVEN OUT. The text that [`source`] writes is a guess at what
//! is elaborated again, here, and its kernel items are compared with the unedited file's
//! solution as an edit of the file's text, for `antt info`.
//! What antt filled in: for each written `_` and each omitted implicit argument of a file, the
/// [`answer`], but for [`Answer::caught`], which is left in `runs`.
/// [`answer`], in the session that is `held`.
/// [`Syntax`]'s texts while the tree is walked.
/// `f.site` begins at `token`.
/// `message` after the line and column of `at` in `text`.
/// `text` with `changes` made ([`Answer::changes`]).
/// `text` with `pieces` made; or the blanks of a piece that reaches into what an earlier one takes
/// A message's first line, cut after 300 characters.
/// A name, and the blanks whose texts are at fault for it.
/// An edited text, and for each inserted piece where it lies in it and whose it is.
/// Answer `req`.
/// At byte `offset` of the text asked about, take `delete` bytes out and put `insert` in.
/// be tried on top of them.
/// By declaration (`None`: those whose declaration was not found) and unit.
/// Each group's next set.
/// generated under it.) `in_blocks`: what named blocks declare, `X.f`.
/// How an edited text failed.
/// item under the unit it belongs to ([`unit_of`]).
/// kernel holds the type.
/// One blank on its way to an edit or a reason.
/// One blank, and what stands for it.
/// One piece of an edited text.
/// one text: by `part`, then by `rank`.
/// or a `where`-bound function, `f.@where.g`, `f.@where.g.@where.h`. (What else follows a declared name was
/// out.
/// Rows by where they are declared.
/// Take the declined out of the sets that wait and of those that are held.
/// Texts of the file, any two of them apart or nested, each with something known of it.
/// The blanks of one unit ([`unit_of`]): those shown to keep the promise together, and the sets still to
/// The elaborations of one answer.
/// The elaborator's rows, of what the file declares, names or sees, and of what was filled in: the same whatever else the session has opened.
/// The file's syntax tree, indexed for placing edits.
/// The fillings asked for, in source order.
/// The kernel's name for `item`. The types and constructors of one data declaration go by one name.
/// The most closing elaborations: after them nothing is given out.
/// The most edited texts that may fail to parse: after them what is on trial is given up.
/// The most elaborations of edited text for one answer, the closing ones apart.
/// The term that a `use` or `open` line of the file gives, if `d` is the definition that antt made of it.
/// The text of the declarations that touch `at`; or `at`, unless it lies in a line that binds or gives terms to those below it, which has its types from each of them.
/// the text's words begin that are parts of operators.
/// The unit that an item belongs to, by its kernel name after the file's prefix: a declaration, `f`,
/// there, the shorter text first; then what opens text that begins there, the longer first. Within
/// What one elaboration of the file left: each declaration's status, and a digest of each kernel
/// What stands in the next elaboration: all that is held, and with `trying` each group's next set.
/// What to ask about.
/// Where `g` is declared, as the resolutions of `c` say it.
/// Where a blank's text goes.
/// Where an implicit argument of the binary operator `g` goes, whose token in the application
/// Where the blank `f` is written; `Ok(None)`: the text writes it already. `row`: the declaration of the function that takes it; `parts`: where
/// Whether the kernel holds nothing to compare an edit of such a declaration with: it is neither admitted nor an axiom, of which the
/// Which of the pieces at one offset comes first. First what closes or follows text that ends
/// Why a blank gets no text.
/// Why nothing could be said of a file.
/// With it, all the places that have types.
const CLOSINGS: u32 = 8;
const NOT_BY_NAME: Declined = Declined::Place(
const UNPARSED: u32 = 256;
enum Failure {
enum Place {
fn answer_by(req: &Request<'_>, runs: &mut Runs<'_, '_>) -> Answer {
fn apply(text: &str, pieces: &[Piece]) -> Result<Edited, Vec<usize>> {
fn drop_declined(blanks: &Blanks<'_>, groups: &mut Groups) {
fn first_line(message: &str) -> String {
fn given_by_a_line(c: &Checked, d: DefId) -> Option<TmId> {
fn kernel_name(c: &Checked, item: KernelRef) -> Option<std::sync::Arc<str>> {
fn live(groups: &Groups, trying: bool) -> Vec<usize> {
fn operator_form(
fn place(
fn placed(text: &str, at: Span, message: &str) -> String {
fn rows_of(c: &Checked) -> Rows<'_> {
fn site_of(c: &Checked, g: &Global) -> (crate::scope::FileId, u32) {
fn tried(groups: &Groups) -> Vec<usize> {
fn unadmitted(status: Status) -> bool {
fn unit_of<'n>(rest: &'n str, in_blocks: &Set<&str>) -> &'n str {
impl Blanks<'_> {
impl Declined {
impl Edited {
impl Order {
impl Runs<'_, '_> {
impl State<'_> {
impl World {
impl<'b> Blanks<'b> {
impl<'s> Syntax<'s> {
impl<T> Texts<T> {
mod source;
mod tests {
mod whole_paths;
pub const ROUNDS: u32 = 32;
pub enum Declined {
pub fn answer(req: &Request<'_>) -> Answer {
pub fn answer_in(req: &Request<'_>, held: &session::Held) -> Answer {
pub fn edited(text: &str, changes: &[Change]) -> String {
pub mod tree;
pub struct Answer {
pub struct Change {
pub struct Filling {
pub struct Request<'a> {
pub struct Stopped {
pub(crate) fn groups_at(
pub(crate) use source::LONGEST;
struct Blanks<'b> {
struct Edited {
struct Group {
struct Order {
struct Piece {
struct Rows<'c> {
struct Runs<'r, 'a> {
struct State<'b> {
struct Syntax<'s> {
struct Texts<T> {
struct Walked {
struct World {
type BySite<'c> = Map<(crate::scope::FileId, u32), Vec<&'c Global>>;
type Groups = std::collections::BTreeMap<(Option<usize>, String), Group>;
type Wrong<'e> = (Vec<usize>, &'e str);
use antt_terms::syntax::{DefId, TmId};
use antt_text::names::{Made, Segment, bare, made_first, made_last, segments, where_bound};
use crate::ast::{GlobalId, ImplicitBinder};
use crate::cst::{Cst, Decl, DeclId, Expr, Item};
use crate::elab::error::ElabErrorKind;
use crate::elab::{Blank, Filled, Gather, Global, KernelRef};
use crate::hash::{Map, Set};
use crate::scope::{ResKind, Resolution};
use crate::session::{self, CheckOptions, Checked, Status};
use crate::span::Span;
use crate::token::{TokIx, Tokens};
use source::NameAs;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
