
















































































                                self.level(l);
                            for l in ls {
                            self.arg_label(*n);
                            self.len(ls.len());
                            self.tag(0);
                            self.tag(1);
                            self.tag(2);
                            self.tm(ast, *x);
                            self.tm(ast, *x);
                            }
                        .flatten(),
                        .holds(at)
                        .then(|| at.relative_to(extent.origin()))
                        Arg::Explicit(x) => {
                        Arg::Levels(ls) => {
                        Arg::Named(n, x) => {
                        h.str(&name(item.0));
                        h.str(&passes.text(&name));
                        h.str(path);
                        out.push((tk.text(*n).to_string(), *n));
                        self.arg_pat(p);
                        self.global(*c);
                        self.global(*c);
                        self.hint(*n);
                        self.hint(*n);
                        self.hint(*n);
                        self.labels(labels);
                        self.lists.insert(self.tk.binder_id(*n));
                        self.push(*n);
                        self.span(self.tk.span(*t));
                        self.str(self.tk.text(*t).trim_start_matches('?'));
                        self.tag(0);
                        self.tag(1);
                        self.tag(1);
                        self.tag(1);
                        self.tag(1);
                        self.tag(1);
                        self.tag(2);
                        self.tag(3);
                        self.tag(4);
                        self.tag(6);
                        self.tag(7);
                        self.tm(ast, *c);
                        self.tm(ast, *s);
                        self.tm(ast, *t);
                        self.tuple_pats(ps);
                        self.tuple_pats(ps);
                        self.u32(*d);
                        }
                        }
                        }
                    && *ast.get(*body) == Tm::Head(Head::Local(self.tk.binder_id(*x)))
                    && matches!(ast.get(*val), Tm::RecordLit(fields) if fields.is_empty())
                    (n.under.iter().chain([&n.field, &n.name])).for_each(|t| self.proj_tok(*t));
                    (tk.tokens().written_before(x.tok)).map_or((*k, true), |k| (k, false))
                    // (a place, and the spelling that one error message quotes from it)
                    // (antt's own token of a named hole holds the `?`, a host's name cannot)
                    // (in an order that is the same in every run)
                    // (what `tm` does on entering a term)
                    _ => self.opt_tok(*name),
                    axiom,
                    body,
                    break;
                    bundle,
                    Coercion::Coe => self.tag(0x15),
                    Coercion::Formal => self.tag(0x2A),
                    Coercion::Total => self.tag(0x2B),
                    con,
                    con_span,
                    crate::ast::Derived::Ap(c) => {
                    crate::ast::Derived::Below => self.tag(4),
                    crate::ast::Derived::BelowTy => self.tag(3),
                    crate::ast::Derived::Diag => self.tag(2),
                    crate::ast::Derived::Discrete => self.tag(9),
                    crate::ast::Derived::IsSet => self.tag(8),
                    crate::ast::Derived::NoConfusion => self.tag(0),
                    crate::ast::Derived::NoConfusionFn => self.tag(1),
                    crate::ast::Derived::RecBelow => self.tag(5),
                    crate::ast::Derived::Tail(c, d) => {
                    extent
                    false => *behind.in_a_key.get_or_init(digest),
                    for (item, path, passes) in paths {
                    for n in &c.names {
                    for p in pats {
                    h.finish()
                    instance,
                    let at = label.0.map_or(ast.span(t), |it| self.tk.span(it));
                    let b = BinderId::at_byte(next(12) as u32);
                    let before = self.stack.len();
                    let len = plain.len().saturating_sub(next(6) as usize) + 2;
                    let mut h = antt_text::hash::Sha256::new();
                    let mut paths = Vec::from_iter(&behind.paths);
                    LetPat::Arguments(n) => {
                    LetPat::Arguments(n) => {
                    LetPat::Instance(n) => self.push_as(*n, true),
                    LetPat::Instance(n) => {
                    LetPat::Name(n) => self.push(*n),
                    LetPat::Name(n) => {
                    LetPat::Record(labels, ps) => {
                    LetPat::Tuple(ps) => {
                    LetPat::Tuple(ps) | LetPat::Record(_, ps) => self.push_tuple_pats(ps),
                    match arg {
                    n.under.iter().chain([&n.field]).for_each(|f| self.tok(*f));
                    no_help,
                    None => self.tag(0),
                    None => self.tag(0),
                    None => self.tag(0),
                    None => self.tag(0xA9),
                    opaque,
                    ours.clear();
                    ours.pop();
                    ours.push(b);
                    ours.truncate(len);
                    out.push((tk.text(*f).to_string(), *f));
                    outside_in.push(rest);
                    own.iter().for_each(|own| self.fixity(*own));
                    paths.sort_by_key(|it| &it.1);
                    pats,
                    pattern,
                    plain.clear();
                    plain.pop();
                    plain.push(b);
                    plain.truncate(len);
                    return;
                    self.arg_pat(p);
                    self.arg_pat(q);
                    self.at = ast.span(t);
                    self.bool(own.is_some());
                    self.by_a_label();
                    self.by_a_label();
                    self.clause(ast, c);
                    self.fixity(*fx);
                    self.global(*g);
                    self.hidden_from_its_reach(false);
                    self.hidden_from_its_reach(true);
                    self.hint(*d);
                    self.hint(*t);
                    self.hint(first.name);
                    self.labels(labels);
                    self.labels(labels);
                    self.lam_binder(ast, b, &mut typed);
                    self.len(n.under.len());
                    self.len(n.under.len());
                    self.len(pats.len());
                    self.marks_of(ast, t);
                    self.member(*name);
                    self.operands(ast, args);
                    self.passes(&it.passes);
                    self.passes(passes);
                    self.pat(p);
                    self.pat(q);
                    self.pat(q);
                    self.pat_head(con);
                    self.place(*con_span);
                    self.proj_spans.extend((!self.in_context).then_some(at));
                    self.proj_tok(*fld);
                    self.push(*d);
                    self.push_arg_pats(pats);
                    self.scoped(m);
                    self.span(*at);
                    self.span(ast.span(t));
                    self.stack.clear();
                    self.stack.truncate(before);
                    self.str(&k.to_string());
                    self.tag(0);
                    self.tag(0x02);
                    self.tag(0x05);
                    self.tag(0x7F);
                    self.tag(0xA7);
                    self.tag(1);
                    self.tag(1);
                    self.tag(1);
                    self.tag(13);
                    self.tag(2);
                    self.tag(3);
                    self.tm(ast, *a);
                    self.tm(ast, *body);
                    self.tm(ast, *ty);
                    self.tm(ast, *x);
                    self.tm(ast, *x);
                    self.tm(ast, t);
                    self.tok(*f);
                    self.tok(*f);
                    self.told_ahead(n.ahead);
                    self.told_ahead(n.ahead);
                    self.tuple_pats(qs);
                    self.tuple_pats(qs);
                    self.u32((*n >> 32) as u32);
                    self.u32(*k);
                    self.u32(*n as u32);
                    self.u32(*which);
                    self.unfolds.push(*g);
                    Some(c) => {
                    Some(record) => self.global(*record),
                    Some(s) => {
                    Some(t) => {
                    Some(t) if self.likeness => {
                    t = *a;
                    t = *a;
                    t = *a;
                    t = *f;
                    t = *first;
                    todo.extend(qs.iter().rev().map(|q| (q, false)));
                    true => digest(),
                    unfoldable,
                    unfolding,
                    walk(tk, m, out);
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                "a group that lists module blocks is reached from an empty stack"
                "a use of the binder {id} has no binder in force (in the node at bytes {}..{})",
                "a written `_` is used as a variable (in the node at bytes {}..{})",
                "the name at bytes {}..{} is bound under itself",
                #[cfg(test)]
                (passes.rows()).for_each(|row| self.stable_name(GlobalId(row)));
                );
                .as_ref()
                .extend((all != 0).then_some((self.buf.len(), all)));
                .map_or(0, |line| 2 + 2 * u8::from(line.public));
                // (a group that admits its value is another group than one that only checks it)
                // (a place: where an error at an unnamed binder is reported)
                // (a tag of its own where it is meant from outside: the key of a tree that holds no such head stays as it was)
                // (each but "nowhere" was taken into the extent as it was noted)
                // (each member brings the enclosing blocks' parameters into force itself)
                // (places, of the name's parts as written: no elaboration reads them)
                // (places, of the operator's name parts as written)
                // (The first name, under which the group is reported. The other names decide nothing of how the group elaborates: each use is a
                // (the type and the value stand outside the pattern's names; the body under them)
                // (the use of `n` under `open f use {0 as n}` projects by the label, and its print, `f.0`, by the number)
                // (the value is held to have each field that the list names)
                // (what `tm` does on entering a term)
                // projection in its own group.)
                0
                0..=6 => {
                10 => {
                7..=9 => {
                _ => None,
                _ => self.opt_tok(*name),
                _ => {
                _ => {
                _ => {}
                _ if next(40) == 0 => {
                ArgPat::Explicit(_) => (*k, true),
                ArgPat::Named(x, _) => {
                args,
                args,
                assert_eq!(ours.distance(b), walked);
                at.start, at.end
                at.start, at.end
                BinderKind::Cof => 2,
                BinderKind::Explicit => 0,
                BinderKind::Implicit => 1,
                BinderKind::Instance => 3,
                body,
                body,
                cap,
                cases,
                continue;
                continue;
                crate::scope::Sealing {
                crate::span::Placed::Ticket(k) => Some(k),
                defines,
                dim,
                dim,
                distance
                enclosing.is_empty(),
                false => _ = self.defined.remove(&id),
                for (at, g) in unfolding {
                for (f, _) in &r.fields {
                for (f, x) in fs {
                for (f, x) in fs {
                for (n, own) in names.iter().zip(fixities) {
                for (which, n) in options {
                for b in bs {
                for c in &d.cons {
                for c in clauses {
                for Case {
                for d in dims {
                for m in members {
                for m in members {
                for n in names {
                for p in pats {
                for p in ps {
                for q in pats {
                for q in ps {
                for q in ps {
                head_parts,
                head_parts.iter().for_each(|at| self.place(*at));
                hi = hi.max(sp.end);
                hidden.push(k as u32);
                if !it.passes.is_empty() {
                if !self.shares(before, *ty, *repeats) {
                if let Some(first) = names.first() {
                if let Some(labels) = labels {
                if let Some(name) = defines {
                if passed {
                if self.likeness {
                if self.likeness {
                kind,
                kind,
                labels.iter().for_each(|label| self.tok(*label));
                let (sort, which) = (&it.sort, &it.which);
                let b = BinderId::at_byte(id);
                let before = self.stack.len();
                let before = self.stack.len();
                let before = self.stack.len();
                let before = self.stack.len();
                let before = self.stack.len();
                let before = self.stack.len();
                let d = self.local(*ix);
                let d = self.local(*ix);
                let digest = match self.likeness {
                let digest = || {
                let fixities = line.iter().flat_map(|line| &line.fixities);
                let here = std::mem::take(&mut self.stack);
                let index = self.local(ix);
                let mut typed = None;
                let name = |g| (self.name_of)(GlobalId(g)).to_string();
                let nowhere = at.placed() == crate::span::Placed::Nowhere;
                let origin = extent.origin();
                let passed = !passes.is_empty();
                let walked = plain.iter().rev().position(|p| *p == b).map(|d| d as u32);
                line,
                line,
                marker,
                match contents {
                match kind {
                match name {
                match pat {
                match pat {
                match record {
                match scrut {
                match ty {
                match which {
                matches!(ast.get(*ty), Tm::Type(Level::Num(0)))
                motives,
                name,
                name.start, name.end
                name_at,
                names,
                None => self.tag(0),
                None => self.tag(0),
                op,
                openee,
                options,
                out.extend(defines.map(|name| (tk.text(name).to_string(), name)));
                out.push((tk.text(d.name).to_string(), d.name));
                out.push((tk.text(r.name).to_string(), r.name));
                own,
                parts,
                pat: LetPat::Name(x),
                Pat::Anon(t) => self.push(*t),
                Pat::Con { pats, .. } => todo.extend(to_bind(self.tk, pats)),
                Pat::Hyp(y, h) => [y, h].into_iter().for_each(|t| self.push(*t)),
                Pat::Tuple(qs) | Pat::Record(.., qs) => {
                Pat::Var(t) => self.push_as(*t, instance),
                pats,
                r,
                r,
                record,
                repeats,
                s,
                s,
                scrut,
                self.arg_label(*field);
                self.arg_label(*n);
                self.at = ast.span(t);
                self.binders(ast, bs);
                self.binders(ast, bs);
                self.binders(ast, bs);
                self.bool(behind.of_the_header);
                self.bool(false);
                self.bool(labels.is_some());
                self.bool(true);
                self.both_ways.get_or_insert(name);
                self.buf.extend_from_slice(&digest.0);
                self.cof(a);
                self.cof(a);
                self.cof(b);
                self.cof(b);
                self.cof(body);
                self.cof(c);
                self.cof(c);
                self.con_set(cands);
                self.con_set(cands);
                self.data(ast, d);
                self.dim(*a);
                self.dim(*b);
                self.dim(*d);
                self.faces(ast, faces);
                self.faces(ast, faces);
                self.fault.get_or_insert(NoKey::NoListOfArguments(self.at));
                self.fault.get_or_insert(NoKey::Unbound(id, self.at));
                self.global(*g);
                self.global(*g);
                self.global(*g);
                self.global(*sort);
                self.global(*tactic);
                self.head(ast, h);
                self.hint(*a);
                self.hint(*b);
                self.hint(*dim);
                self.hint(*dim);
                self.hint(*name);
                self.hint(*name);
                self.hint(*t);
                self.hint(*t);
                self.hint(*t);
                self.labels(labels);
                self.labels(labels);
                self.len(bs.len());
                self.len(bs.len());
                self.len(cases.len());
                self.len(clauses.len());
                self.len(dims.len());
                self.len(fs.len());
                self.len(fs.len());
                self.len(members.len());
                self.len(names.len());
                self.len(names.len());
                self.len(pats.len());
                self.len(pats.len());
                self.len(ps.len());
                self.len(ps.len());
                self.len(ps.len());
                self.len(unfolding.len());
                self.level(a);
                self.level(b);
                self.level(l);
                self.level(l);
                self.levels_passed(passes);
                self.marks_of(ast, t);
                self.marks_of(ast, t);
                self.member(*n);
                self.member(*name);
                self.member(*name);
                self.member(*t);
                self.member(*t);
                self.member(*t);
                self.of_a_let = false;
                self.of_a_let = true;
                self.pat(p);
                self.pat(p);
                self.pat(p);
                self.pat_head(con);
                self.place(*name_at);
                self.place(ast.span(t));
                self.proj_tok(*field);
                self.push(*dim);
                self.push(*dim);
                self.push(*name);
                self.push(*t);
                self.push(*t);
                self.push(*t);
                self.push_as(*name, field.instance);
                self.push_as(*t, *kind == BinderKind::Instance);
                self.push_tuple_pats(parts);
                self.push_tuple_pats(ps);
                self.push_tuple_pats(ps);
                self.record(ast, r);
                self.relative(
                self.relative((!nowhere).then(|| at.relative_to(origin).expect("in the group")));
                self.span(*at);
                self.span(*span);
                self.span(*span);
                self.span(ast.span(t));
                self.span(self.tk.span(*t));
                self.stable_name(*g);
                self.stable_name(*g);
                self.stack = here;
                self.stack.pop();
                self.stack.pop();
                self.stack.pop();
                self.stack.truncate(before);
                self.stack.truncate(before);
                self.stack.truncate(before);
                self.stack.truncate(before);
                self.stack.truncate(before);
                self.stack.truncate(before);
                self.str(&refusal.message.finding());
                self.str(by);
                self.str(by);
                self.str(digits);
                self.str(written);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0);
                self.tag(0x01);
                self.tag(0x06);
                self.tag(0x07);
                self.tag(0x08);
                self.tag(0x0A);
                self.tag(0x0B);
                self.tag(0x0C);
                self.tag(0x0D);
                self.tag(0x0E);
                self.tag(0x11);
                self.tag(0x12);
                self.tag(0x13);
                self.tag(0x14);
                self.tag(0x16);
                self.tag(0x17);
                self.tag(0x18);
                self.tag(0x19);
                self.tag(0x1A);
                self.tag(0x1B);
                self.tag(0x1C);
                self.tag(0x1D);
                self.tag(0x1E);
                self.tag(0x20);
                self.tag(0x21);
                self.tag(0x22);
                self.tag(0x23);
                self.tag(0x24);
                self.tag(0x25);
                self.tag(0x26);
                self.tag(0x27);
                self.tag(0x28);
                self.tag(0x29);
                self.tag(0x2C);
                self.tag(0x2D);
                self.tag(0xA1);
                self.tag(0xA2);
                self.tag(0xA3);
                self.tag(0xA4);
                self.tag(0xA5);
                self.tag(0xA6);
                self.tag(0xAA);
                self.tag(0xB9);
                self.tag(0xBB);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(1);
                self.tag(10);
                self.tag(2);
                self.tag(2);
                self.tag(2);
                self.tag(2);
                self.tag(2);
                self.tag(2);
                self.tag(2);
                self.tag(3);
                self.tag(3);
                self.tag(3);
                self.tag(3);
                self.tag(3);
                self.tag(4);
                self.tag(4);
                self.tag(4);
                self.tag(4);
                self.tag(5);
                self.tag(5);
                self.tag(5);
                self.tag(6);
                self.tag(8);
                self.tag(9);
                self.tag(if it.from_outside { 11 } else { 7 });
                self.tag(if passed { 12 } else { 1 });
                self.tm(ast, *a);
                self.tm(ast, *a);
                self.tm(ast, *a);
                self.tm(ast, *a);
                self.tm(ast, *body);
                self.tm(ast, *body);
                self.tm(ast, *body);
                self.tm(ast, *body);
                self.tm(ast, *by);
                self.tm(ast, *cap);
                self.tm(ast, *cap);
                self.tm(ast, *line);
                self.tm(ast, *line);
                self.tm(ast, *list);
                self.tm(ast, *of);
                self.tm(ast, *of);
                self.tm(ast, *openee);
                self.tm(ast, *r);
                self.tm(ast, *r);
                self.tm(ast, *r);
                self.tm(ast, *s);
                self.tm(ast, *s);
                self.tm(ast, *s);
                self.tm(ast, *ty);
                self.tm(ast, *val);
                self.tms(ast, a);
                self.tms(ast, a);
                self.tms(ast, a);
                self.tms(ast, args);
                self.tms(ast, members);
                self.tms(ast, motives);
                self.tms(ast, own.as_slice());
                self.tms(ast, xs);
                self.tok(*a);
                self.tok(*b);
                self.tok(*t);
                self.tok(*x);
                self.tok(t);
                self.told_ahead(line.ahead.map(|(_, row)| (row, None)));
                self.tubes(ast, tubes);
                self.tubes(ast, tubes);
                self.tuple_pats(parts);
                self.tuple_pats(ps);
                self.tuple_pats(ps);
                self.ty(ast, *cod);
                self.ty(ast, *ty);
                self.ty(ast, *ty);
                self.u32(*id);
                self.u32(*k);
                self.u32(*k);
                self.u32(*k);
                self.u32(*n);
                self.u32(*shape);
                self.u32(*times);
                self.u32(d);
                self.u32(d);
                self.u32(from);
                self.u32(index);
                self.u32(k);
                self.u32(options.len() as u32);
                self.u32(to);
                self.u64(*n);
                self.u64(u64::MAX - 1);
                self.u64(u64::MAX);
                self.uses.push((self.at, id, distance));
                shape,
                Some((Some(first), rest)) if matches!(ast.get(*first), Tm::OpApp { .. }) => {
                Some(_) if self.likeness && !kind.is_implicit() => self.tag(1),
                Some(a) => {
                Some(fx) => {
                tactic,
                Tm::App(f, arg) => {
                Tm::Proj(a, fld) => {
                Tm::ProjN(a, k, _) if self.likeness => {
                Tm::ProjN(a, k, label) => {
                true => _ = self.defined.insert(id),
                tubes,
                TuplePat::Anon(_) => self.tag(1),
                TuplePat::Name(t) => {
                TuplePat::Name(t) | TuplePat::Anon(t) => self.push(*t),
                TuplePat::Record(labels, qs) => {
                TuplePat::Tuple(qs) => {
                TuplePat::Tuple(qs) | TuplePat::Record(_, qs) => todo.extend(qs.iter().rev()),
                ty,
                ty: Some(ty),
                unreachable!("entered at an operator application, and followed only into one")
                val,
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
                } in cases
                },
                };
                };
            !unfolding.is_empty(),
            #[cfg(test)]
            (0, 0)
            (all.into_iter().rev()).map(move |(_, p)| (p.pattern(), in_brackets(p)))
            (cands.to_mut()).sort_by_cached_key(|g| (self.name_of)(*g));
            (false, _) => {}
            (self.lo, self.hi)
            (true, _) => self.span(at),
            (true, crate::span::Placed::Nowhere) => self.note(at),
            ),
            ),
            ),
            );
            *axiom,
            *instance,
            *no_help && !self.likeness,
            *opaque,
            *pattern,
            *private,
            *unfoldable,
            .collect();
            .filter_map(|(at, _)| match at.placed() {
            // (a binder apart from the label is a hint, as any binder's name is)
            // (a field is in force for the fields after it)
            // (a host may give one id to two binders, of which one is in force at a time)
            // (A LABEL is a part of the type, in a likeness too, where a binder's name is left out.)
            // (an id is a place's first byte, and a host may name a binder where another of its binders is a `_`. Only one of an id is in force at a time)
            // (an implicit binder is found by its name)
            // (an inner link's place lies in the outermost's text)
            // (its `where`-bound functions are lifted to kernel items under the declaration's
            // (no key comes of this walk, `finish_checked` says so: the number is never hashed into a
            // (not hashed: derived from the group's text, which the key already covers)
            // (the set's name and the members': so a group's key moves when the list of a set that it names does)
            // (the type stands under none of the pattern's names)
            // (transient: no finished group holds one, so no key does)
            // (where the name stands is a place, and places stay out of a key)
            // compares it (elab/mod.rs ModulePrefix) — an inserted block above re-elaborates below
            // key anyone uses)
            // name — `f.@where.g` — and get reports, but no table global of their own)
            // the block's NUMBER is part of the key: rows record it and sibling application
            // transient pattern forms: unreachable from a finished group's roots, hashed anyway
            _ => false,
            _ => self.bytes.0 <= at.start && at.end <= self.bytes.1,
            _ => self.places.push((at, 1)),
            _ => self.tm(ast, t),
            _ if self.likeness && self.has_no_field(ast, t) => self.no_field(),
            _ if self.likeness => {}
            all.push((t, self.in_context));
            all.retain(|(t, in_a_telescope)| !in_a_telescope || stack.in_force(tk.binder_id(*t)));
            all.sort_by_key(|(k, p)| match p {
            ArgPat::Explicit(p) => {
            ArgPat::Named(n, p) => {
            assert!(seen.insert(tag), "{tag:#04X} is written twice");
            assert_eq!(ours.len(), plain.len());
            ast,
            at: crate::span::Span { start: 0, end: 0 },
            blanks: Default::default(),
            body,
            body,
            body,
            both_ways: None,
            bound_in_the_group: _,
            budget,
            buf: Vec::new(),
            by_a_plugin: false,
            byte: self.bytes.0,
            bytes: (lo, hi),
            checking: true,
            cites: false,
            ClauseLhs::Alias => self.tag(0),
            ClauseLhs::Patterns {
            cof,
            cof,
            Cof::And(a, b) => {
            Cof::Eq(a, b) => {
            Cof::Forall(t, body) => {
            Cof::Or(a, b) => {
            Cof::Var(ix) => {
            cof_span,
            cof_span,
            cons,
            crate::names::Origin::Generated { by, .. } => {
            crate::names::Origin::Given { by, .. } => {
            crate::names::Origin::Written(_) => {}
            crate::scope::OpenedFrom::Global(g) => {
            crate::scope::OpenedFrom::Lent => self.tag(0xB7),
            crate::scope::OpenedFrom::Parameter(k) => {
            crate::scope::OpenedFrom::Used(g, passes) => {
            crate::scope::OpenedFrom::UsedBehind(_) if self.checking => {}
            crate::scope::OpenedFrom::UsedBehind(behind) => {
            crate::span::Placed::Ticket(k) => self.tickets.binary_search(&k).is_ok(),
            debug_assert!(
            defined: Default::default(),
            dim,
            Dim::One => self.tag(1),
            Dim::Var(ix) => {
            Dim::Zero => self.tag(0),
            else {
            every_binder: None,
            false => s,
            false => Vec::new(),
            false => {}
            false if !self.blanks.is_empty() => _ = self.blanks.remove(&id),
            fault: None,
            field,
            field_binders,
            field_fixities,
            field_opened,
            field_public,
            fields,
            fixities,
            fixity,
            for (at, times) in runs {
            for at in ast.probes_dropped() {
            for at in labels {
            for id in 0..12 {
            for n in names {
            guest: None,
            head,
            Head::Con(cands) => {
            Head::Derived(it) => {
            Head::FromOutside(g) => {
            Head::Global(g, passes) => {
            Head::Hole { name, contents } => {
            Head::Local(ix) => {
            Head::Opened { k } => {
            Head::Placeholder => self.tag(6),
            Head::ProjOf { of, field } => {
            Head::Sibling(t) => {
            Head::Where(t) => {
            head_parts: _,
            hi: 0,
            if !names.is_empty() {
            if !self.likeness {
            if !self.lists.remove(&x) {
            if !self.shares(&mut before, *ty, *repeats) {
            if apart {
            if let Some(t) = name {
            if matches!(ast.get(t), Tm::Sub(..)) {
            if nameable.contains(text) && (!only_lets || self.defined.contains(b)) {
            if self.of_an_instance.insert(id, instance) == Some(!instance) {
            if sp.placed() == crate::span::Placed::Written && sp.start >= lo {
            if t != outermost && matches!(ast.get(t), Tm::App(..) | Tm::Proj(..) | Tm::ProjN(..)) {
            if text == "_" || !b.nameable() {
            in_a_telescope: false,
            in_context: false,
            k.members.entry(t).or_insert(place);
            k.members.entry(t).or_insert(place);
            kind,
            labels,
            LamBinder::Annotated { labels, parts, ty } => {
            LamBinder::Anon(t) => {
            LamBinder::Implicit { field, name } => {
            LamBinder::Name(t) => {
            LamBinder::Record(labels, ps) => {
            LamBinder::Tuple(ps) => {
            LamBinder::Typed { name, ty, repeats } => {
            lent,
            let (tk, stack) = (self.tk, &self.stack);
            let all = own | u8::from(ast.is_meant_from_outside(t)) << 6;
            let apart = x != f && !self.likeness;
            let Binder {
            let distance = self.local(x);
            let in_brackets = |p: &ArgPat| matches!(p, ArgPat::Named(x, _) if x.instance);
            let mark = line
            let mark = mark | u8::from(!names.is_empty()) << 3 | u8::from(apart) << 4;
            let mut all: Vec<_> = ps.iter().enumerate().collect();
            let n = (self.name_of)(g);
            let names = line.as_ref().map_or(&[][..], |line| &line.names);
            let Some(text) = self.spelled.get(b).map(|t| tk.text(*t)) else {
            let tag = u8::from_str_radix(&text[at + call.len()..][..2], 16).expect("two digits");
            let Tm::OpApp {
            let x = BinderId::unpacked(x);
            Level::Blank => self.tag(4),
            Level::Max(a, b) => {
            Level::Num(n) => {
            Level::Param(k) => {
            Level::Plus(l, n) => {
            levels,
            lhs,
            likeness: false,
            lists: Default::default(),
            lo: u32::MAX,
            marked: Vec::new(),
            marker.iter().for_each(|at| self.place(*at));
            marks: Vec::new(),
            match a {
            match args.split_first() {
            match ast.get(t) {
            match fx {
            match name {
            match next(12) {
            match p {
            match p {
            match p {
            match self.of_a_let {
            members: crate::hash::Map::default(),
            modules,
            name,
            name,
            name,
            name_of,
            nameable.insert(text);
            NoKey::BoundUnderItself(name) => panic!(
            NoKey::NoListOfArguments(at) => panic!("a list of arguments is misused at {at:?}"),
            NoKey::TooDeep(_) => panic!("the group nests deeper than the stack can follow"),
            NoKey::Unbound(id, at) => panic!(
            NoKey::UsesABlank(at) => panic!(
            None => Ok(parts),
            None => self.tag(0),
            None => self.tag(2),
            None => {
            None => {}
            of_a_let: false,
            of_an_instance: Default::default(),
            opened,
            opened.iter().for_each(|g| self.stable_name(*g));
            operator,
            outside_in.push(faces);
            params,
            params,
            parts.iter().for_each(|at| self.place(*at));
            Pat::Anon(t) => {
            Pat::Con { con, span, pats } => {
            Pat::Hyp(a, b) => {
            Pat::Record(span, labels, ps) => {
            Pat::Tuple(ps) => {
            Pat::Var(t) => {
            PatHead::Con(cands) => {
            PatHead::Def(g) | PatHead::As(g, _) => {
            PatHead::Rest => self.tag(3),
            PatHead::Sibling(t) => {
            pats,
            places: Vec::new(),
            private,
            proj_spans: Vec::new(),
            referenced: Vec::new(),
            referenced_set: crate::hash::Set::default(),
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
            ScopedKind::Data(d) => {
            ScopedKind::Data(d) => {
            ScopedKind::Function { name, .. } => out.push((tk.text(*name).to_string(), *name)),
            ScopedKind::Function { name, ty, clauses } => {
            ScopedKind::Mutual(members) => {
            ScopedKind::Mutual(members) => {
            ScopedKind::Open {
            ScopedKind::Open { defines, .. } => {
            ScopedKind::Record(r) => {
            ScopedKind::Record(r) => {
            ScopedKind::Ruleset { name, .. } => out.push((tk.text(*name).to_string(), *name)),
            ScopedKind::Ruleset { name, list } => {
            sealing:
            seed % below
            seed ^= seed << 13;
            seed ^= seed << 17;
            seed ^= seed >> 7;
            self.at = *cof_span;
            self.at = *cof_span;
            self.bool(*hidden);
            self.bool(minted);
            self.bool(some);
            self.buf.extend_from_slice(&n.to_le_bytes());
            self.buf.extend_from_slice(&n.to_le_bytes());
            self.buf.extend_from_slice(s);
            self.buf.push(b as u8);
            self.buf.push(t);
            self.cof(cof);
            self.cof(cof);
            self.faces(ast, faces);
            self.fault.get_or_insert(NoKey::BoundUnderItself(name));
            self.fault.get_or_insert(NoKey::NoListOfArguments(self.at));
            self.fault.get_or_insert(NoKey::UsesABlank(self.at));
            self.fixity(*f);
            self.fixity(*fixity);
            self.global(*g);
            self.global(*g);
            self.global(*instance);
            self.head(ast, op);
            self.hi = self.hi.max(sp.end);
            self.hint(*dim);
            self.len(args.len());
            self.len(at);
            self.len(names.len());
            self.len(opened.len());
            self.len(opened.len());
            self.len(runs.len());
            self.len(s.len());
            self.len(self.marked.len());
            self.len(unfolding.len());
            self.level(least);
            self.lists.insert(x);
            self.lists.remove(&id);
            self.lo = self.lo.min(sp.start);
            self.marked
            self.member(*f);
            self.members.entry(t).or_insert(place);
            self.operands(ast, rest);
            self.passes(passes);
            self.place(*cof_span);
            self.place(*cof_span);
            self.pop();
            self.proj_spans.push(self.tk.span(t));
            self.push(*dim);
            self.push(*x);
            self.push_arg_pats(pats);
            self.referenced.push(g);
            self.scoped(w);
            self.span(*at);
            self.spelled.insert(id, t);
            self.stable_name(*field);
            self.stack = enclosing;
            self.stack.in_force_now().collect::<Vec<BinderId>>(),
            self.stack.pop();
            self.str(&n);
            self.str(&passes.text(&|_| String::new()));
            self.str(&self.tk.src()[lo as usize..hi as usize]);
            self.str(name);
            self.tag(0x03);
            self.tag(0x09);
            self.tag(0xA8);
            self.tag(0xAB);
            self.tag(0xAC);
            self.tag(0xAD);
            self.tag(0xBA);
            self.tag(0xBC);
            self.tag(0xBF);
            self.tag(0xFC);
            self.tag(0xFD);
            self.tag(0xFE);
            self.tag(0xFF);
            self.tag(marks);
            self.tag(match kind {
            self.tag(u8::from(*public) | mark);
            self.telescope(ast, binders);
            self.text_and_places(bytes, &runs);
            self.tk,
            self.tm(ast, *body);
            self.tm(ast, *body);
            self.tm(ast, *ty);
            self.tm(ast, *x);
            self.tok(*l);
            self.tok(*l);
            self.tok(*t);
            self.tok(t);
            self.too_deep = Some(self.at);
            self.ty(ast, *ty);
            self.u32(*at);
            self.u32(*k);
            self.u32(*nlev);
            self.u32(*under);
            self.u32(distance);
            self.u32(self.stack.distance(*id).unwrap_or(u32::MAX));
            self.u64(u64::MAX - 2);
            self.unfolds.push(*g);
            Some((b, None)) => drop(self.place.remove(&b)),
            Some((b, Some(below))) => drop(self.place.insert(b, below)),
            Some((last, times)) if *last == at => *times = times.saturating_add(1),
            Some(crate::span::Relative::Bytes(from, to)) => {
            Some(crate::span::Relative::Ticket(k)) => {
            Some(distance) => {
            Some(t) => {
            Some(why) => Err(why),
            span,
            spelled: Default::default(),
            stack: Binders::default(),
            t = *a;
            telescopes: Vec::new(),
            through,
            ticket: self.tickets.first().copied().unwrap_or(0),
            tickets,
            tk,
            Tm::App(..) | Tm::Proj(..) | Tm::ProjN(..) => self.spine(ast, t),
            Tm::Back(a) => {
            Tm::Brought { by, members } => {
            Tm::Coe {
            Tm::Cof(c) => {
            Tm::Com {
            Tm::Dim(d) => {
            Tm::Elim {
            Tm::Ext(dims, a, faces) => {
            Tm::F => self.tag(0x10),
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Head(h) => {
            Tm::I => self.tag(0x0F),
            Tm::InS(a) => {
            Tm::Lam(bs, body) => {
            Tm::Let {
            Tm::Let { pat, ty, val, body } => {
            Tm::Numeral(digits) => {
            Tm::OpApp { .. } => self.operators(ast, t),
            Tm::OutS(a) => {
            Tm::PatAnon(_) => self.tag(0x1F),
            Tm::PatHyp(a, b) => {
            Tm::PatNest(p) => {
            Tm::PatTuple(ps) => {
            Tm::PatVar(t) => {
            Tm::Pi(bs, cod) => {
            Tm::Prf(c) => {
            Tm::RecordLit(fields) if self.likeness && fields.is_empty() => self.no_field(),
            Tm::RecordLit(fs) => {
            Tm::RecordUpdate(of, fs) => {
            Tm::RecTy(bs, labels) => {
            Tm::RecTy(fields, _) => fields.is_empty(),
            Tm::Refused(refusal) => {
            Tm::Sub(..) => self.restrictions(ast, t),
            Tm::Sys(faces) => {
            Tm::Tactic {
            Tm::Text(written) => {
            Tm::Times(bs) => {
            Tm::Tuple(xs) => {
            Tm::Type(l) => {
            Tm::Unfold(unfolding, body) => {
            Tm::V(a) => {
            Tm::Vin(a) => {
            Tm::Vproj(a) => {
            too_deep: None,
            true => _ = self.blanks.insert(id),
            true => g.ast.marks(crate::trees::lower::MADE),
            true => s.trim_start_matches('.'),
            ty,
            ty,
            under,
            unfolds: Vec::new(),
            unfolds: Vec::new(),
            uses: Vec::new(),
            where_,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = ast.get(t)
            } = b;
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } else if let Some(line) = line {
            })
            });
            });
            };
            };
        &mut self,
        ((key, self.referenced, extent), none)
        (fault, binders, both_ways, parts)
        (lo, hi): (u32, u32),
        (self.lo, self.hi, self.in_a_telescope) = (own.0, own.1, false);
        (self.lo, self.hi, self.in_a_telescope) = (u32::MAX, 0, true);
        (self.marks, self.by_a_plugin) = (around, by);
        (self.place.get(&b)).map(|p| self.stack.len() as u32 - 1 - p)
        (self.stack.iter().rev().position(|it| it.0 == b)).map(|d| d as u32)
        );
        *self = Binders::default();
        // (a binder that antt inserted, as for a field that a pattern passes over, shadows nothing, where a written one of that name does)
        // (a fixed stream: xorshift)
        // (a key is what a cache hit goes by: every build with debug assertions, the test suite's
        // (a look-up goes by whether an instance was admitted, also one that it does not try)
        // (a loop, so that it never stops short as the rest of the walk does when the stack runs
        // (an operator of the blocks' own, a parameter or a definition, has no labels and no field)
        // (antt's own token of a projection holds the dot, a host's does not)
        // (each gets a note)
        // (every field is named, here and in the rest of the walk: the module's head says why)
        // (for a key in the order given: this file's head says why)
        // (nor does one at a ticket: whether it is the group's own cannot be told)
        // (Of the binders that the walk came to in the blocks' telescopes, the parameters are those that are still in force. One inside a parameter's type binds nothing
        // (one byte of flags: 1 private, 2 abstract, 4 an `unfolding` list follows, 8 `unfoldable`, 16 an axiom, 32 `pattern`, 64 no advice is wanted, which no text says, 128 `instance`)
        // (the mark stands where a written name's length does: no text is this long)
        // (the parameters stay in force for the index telescope and every constructor; `scoped` pops them)
        // (the parentheses around an operand hang on the levels)
        // (where antt alone has read the text, the text fixes the marks)
        // A field `⦃x⦄` that the pattern passes over is bound where it would be written: `(k, false)` sorts before the written argument `k`.
        // a fixity declaration names the group's operator but may stand on its own line far
        // a projection name written inside the group (`r.f`, possibly its last token) counts
        // a term's span covers the punctuation between its parts (arrows, the parentheses round a part), so the extent takes that in
        // above it: hashed, not part of the extent either
        // among them, also walks down the stack and compares)
        // and the group's own TEXT, first token to last: a record reproduces its report at byte
        // but lies outside the group's own text: it must not widen the group's extent, or every
        // for the group.)
        // group in a `module _` block would carry all its earlier siblings in its key (one edit
        // layout — must be as recorded; what lies between GROUPS stays out of every key
        // low: callers rely on every binder being pushed)
        // positions relative to the group's start, so what lies between its tokens — comments,
        // put back
        // re-keying everything below it). Each telescope's text goes in by an extent of its own.
        // reached with, its enclosing clauses' binders over the blocks' parameters: that stack is
        // the enclosing CONTEXT — the module blocks' level parameters and telescopes — is hashed
        // the enclosing module blocks' parameters come into force from nothing, outermost first. A
        // The names that `open` lines above the group bring decide how its texts are printed. Nothing is
        // The patterns come last first, for the stack below, each with whether `⦃ ⦄` binds it.
        // the spellings of the nearer binders that a text can name
        // to the extent; one that names an `open`ed item stands in the `open` above and does not
        // where-function lists no blocks (scope/decls.rs `where_function`) and stands under what it was
        // written for a group that stands under none. (No reference: whoever prints one of the names looks at the rows.)
        ];
        assert!(seen.len() > 50, "{} tags were found", seen.len());
        assert_eq!(its, (all, whole.bytes, &whole.unfolds));
        budget.check_thread();
        budget: antt_terms::StackBudget,
        budget: antt_terms::StackBudget,
        budget: antt_terms::StackBudget,
        budget: antt_terms::StackBudget,
        budget: antt_terms::StackBudget,
        budget: antt_terms::StackBudget,
        context: &[u8],
        crate::span::Origin {
        debug_assert_eq!(self.found(b), self.walked(b));
        extent
        extent.unfolds = std::mem::take(&mut self.unfolds);
        fixity.inspect(|fixity| self.fixity(*fixity));
        fn to_bind<'p>(tk: Toks<'_>, ps: &'p [ArgPat]) -> impl Iterator<Item = (&'p Pat, bool)> {
        for (((f, ty), fx), ((public, line), x)) in fields.iter().zip(field_fixities).zip(marks) {
        for (at, _) in text.match_indices(call) {
        for (at, g) in unfolding {
        for (at, instance, passes, hidden) in ast.instances_told() {
        for (at, marks) in std::mem::take(&mut self.marked) {
        for (bytes, runs) in std::mem::take(&mut self.telescopes) {
        for (crate::scope::ModuleId(id), binders, nlev) in modules {
        for (id, name) in names {
        for (k, b) in in_force.iter().enumerate().rev() {
        for (k, least) in ast.level_bounds() {
        for (t, f) in fixities {
        for (t, place) in group.members().into_iter().zip(0..) {
        for (t, place) in group.members().into_iter().zip(0..) {
        for (t, place) in members.into_iter().flatten().zip(0..) {
        for _ in 0..40_000 {
        for a in args {
        for b in bs {
        for ConDecl { names, ty } in cons {
        for Face {
        for faces in outside_in.into_iter().rev() {
        for g in cands.iter() {
        for l in &levels[..module_levels.min(levels.len())] {
        for l in &levels[module_levels.min(levels.len())..] {
        for p in ps {
        for rest in outside_in.into_iter().rev() {
        for some in [told.is_some(), row.is_some(), fixity.is_some()] {
        for sp in &labels {
        for Tube {
        for w in where_ {
        for x in xs {
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        group: &Scoped,
        GroupKey {
        hidden.into_iter().rev().for_each(|k| self.u32(k));
        if !nowhere && !matches!(sp.placed(), crate::span::Placed::Ticket(_)) {
        if !opened.is_empty() {
        if !runs.is_empty() && !labels.is_empty() {
        if !runs.is_empty() {
        if !self.blanks.is_empty() && self.blanks.contains(&id) {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.checking {
        if !self.in_context {
        if !self.likeness && self.tk.binder_id(t).is_inserted() {
        if !self.likeness {
        if !self.likeness {
        if !self.lists.is_empty() && self.lists.contains(&id) {
        if !self.lists.is_empty() {
        if !self.marks.is_empty() {
        if !unfolding.is_empty() {
        if (self.cites || !self.checking) && self.referenced_set.insert(g) {
        if *bundle {
        if *under > 0 && !self.likeness {
        if ast.derives_nothing() && !self.likeness {
        if let ClauseLhs::Patterns {
        if let Some((_, opened)) = ast.refused_for_a_form().filter(|_| !self.likeness) {
        if let Some(all) = &mut self.every_binder {
        if let Some(all) = &mut self.every_binder {
        if let Some(field) = field {
        if let Some(fixity) = fixity {
        if let Some(x) = passes.binder() {
        if minted || !self.marked.is_empty() {
        if modules.is_empty() {
        if self.checking && !self.cites {
        if self.checking {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.gives_out() {
        if self.is_outside() {
        if self.is_outside() || self.checking || !self.placed_by_a_host() {
        if self.likeness {
        if self.likeness {
        if self.stack.in_force(id) {
        if self.too_deep.is_none() && self.budget.exhausted() {
        if std::mem::replace(&mut self.guest, here) == here {
        k
        k
        k.buf
        k.buf.extend_from_slice(b"antt group key 2\0");
        k.buf.reserve(4096);
        k.checking = false;
        k.cites = true;
        k.every_binder = Some(Vec::new());
        k.likeness = true;
        k.no_key().is_none().then_some((k.buf, k.referenced))
        k.referenced.sort();
        k.scoped(group);
        k.scoped(group);
        k.scoped(group);
        k.scoped(group);
        k.str_bytes(context);
        k.uses
        KeyParts,
        labels.iter().for_each(|label| self.tok(*label));
        labels.iter().for_each(|l| self.str(l));
        lent.iter().for_each(|o| self.opened(o));
        let (binders, both_ways) = (k.every_binder.take().unwrap_or_default(), k.both_ways);
        let (lo, mut hi) = if self.lo <= self.hi {
        let (mut ours, mut plain) = (Binders::default(), Vec::<BinderId>::new());
        let (parts, fault) = k.has_walked();
        let (parts, none) = self.finish_inner(group);
        let (row, fixity) = told.unwrap_or_default();
        let (text, call) = (include_str!("key.rs"), concat!("self.tag(", "0x"));
        let (tk, in_force) = (
        let around = std::mem::replace(&mut self.marks, own);
        let before = self.stack.len();
        let below = self.place.insert(b, self.stack.len() as u32);
        let by = std::mem::replace(&mut self.by_a_plugin, g.ast.plugins().next().is_some());
        let bytes = Some((self.lo, self.hi)).filter(|(lo, hi)| lo <= hi);
        let Clause {
        let crate::scope::OpenedHere {
        let DataDecl {
        let enclosing = std::mem::take(&mut self.stack);
        let extent = Extent {
        let guest = ast.guest(t).filter(|_| !self.likeness);
        let here = guest.map(|g| (ast.tree(), g.from));
        let id = self.tk.binder_id(t);
        let its = (cited, extent.bytes, &extent.unfolds);
        let key = (!self.checking).then(|| Sha256::digest(&self.buf));
        let labels = std::mem::take(&mut self.proj_spans);
        let lent = guest.map_or(&[][..], |g| &g.lent);
        let marks = [
        let marks = field_public.iter().zip(field_opened).zip(field_binders);
        let members = (!self.checking).then(|| group.members());
        let minted = self.tk.tokens().minted;
        let module_levels: usize = modules.iter().map(|(_, _, n)| *n as usize).sum();
        let mut before = None;
        let mut cands = std::borrow::Cow::Borrowed(cands);
        let mut extent = self.text_and_places((lo, hi), &runs);
        let mut hidden = Vec::new();
        let mut k = GroupKey::begin(tk, name_of, b"", antt_terms::StackBudget::UNLIMITED);
        let mut k = GroupKey::begin(tk, name_of, b"", antt_terms::StackBudget::UNLIMITED);
        let mut k = GroupKey::begin(tk, name_of, b"", budget);
        let mut k = GroupKey::checking(tk, name_of, budget);
        let mut k = GroupKey::checking(tk, name_of, budget);
        let mut k = GroupKey::unhashed(tk, name_of, budget);
        let mut nameable: crate::hash::TextSet<&str> = crate::hash::TextSet::default();
        let mut next = |below: u64| {
        let mut outside_in: Vec<&[Face]> = Vec::new();
        let mut outside_in: Vec<&[Option<TmRef>]> = Vec::new();
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut seen = std::collections::BTreeSet::new();
        let mut tickets: Vec<u32> = (runs.iter())
        let mut todo: Vec<_> = ps.iter().rev().collect();
        let mut todo: Vec<_> = to_bind(self.tk, ps).collect();
        let name = self.tk.span(t);
        let names = guest.map_or(&[][..], |g| &g.names);
        let none = self.no_key();
        let nowhere = self.in_a_telescope && sp.placed() == crate::span::Placed::Nowhere;
        let outer = self.stack.len();
        let outermost = t;
        let own = (self.lo, self.hi, std::mem::take(&mut self.places));
        let own = match self.placed_by_a_host() && !self.checking && !self.likeness {
        let own = self.marks.get(t.0 as usize).copied().unwrap_or(0);
        let places = std::mem::replace(&mut self.places, own.2);
        let RecordDecl {
        let runs = std::mem::take(&mut self.places);
        let s = self.tk.text(t);
        let s = self.tk.text(t);
        let Scoped {
        let shares = before.replace(ty) == Some(ty) && repeats;
        let tokens = self.tk.tokens();
        let told = told.filter(|_| !self.likeness);
        loop {
        loop {
        match &g.kind {
        match (self.placed_by_a_host(), at.placed()) {
        match ast.get(t) {
        match ast.get(t) {
        match ast.get(t) {
        match at {
        match at.placed() {
        match b {
        match c {
        match d {
        match h {
        match h {
        match head {
        match kind {
        match l {
        match lhs {
        match none {
        match p {
        match p {
        match self.places.last_mut() {
        match self.stack.distance(id) {
        match self.stack.pop() {
        match self.tk.origin(t) {
        match self.tk.tokens().kind(t) == TokKind::Rw(Rw::Underscore) {
        match t {
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        opened.iter().for_each(|o| self.opened(o));
        Option<crate::span::Span>,
        Option<NoKey>,
        passes.rows().for_each(|row| self.global(GlobalId(row)));
        row.inspect(|row| self.stable_name(*row));
        runs: &[(crate::span::Span, u32)],
        self.at = ast.span(t);
        self.binders(ast, binders);
        self.binders(ast, params);
        self.binders(ast, params);
        self.bool(*lent);
        self.bool(*operator);
        self.bool(fixity.is_some());
        self.bool(guest.is_some_and(|g| g.instances_aside));
        self.bool(instance);
        self.bool(labels.rest);
        self.finish_checked(group).unwrap_or_else(|why| match why {
        self.found(b)
        self.found(b).is_some()
        self.has_walked()
        self.hint(t);
        self.in_context && !self.in_a_telescope
        self.in_context = false;
        self.in_context = false;
        self.in_context = true;
        self.in_context = true;
        self.len(bs.len());
        self.len(cands.len());
        self.len(cons.len());
        self.len(fields.len());
        self.len(fixities.len());
        self.len(fs.len());
        self.len(hidden.len());
        self.len(labels.len());
        self.len(labels.len());
        self.len(lent.len());
        self.len(levels.len());
        self.len(modules.len());
        self.len(names.len());
        self.len(ps.len());
        self.len(ts.len());
        self.len(where_.len());
        self.len(xs.len());
        self.levels_passed(passes);
        self.marks_of(ast, t);
        self.member(*name);
        self.member(*name);
        self.names_of_a_guest(ast, t);
        self.note(sp);
        self.push_as(t, false);
        self.scoped(group);
        self.span(*span);
        self.span(ast.span(t));
        self.span(ast.span(t));
        self.span(self.tk.span(t));
        self.stable_name(g);
        self.stack.is_empty()
        self.stack.iter().map(|(b, _)| *b)
        self.stack.len()
        self.stack.push((b, below));
        self.stack.push(id);
        self.stack.truncate(before);
        self.stack.truncate(outer);
        self.str(match self.likeness {
        self.str(name);
        self.str(s);
        self.str_bytes(s.as_bytes());
        self.tag((0..8).map(|k| u8::from(marks[k]) << k).sum());
        self.tag(0x04);
        self.tag(0x2E);
        self.tag(0xA0);
        self.tag(0xB0);
        self.tag(0xB8);
        self.tag(assoc as u8);
        self.tag(if shares { 1 } else { 2 * u8::from(repeats) });
        self.telescopes.push((bytes.unwrap_or_default(), places));
        self.tm(ast, *body);
        self.tm(ast, *ty);
        self.tm(ast, *ty);
        self.tm(ast, t);
        self.tok(tok);
        self.too_deep.is_some()
        self.too_deep.map(NoKey::TooDeep).or(self.fault)
        self.u32(level);
        self.u32(self.members.get(&t).copied().unwrap_or(u32::MAX));
        self.u32(through.map_or(0, |k| k + 1));
        self.u64(n as u64);
        Self::scoping_fault_and_binders(tk, name_of, group, budget).0
        shares
        tickets.dedup();
        tickets.sort_unstable();
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tk: Toks<'t>,
        tokens.minted || !tokens.handles.is_empty() || self.by_a_plugin
        Vec<(TokIx, bool)>,
        while let Some((p, instance)) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Tm::Sub(a, faces) = ast.get(t) {
        while self.len() > len {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = c;
        } = d;
        } = g;
        } = lhs
        } = o;
        } = r;
        } else {
        } else {
        } in fs
        } in ts
        })
        });
        };
        };
        };
        };
    #[allow(clippy::type_complexity)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[inline(never)]
    #[test]
    #[test]
    ) -> (
    ) -> Extent {
    ) -> Option<(Vec<u8>, Vec<GlobalId>)> {
    ) -> Option<NoKey> {
    ) -> Self {
    ) -> Self {
    ) -> Self {
    ) -> Vec<(crate::span::Span, BinderId, u32)> {
    ) -> Vec<u8> {
    ) {
    // (while a group is only checked, `checking`, nothing is written)
    // ---- terms ----
    // ---- the group ----
    ///
    /// ([`Scoped::members`])
    /// ([`Self::scoping_fault_and_binders`])
    /// ([`Self::span`]). For a name that stands in no text, a mark
    /// (`Head::Sibling`, `Head::Where`, `PatHead::Sibling`): the declaring token by its text, and which of
    /// (generated, or given) and its maker (`by`) are hashed before its text: a report shows a
    /// (spec §5.7): no verdict hangs on anything else in their reach, so at a hole only the binders that a `let` binds are noted (`only_lets`). Binders' names are in no likeness otherwise. A print that has to
    /// (tests) every use of a local the walk has passed: the node that holds it, its binder, and
    /// (tests) For every use of a local variable in `group` and the groups nested in it, the span
    /// (tests) The fault alone.
    /// [`Ast::marks`] of that arena
    /// [`Binders::distance`] by a walk down the stack.
    /// [`Binders::distance`] is what a walk down a plain stack finds, after any run of the operations the
    /// [`crate::scope::OpenedName::ahead`]. A likeness leaves it out: a built tree has none, and must equal the reading of its print.
    /// [`Extent::unfolds`]
    /// [`Self::finish_checked`] for a group known to be well scoped (tests): panics otherwise.
    /// [`Self::finish_checked`] gives such a group no key.
    /// [`Self::tm`] of a signature, of a binder's or a field's type, or of a Π's codomain. There a text's `record {}` is the record type with no field, which a host builds as another node: a likeness takes them for one.
    /// `budget`. `None` if none. The session calls this on every group of a checked file or an
    /// `finish` they widen only the extent's end, and only if they do not begin before it — so a
    /// a `module _` block's number, the name that an `open` line is reported under, the `.` and the `?` that antt's own tokens of a projection and of a
    /// A global by its stable name, as [`Self::global`] writes it, that the group does not refer to.
    /// a name by which the walk finds nothing: a binder's, or one that the group declares, which is found by its number here (whoever compares two likenesses
    /// A place that the walk leaves out of a text's key, since the group's own text fixes it. ("Nowhere", which a host may give where it has
    /// a plug-in has made nodes of the arena that the walk stands in
    /// a projection-name token by its text; its span is set aside (`proj_spans`) rather than
    /// A run of restrictions `x [φ ↦ u] [ψ ↦ v] …`, walked as a LOOP, so that a flat run of any
    /// a span inside the group (a clause's, a pattern's) or a telescope: widens that one's extent,
    /// A telescope, each named binder coming into force after its type (the caller pops them).
    /// a token by its TEXT (a name, a numeral): never by its index; its span widens the extent
    /// A use of a local variable: returns what is hashed for it, its distance in binders from the
    /// a use of this binder, in the node at this span, has no binder in force
    /// A use whose binder is not in force is remembered ([`Self::finish_checked`] then gives no key)
    /// A λ binder, coming into force after its type if it has one (`before`: the type of the last typed binder).
    /// already serialized by the caller. `budget` is the calling thread's.
    /// An application spine or projection chain, walked as a LOOP from the outside in (head
    /// An enclosing block's telescope. It has an extent of its own, which does not widen the group's.
    /// An operator application, walked as a LOOP down its FIRST operand while that is one too: a
    /// An operator's operands in order, each present or absent (a section's hole).
    /// and "present" mark for its first operand, from the outside in; the foot's operands; then
    /// and counts as distance 0. A use of a written `_` is remembered too, whatever its distance. Every use of a variable comes here: a term's, an operator's head, a
    /// and every edit above would miss the record.)
    /// and hashes nothing
    /// and position `tm` has just noted.
    /// and the group has no key ([`Self::finish_checked`])
    /// argument, then the head.
    /// As [`Self::begin`], for a group that no record is looked up or made for: [`Self::finish_checked`] gives no key and no tickets, and the rest as after `begin`.
    /// be (written, given, generated), a binder's name where nothing finds the binder by it, the text of a name that the group declares,
    /// binder is what is hashed for it ([`Self::local`]): the number its de Bruijn index was when a
    /// binder's id is a byte offset, or a number in the front end's table, and must not reach a key.
    /// binder's scope): a group with one has no key ([`Self::finish_checked`]) and is refused where groups are checked
    /// blocks' parameters, then (for a where-function) its enclosing clauses' pattern variables, then
    /// build id, the options (`allow_holes`, natives, whether hover types are recorded),
    /// by the enclosing context (level parameters, module-block telescopes)
    /// Called on entry to each recursive function of the walk: whether it has run out of stack,
    /// chain of a left-associative operator `a + b + c …`, or a run of postfix operators, nests
    /// costs nothing, and the group's text does not hold the name.) Its anchor widens the extent as a
    /// dimension's, a cofibration's.
    /// each binder's topmost place
    /// each level's remaining operands from the inside out. `t` is a [`Tm::OpApp`] whose span and
    /// Each tag that is written in hexadecimal is written once, so that no two forms go into a key under one tag. The test
    /// entry before it admits it (`session/entry.rs` `check_group`), and on every group of a module
    /// every binder passed inside the group. A use's distance from the top of this stack to its
    /// every global the group refers to, in first-met order, deduplicated
    /// fault either way
    /// force would be made up, a use of a written `_` and a name bound in its own binder's scope are faults too, for which a group is refused, and a walk that
    /// from the node at this span on, the group nests too deep for the walk's stack budget
    /// generated binder otherwise than a written one of the same spelling. (Nothing recorded is
    /// group's text never reaches back to an `open` line above it
    /// here or earlier.
    /// holds the declared names' texts beside them). As [`Self::tok`]; no part of a likeness
    /// How many binders are in force.
    /// How many binders in force stand above `b`'s topmost place in force; `None` if it has none.
    /// In a likeness, at a call of a tactic and at a hole: which of the binders in force a nearer one of its spelling hides, each by how far out it is bound. A tactic reaches what
    /// in a likeness: the token of each binder that the walk has come to
    /// in a likeness: those of them that a `let` binds
    /// in that walk: of each binder so far, whether it binds an instance
    /// in that walk: the first name that binds an instance at one binder and none at another
    /// its own binder's scope; or, in place of these, that the group nests too deep for
    /// key's walk makes, with binders that stand twice.
    /// keys are the same keys, `tests/entry.rs` `the_keys_of_a_fixed_text_are_what_they_were`). A
    /// known to show a GIVEN name otherwise than a written one. It is marked all the same: the mark
    /// last), so that a flat `f x₁ … xₙ` of any length takes no stack: each link's tag and
    /// length takes no stack (the operator resolver nests such a run by a loop of its own, so no
    /// module's is not), so this does not panic on any of these faults.
    /// name is a projection named by the `open` statement's token): hashed by text, but at
    /// named hole hold, the order of the constructors that share a name, how the record type with no field is said ([`Self::ty`], [`Self::has_no_field`]). Put in: at a tactic's call, which variables a nearer one of their spelling hides; at a hole, which `let`s ([`Self::hidden_from_its_reach`]).
    /// names can share a text (`go` under two clauses), and the elaborator goes by the token
    /// no probed descent has gone down it before this walk. It writes what [`Self::tm`] would write
    /// none at another, if there is one. And what [`Self::unhashed`] gives, which is of use only if there is no fault.
    /// not in the next, misses the record.
    /// nothing to say, is noted and does not count as text of the group: it would stretch that text back to the file's first byte,
    /// of each node that has a mark: how much had been written when the walk came to it, and the marks
    /// of the node that holds the use and its de Bruijn index as this walk counts it: what the
    /// one of the group's declared names, where it is declared and where it is mentioned
    /// outermost first; beside each, the place further down at which the same binder stands too
    /// parameter of a `module _` block around the group. (Where the group nests too deep: of those that the walk came to.) And the place of a name that binds an instance at one binder and
    /// part of the key, since a record's report names places. Where in the text the group stands is not, nor with which number its
    /// position `tm` has just noted.
    /// probed descent has gone down it before this walk). It writes what [`Self::tm`] would write
    /// ran out of stack has not seen the whole group. A key is taken outside any declaration's task,
    /// reads this file's own text.
    /// respell one of two alike brings the hidden one into reach. A binder with a generated name is cited by no spelling: nothing hides it, and it hides nothing.
    /// same id is in force
    /// scope checker's tests print a local by, now that a use holds no index.
    /// SHA-256 update per tag and token)
    /// So a print that spells it like another binder in force, and so hides one of the two, has another likeness; at a hole, if the hidden one is a `let`'s.
    /// so that nothing would catch an unwinding
    /// spans of projection-name tokens, which may lie OUTSIDE the group (a use of an `open`ed
    /// Start a key: `context` is whatever outside the group decides its elaboration — the kernel
    /// that imports syntax, but not on another module elaborated as an import: there
    /// the [`crate::ast::Guest`] that the walk stands in: its arena and its first node
    /// The binder whose name is token `t` comes into force.
    /// The binders in force, outermost first.
    /// the binders that come into force now are a `let`'s
    /// the byte extent of the group's OWN tokens met so far (min start, max end); not widened
    /// the distance hashed for it
    /// the extents and places of those telescopes, hashed at `finish` as the group's own are
    /// the first scoping fault met (a use whose binder is not in force or is a written `_`, or a name bound in its own
    /// The first scoping fault of `group` and the groups nested in it: a use of a local variable
    /// the group's declared names that token is, the first if it declares several. Two declared
    /// the ids of the binders in force where the walk stands, outermost first: the enclosing module
    /// the ids whose latest binder, of those that the walk has come to, is a written `_` ([`NoKey::UsesABlank`]). A pop leaves them: a use outside the binder's scope is a
    /// The key, or why the group has none: the number hashed for a use of a local with no binder in
    /// The labels of a record's pattern: each says which field its part is, so it is in a likeness too, where a binder's name is left out.
    /// the name at this span (for a generated name: anchored there) is bound while a binder of the
    /// the node at this span uses a binder that is a written `_`, which takes a slot and which nothing can mention
    /// the node at this span uses the variable of a `let` that lists a module's arguments as a term, or another variable for those
    /// the node at which the walk ran out of stack, if it did: it has gone no further down since,
    /// the node the walk stands at (the one that holds the use of a local being hashed)
    /// the resource limits in force, the module name —
    /// the same of those that list a module's arguments ([`NoKey::NoListOfArguments`])
    /// The same; `instance`: `⦃ ⦄` or `let instance` binds it.
    /// the serialization so far, hashed once at `finish` (one pass over a buffer rather than a
    /// the stack that the walk may use: it recurses as deep as the group nests, outside any task,
    /// The tag of a projection by a label. A likeness writes a projection by a number as one, on purpose; a key keeps the two apart.
    /// the term at the foot, then the faces from the inside out. `t` is a [`Tm::Sub`] whose span
    /// The topmost binders go until `len` are in force.
    /// the walk hashes nothing: nothing is written, no global is named and no place is noted
    /// the walk notes every binder that it comes to ([`Self::scoping_fault_and_binders`])
    /// the walk stands in an enclosing block's telescope: `lo`, `hi` and `places` are the telescope's ([`Self::telescope`])
    /// The walk writes a LIKENESS and no key ([`Self::likeness`]): what two readings of one tree share, whoever made their names. Left out: how a name came to
    /// there as deep as it is long, and the operator resolver builds it by a loop of its own, so
    /// thing wherever the group stands at a later install.
    /// though `checking`, the walk notes the globals that the group refers to ([`Self::unhashed`])
    /// tickets begin. How far they lie from one another is: a host that asks for other tickets between a group's own in one run, and
    /// top of the stack to its binder (what was its de Bruijn index when a use carried one: the
    /// use carried one
    /// walking the first operand as it walks the others: each level's tag, operator, operand count
    /// walking the restricted term as it walks any other: each level's tag from the outside in, then
    /// What `group` has in common with any other reading of the same tree, in which the same items have the same names by `name_of`: the tree as a key's walk
    /// What a key is the hash of, less the group's own text: the tree, with no place in it. By it a test holds two readings to one tree.
    /// what its `unfolding` lines and `unfold … in` forms name
    /// What the core is told of a node beside its form (`crate::trees::lower`). Under a host no text fixes it.
    /// what they build as they like, at tickets or at ranges of the text. Where antt alone has read the text, the tree and the text fix every place.
    /// Where a host places what the group holds ([`Self::placed_by_a_host`]): the places of the group's own nodes and names, in the order of the walk, each run of one place
    /// Where a host places what the group holds, `at` is the next place of the group, or of the telescope that the walk stands in.
    /// Where the group begins: what its places are kept relative to.
    /// Where the walk comes into a term that was read for a host: what its prints go by.
    /// Whether `at` lies in the group: in its own text, or among its tickets. The key covers both, so such a place is a place of the same
    /// Whether `t` is the record type with no field, as a host builds it, or as a print writes it where nothing says that a type is meant: `let T : Type 0 = record {} in T`.
    /// Whether a binder of type `ty` is the `y` of `(x y : A)`, whose node was hashed for the binder `before` it. The tag says whether the type follows.
    /// Whether a host or a plug-in has placed nodes of the group: the table is one that a host made, or has given out a ticket, or a plug-in has built here. They place
    /// Whether the walk stands at a block's level parameter or a fixity line: a name there is hashed, but no extent takes its span.
    /// which is what confines a panic, and not every group keyed was checked first (an imported
    /// which of the group's declared names each declaring token is, the first if it declares several
    /// whoever made the call could cite where it stands (`Cx::writable_or_generated_in`). So does whoever fills a hole, and a blank in a `let` that they can use waits for the hole
    /// whose binder is not in force or is a written `_`, with the span of the node that holds it, or a name bound inside
    /// widening the extent now
    /// With it: the items that the tree cites, each once, in order of their ids. `None`: the walk met a scoping fault, or ran out of stack.
    /// With it: the token of every binder of `group` and of the groups nested in it, at any depth, in the order in which the walk comes to them, each with whether it is a
    /// with its length. Hashed at `finish`, each counted from where the group begins ([`Extent::origin`]). Which node stands where is then
    /// writes it, with no place in it, less what hangs on who made its names (the field `likeness` says what). (The tests' `tree`, but for that.)
    /// Writes the text from `lo` to `hi`, and the places `runs`, each counted from where that text or its tickets begin.
    /// written name's place does.
    at: crate::span::Span,
    blanks: crate::hash::Set<BinderId>,
    both_ways: Option<crate::span::Span>,
    BoundUnderItself(crate::span::Span),
    budget: antt_terms::StackBudget,
    budget: antt_terms::StackBudget,
    buf: Vec<u8>,
    by_a_plugin: bool,
    checking: bool,
    cites: bool,
    defined: crate::hash::Set<BinderId>,
    every_binder: Option<Vec<(TokIx, bool)>>,
    fault: Option<NoKey>,
    fn a_binders_distance_is_what_a_walk_down_the_stack_finds() {
    fn arg_label(&mut self, ArgLabel { tok, instance }: ArgLabel) {
    fn arg_pat(&mut self, p: &ArgPat) {
    fn binders(&mut self, ast: &Ast, bs: &[Binder]) {
    fn bool(&mut self, b: bool) {
    fn by_a_label(&mut self) {
    fn checking(
    fn clause(&mut self, ast: &Ast, c: &Clause) {
    fn clear(&mut self) {
    fn cof(&mut self, c: &Cof) {
    fn con_set(&mut self, cands: &[GlobalId]) {
    fn data(&mut self, ast: &Ast, d: &DataDecl) {
    fn dim(&mut self, d: Dim) {
    fn distance(&self, b: BinderId) -> Option<u32> {
    fn faces(&mut self, ast: &Ast, fs: &[Face]) {
    fn finish_inner(mut self, group: &Scoped) -> (KeyParts, Option<NoKey>) {
    fn fixity(&mut self, Fixity { assoc, level }: Fixity) {
    fn found(&self, b: BinderId) -> Option<u32> {
    fn gives_out(&mut self) -> bool {
    fn global(&mut self, g: GlobalId) {
    fn has_no_field(&self, ast: &Ast, t: TmRef) -> bool {
    fn has_walked(mut self) -> (KeyParts, Option<NoKey>) {
    fn head(&mut self, ast: &Ast, h: &Head) {
    fn hidden_from_its_reach(&mut self, only_lets: bool) {
    fn hint(&mut self, t: TokIx) {
    fn in_force(&self, b: BinderId) -> bool {
    fn in_force_now(&self) -> impl Iterator<Item = BinderId> + '_ {
    fn is_empty(&self) -> bool {
    fn is_outside(&self) -> bool {
    fn labels(&mut self, labels: &Labels) {
    fn lam_binder(&mut self, ast: &Ast, b: &LamBinder, before: &mut Option<TmRef>) {
    fn len(&mut self, n: usize) {
    fn len(&self) -> usize {
    fn level(&mut self, l: &Level) {
    fn levels_passed(&mut self, passes: &crate::ast::Passes) {
    fn local(&mut self, id: BinderId) -> u32 {
    fn marks_of(&mut self, ast: &Ast, t: TmRef) {
    fn member(&mut self, t: TokIx) {
    fn names_of_a_guest(&mut self, ast: &Ast, t: TmRef) {
    fn no_field(&mut self) {
    fn no_hexadecimal_tag_is_written_twice() {
    fn no_key(&self) -> Option<NoKey> {
    fn note(&mut self, at: crate::span::Span) {
    fn opened(&mut self, o: &crate::scope::OpenedHere) {
    fn operands(&mut self, ast: &Ast, args: &[Option<TmRef>]) {
    fn operators(&mut self, ast: &Ast, mut t: TmRef) {
    fn opt_tok(&mut self, t: Option<TokIx>) {
    fn passes(&mut self, passes: &crate::ast::Passes) {
    fn pat(&mut self, p: &Pat) {
    fn pat_head(&mut self, h: &PatHead) {
    fn place(&mut self, at: crate::span::Span) {
    fn placed_by_a_host(&self) -> bool {
    fn pop(&mut self) {
    fn proj_tok(&mut self, t: TokIx) {
    fn push(&mut self, b: BinderId) {
    fn push(&mut self, t: TokIx) {
    fn push_arg_pats(&mut self, ps: &[ArgPat]) {
    fn push_as(&mut self, t: TokIx, instance: bool) {
    fn push_tuple_pats(&mut self, ps: &[TuplePat]) {
    fn record(&mut self, ast: &Ast, r: &RecordDecl) {
    fn relative(&mut self, at: Option<crate::span::Relative>) {
    fn restrictions(&mut self, ast: &Ast, mut t: TmRef) {
    fn scoped(&mut self, g: &Scoped) {
    fn shares(&mut self, before: &mut Option<TmRef>, ty: TmRef, repeats: bool) -> bool {
    fn span(&mut self, sp: crate::span::Span) {
    fn spine(&mut self, ast: &Ast, mut t: TmRef) {
    fn stable_name(&mut self, g: GlobalId) {
    fn str(&mut self, s: &str) {
    fn str_bytes(&mut self, s: &[u8]) {
    fn tag(&mut self, t: u8) {
    fn telescope(&mut self, ast: &Ast, binders: &[Binder]) {
    fn text_and_places(
    fn tm(&mut self, ast: &Ast, t: TmRef) {
    fn tms(&mut self, ast: &Ast, xs: &[TmRef]) {
    fn tok(&mut self, t: TokIx) {
    fn told_ahead(&mut self, told: Option<crate::scope::RowOpened>) {
    fn truncate(&mut self, len: usize) {
    fn tubes(&mut self, ast: &Ast, ts: &[Tube]) {
    fn tuple_pats(&mut self, ps: &[TuplePat]) {
    fn ty(&mut self, ast: &Ast, t: TmRef) {
    fn u32(&mut self, n: u32) {
    fn u64(&mut self, n: u64) {
    fn walk(tk: Toks<'_>, g: &Scoped, out: &mut Vec<(String, TokIx)>) {
    fn walked(&self, b: BinderId) -> Option<u32> {
    group: &Scoped,
    guest: Option<(u32, u32)>,
    hi: u32,
    if let (Ok((_, cited, extent)), Ok((_, all, whole))) = (walked, &hashed) {
    in_a_telescope: bool,
    in_context: bool,
    let hashed = GroupKey::begin(tk, &|_| "".into(), &[], budget).finish_checked(group);
    let mut out = Vec::new();
    likeness: bool,
    lists: crate::hash::Set<BinderId>,
    lo: u32,
    marked: Vec<(usize, u8)>,
    marks: Vec<u8>,
    members: crate::hash::Map<TokIx, u32>,
    name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
    NoListOfArguments(crate::span::Span),
    of_a_let: bool,
    of_an_instance: crate::hash::Map<BinderId, bool>,
    out
    place: crate::hash::Map<BinderId, u32>,
    places: Places,
    proj_spans: Vec<crate::span::Span>,
    pub bytes: (u32, u32),
    pub fn begin(
    pub fn finish(self, group: &Scoped) -> KeyParts {
    pub fn finish_checked(self, group: &Scoped) -> Result<KeyParts, NoKey> {
    pub fn holds(&self, at: crate::span::Span) -> bool {
    pub fn origin(&self) -> crate::span::Origin {
    pub referenced: Vec<GlobalId>,
    pub tickets: Vec<u32>,
    pub unfolds: Vec<GlobalId>,
    pub(crate) fn indices(
    pub(crate) fn likeness(
    pub(crate) fn scoping_fault(
    pub(crate) fn scoping_fault_and_binders(
    pub(crate) fn tree(
    pub(crate) fn unhashed(
    referenced_set: crate::hash::Set<GlobalId>,
    spelled: crate::hash::Map<BinderId, TokIx>,
    stack: Binders,
    stack: Vec<(BinderId, Option<u32>)>,
    telescopes: Vec<((u32, u32), Places)>,
    tk: Toks<'_>,
    tk: Toks<'t>,
    too_deep: Option<crate::span::Span>,
    TooDeep(crate::span::Span),
    Unbound(BinderId, crate::span::Span),
    unfolds: Vec<GlobalId>,
    use super::*;
    uses: Vec<(crate::span::Span, BinderId, u32)>,
    UsesABlank(crate::span::Span),
    walk(tk, group, &mut out);
    walked: &Result<KeyParts, NoKey>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Default)]
) {
// ---- the byte encoding: a tag byte per construct, lengths before sequences, strings
// Copyright 2026 Anthropic PBC
// length-prefixed; nothing clever, only injective ----
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (`crate::names::NameTable::place`). Neither the tree nor the text fixes which node stands where. So under a table that a host made, or
//! (children are hashed in place in a fixed order, so the hash is of the TREE).
//! [`rhash`] unprompted.
//! `Span`/`TokIx` is either dropped or replaced by the token's text; but see "What a host built" below), the arena's node numbering
//! and a count. Whoever adds a table beside `Table::derived` and `Table::fields` must come to
//! caller's `name_of` returns — the kernel name; ids are per-run), constructor candidate sets by
//! changes with anything that decides how the group elaborates short of OTHER declarations'
//! content (which the group's READS pin), and with
//! decide; it does not decide for them. A field that is only a PLACE stays out, like every span.
//! down application spines and projection chains, runs of restrictions and chains of a
//! elsewhere: as deep as the group nests (the type of a group `(x y : A)` once), checking the caller's stack budget at each level. A group that it cannot follow to the
//! end has no key ([`NoKey::TooDeep`]).
//! exact relative positions): a comment or re-indentation inside a declaration re-elaborates
//! field added later stops the build (for `rhash`: in `incr/row.rs`) until someone says whether it goes in. That makes them
//! free of absolute positions, of the group as the scope checker resolved it — so that it
//! group's declared names that token is, the
//! group's level parameters by name, its enclosing `module _` blocks by NUMBER and telescope,
//! group's own text, first token to last, IS in the key (so that a record's report reproduces at
//! group's resolved syntax with binder NAMES by text (they are printing hints of the items and
//! its `private` flag and declared fixities, the names that `open` lines above it bring. What stays out: spans and token indices (every
//! left-associative operator, each of which the front end builds by a loop, and recurses
//! Not reached: `Ast` and `Table`, which this file cannot take apart, some of their fields being
//! nothing outside the group: comments, blank lines and edits between OTHER declarations. The
//! one order by then, `Elaborating::shared_names_in_one_order`), siblings and `where` functions by the text of their declaring token and by which of the
//! private; and the kernel's `Def`, `DataDecl` and `RecordDecl`, of which [`rhash`] reads a hash, names
//! record counts its places from there. Outside it (an enclosing block's header) a place reaches no
//! record: `incr::reuse::make_record` refuses a report with a position outside the group's text.
//! stable names IN THE ORDER GIVEN (`search` tries them so, and a refusal names the first; the session has put them into
//! that declaration alone. The text of each enclosing block's telescope is in the key too, since elaboration reads text that the tree does not hold (`?0 x` is read as a blank, `_ x` is refused, and the two have one tree).
//! that has given out a ticket, and in a group for which a plug-in has built nodes, the places of the group's own nodes and names go into the key, in the order of the walk, each counted from
//! The KEY of a scoped declaration group (crate::incr): SHA-256 over a canonical serialization,
//! the report), literals and numerals, references to globals by their STABLE name (what the
//! The same walk yields the globals the group REFERS to (for its scope-level reads). It loops
//! The walk, and [`rhash`], take each struct apart with every field named and no `..`, so that a
//! What a host built. A host places each node as it likes: at a range of its text, or, if the node stands in no text, at a ticket
//! What goes in: the build id and options (by the caller, [`GroupKey::begin`]); every node of the
//! where the group begins ([`Extent`]), and those of each enclosing telescope, counted from where that begins. A projection's label counts where it stands among these.
//! Within the group's own text that text fixes a place, counted from where the group begins, and a
/// (token, global) pairs an elaboration would have returned. In declaration order; a name can
/// a `mutual` block's members' — each with its text: what an installed record's rows are matched against to give the scope checker the
/// A group key under construction.
/// binder without a walk down the stack: under a nest as deep as its text is long, that walk at each
/// Holds what a walk with no hash gave of `group` to what the walk that hashes gives. Every test that checks with no record pack comes here.
/// How far a group reaches: in the source (first token start, last token end); and, for a group that a host built, which of its table's
/// its constructors', a record's and its fields',
/// occur more than once (constructors of two sorts of one block sharing a spelling).
/// Runs of one place, each with its length.
/// The binders in force, as a stack that also knows where each stands, so that a use finds its
/// The tokens at which a scoped group DECLARES table globals — the function's, a data type's and
/// tickets something of the group stands at, in rising order.
/// use made the key's cost quadratic in the depth.
/// What a finished key walk yields: the key, if it was hashed, the globals referred to, and the group's extent.
/// Why a group has no key.
impl Binders {
impl Extent {
impl<'a, 't> GroupKey<'a, 't> {
mod binders_tests {
mod tags_tests {
pub enum NoKey {
pub fn declared_tokens(tk: Toks<'_>, group: &Scoped) -> Vec<(String, TokIx)> {
pub struct Extent {
pub struct GroupKey<'a, 't> {
pub type KeyParts = (Option<Digest>, Vec<GlobalId>, Extent);
pub use super::row::rhash;
pub(crate) fn is_as_hashed(
pub(crate) use super::row::RHASHES;
struct Binders {
type Places = Vec<(crate::span::Span, u32)>;
use antt_text::hash::{Digest, Sha256};
use crate::ast::*;
use crate::scope::{Clause, ClauseLhs, ConDecl, DataDecl, RecordDecl, Scoped, ScopedKind, Toks};
use crate::token::{Rw, TokIx, TokKind};
}
}
}
}
}
}
}
}
}
}
}
