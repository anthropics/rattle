





























































































                                    format!("{} = {}", dim(i), u8::from(end))
                                "`{name} = …` without a preceding type signature `{name} : …` (every definition is annotated)"
                                "expected the definition of `{sig_name}` after its type signature, found one for `{name}`"
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                                "the type signature of `{prev}` must be followed by its definition `{prev} = …`"
                                .chain(dc.cons.iter().map(|(m, s, _)| (m, s)))
                                .filter(|(m, _)| m.as_str() == n)
                                .iter()
                                .map(|(m, s)| (m, s))
                                .map_or(dspan, |(_, s)| *s);
                                .names
                                .nth(usize::from(twice))
                                .with_refs(Some(&self.refs));
                                antt_terms::data::DataSig::name_error(clash, |n| env.duplicate(n));
                                antt_terms::data::NameClash::Taken(n) => (n, false),
                                antt_terms::data::NameClash::Twice(n) => (n, true),
                                con: c as u32,
                                data: id,
                                data: id,
                                e
                                e.definition = Some(name.clone());
                                end: span.end,
                                end: span.start + name.len(),
                                Face::Diag { lo, hi } => format!("{} = {}", dim(lo), dim(hi)),
                                Face::End { dim: i, end } => {
                                sort: con.sort,
                                start: sig_span.start,
                                start: span.start,
                                }
                            "its head announces {} items, and its body holds {}",
                            &cons,
                            &sorts,
                            (ty, body, scope.into_spans())
                            ),
                            ),
                            ),
                            ),
                            ),
                            ),
                            ),
                            .prepare_definition(&decl.name, &names, ty, body);
                            // the occurrence refused: a taken name's first, a repeated name's second
                            arity: con.dims.is_empty().then_some(con.fields.len()),
                            body,
                            cref: ConRef {
                            data: id,
                            decl.level_params.iter().map(String::as_str).collect();
                            decl_name: p.sig().sorts[0].name.as_str().into(),
                            declared,
                            e
                            e
                            e
                            e
                            e.definition = Some(decl.name.clone());
                            e.definition = Some(name.clone());
                            e.definition.get_or_insert_with(|| dname.clone());
                            e.definition.get_or_insert_with(|| rname.clone());
                            end: decl.span.start + decl.name.len(),
                            field_sites: Vec::new(),
                            format!(
                            format!(
                            format!(
                            format!(
                            format!(
                            format!(
                            format!(
                            format!("{eqn} ↦ {}", p.term_in(&sc, m))
                            globals: table(&self.globals),
                            id: ItemRef::Def(id),
                            it.items,
                            Item::Data(d)
                            Item::Def(d)
                            Item::Record(r)
                            kind: crate::scope::RefKind::Def,
                            let (n, twice) = match clash {
                            let at = dc
                            let body = scope.term(&decl.body).map_err(in_decl)?;
                            let e =
                            let eqn = match f {
                            let m = in_short(short, m, (at, nth));
                            let mut scope = Scope::new(src, env, decl.level_params.clone())
                            let ty = scope.term(&decl.ty).map_err(in_decl)?;
                            level_params,
                            name,
                            name: con.name.as_str().into(),
                            name: decl.name.clone(),
                            name_span: (name_span.start, name_span.end),
                            None => e.message,
                            None => table(&self.globals).terms().add(Tm::CofTop),
                            outcome.admitted.push(d);
                            outcome.datas.push(d);
                            outcome.records.push(r);
                            pspan.start,
                            pspan.start,
                            pspan.start,
                            pspan.start,
                            pspan.start,
                            read.items.len()
                            refs_end: self.refs.borrow().len(),
                            return Err(refused(e, at, &dname));
                            return Err(refused(env.duplicate(&decl.name), name_span, &decl.name));
                            Scope::new(src, env, level_params.clone()).with_refs(Some(&self.refs));
                            Scope::new(src, env, Vec::new()).with_refs(Some(&self.refs));
                            sites: vec![(decl.name.clone(), name_span)],
                            Some(_) => e.for_the_command(),
                            Some(bound) => scope.term(bound).map_err(|mut e| {
                            sort: s as u32,
                            sort: SortRef {
                            sort_name: p.sig().sorts[con.sort as usize].name.as_str().into(),
                            span.start,
                            span.start,
                            span: Span {
                            span: Span {
                            spans,
                            start: decl.span.start,
                            target: Some(name.clone()),
                            ty,
                            |n| env.taken(n),
                            |n| env.taken_for_con(n),
                            })?,
                            },
                            },
                            },
                            },
                            };
                            };
                        "({} : {}) → ",
                        "an item is reported admitted that the kernel did not install"
                        "the first rejected item is not where the kernel stopped installing"
                        (bound, scope.into_spans())
                        (ty, scope.into_spans())
                        ) {
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ));
                        ),
                        .and_then(|t| item.spans.get(&t))
                        .boundary
                        .collect();
                        .iter()
                        .map(|(&(f, m), at)| {
                        .map(|(it, at)| in_short(short, it.1, (at, nth))),
                        .map_err(|mut e| {
                        .map_or(item.name_span, |s| (s.start, s.end));
                        .term
                        .then(|| table(&self.globals).terms().add(Tm::CofType));
                        .zip(binders.len()..)
                        // (Only antt's own programs check a core text, so a refusal there may name their flag. Items in binary form are also
                        // (only the scope pass ran, which shows no term)
                        // bare name is not
                        // loaded by programs that link antt-elab, which have no such flag.)
                        // the clause head `name = …` refers to the name being defined
                        // the editor knows a constructor by its sort, `X.c`: unique where the
                        at_a_limit: false,
                        cost: TaskCost::default(),
                        declared,
                        declared,
                        declared,
                        declared,
                        declared.insert(&decl.name, DeclaredName::Def(id));
                        declared.insert(&sort.name, DeclaredName::Sort(sr));
                        declared.insert_con(&con.name, known);
                        definition: Some(item.name),
                        definition: Some(item.name),
                        error: Refusal::of_words(error),
                        false => table.prepare_sealed_definition(&name, &names, ty),
                        field_sites: dc.cons.iter().map(|(_, s, _)| *s).collect(),
                        field_sites: Vec::new(),
                        field_sites: Vec::new(),
                        field_sites: Vec::new(),
                        globals: table(&self.globals),
                        globals: table(&self.globals),
                        globals: table(&self.globals),
                        globals: table(&self.globals),
                        id: ItemRef::Data(id),
                        id: ItemRef::Def(id),
                        id: ItemRef::Def(id),
                        id: ItemRef::Record(id),
                        if env.taken(&decl.name) {
                        if let Some(clash) = antt_terms::data::DataSig::first_unavailable_of(
                        installed.is_none_or(|n| k == n),
                        installed.is_some_and(|n| k < n),
                        ItemRef::Data(d) => {
                        ItemRef::Def(d) => {
                        ItemRef::Record(r) => {
                        kernel_items.push(PreparedItem::Def(p));
                        kind: FrontErrorKind::Kernel(antt_terms::ErrorKind::DuplicateDefinition),
                        kind: FrontErrorKind::Kernel(e.kind),
                        let (ty, body, spans) = {
                        let bound = match &bound {
                        let cons: Vec<&str> = dc.cons.iter().map(|(n, _, _)| n.as_str()).collect();
                        let decl = Decl {
                        let env = NameEnv {
                        let id = p.id();
                        let in_decl = |mut e: FrontError| {
                        let known = KnownCon {
                        let levels = &decl.level_params;
                        let mut scope =
                        let mut scope =
                        let name_span = Span {
                        let names: Vec<&str> =
                        let p = table_mut(&mut self.globals)
                        let sorts: Vec<&str> = dc.names.iter().map(|(n, _)| n.as_str()).collect();
                        let sr = SortRef {
                        let ty = scope.term(&ty).map_err(|mut e| {
                        level_params,
                        level_params,
                        limit: e.limit,
                        limit: None,
                        message: "another hand took one of its names as it came in".into(),
                        message: format!(
                        message: match src {
                        micros: t.elapsed().as_micros(),
                        name,
                        name,
                        name: dname,
                        name: name.clone(),
                        name: name.clone(),
                        name: rname.clone(),
                        name_span,
                        name_span,
                        name_span: (dspan.start, dspan.end),
                        name_span: (name_span.start, name_span.end),
                        name_span: (name_span.start, name_span.end),
                        name_span: (rspan.start, rspan.end),
                        offset: 0,
                        p.term_in_at(&sc, np + k, in_short(short, a, (np + k, nth)))
                        pos: None,
                        pos: src.map(|src| line_col(src, at.0)),
                        prepared.push(Prepared {
                        refs_end: self.refs.borrow().len(),
                        refs_end: self.refs.borrow().len(),
                        refs_end: self.refs.borrow().len(),
                        refs_end: self.refs.borrow().len(),
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(parse_err(
                        return Err(refused(env.duplicate(&name), name_span, &name));
                        return Err(refused(env.duplicate(&name), name_span, &name));
                        return Err(refused(env.duplicate(&sig.name), rspan, &rname));
                        seen.push(Scoped::Data(id, sig.clone()));
                        seen.push(Scoped::Record(id, sig));
                        self.note_timing(&item.name, admitted, micros, cost);
                        self.refs.borrow_mut().push(crate::scope::Ref {
                        self.saw(id, &decl.name, levels, ty, DefBody::Checked(body));
                        self.saw(id, &name, &[], ty, DefBody::Symbol(bound));
                        self.sites.insert(n, s);
                        sites,
                        sites.push((known.qualified(), *cspan));
                        sites: vec![(name, name_span)],
                        sites: vec![(name, name_span)],
                        sites: vec![(rname, rspan)],
                        span: None,
                        span: src.map(|_| at),
                        spans,
                        spans,
                        spans: Default::default(),
                        spans: Default::default(),
                        tn(sc.name(np + k)),
                        true => table.prepare_assumed_definition(&name, &names, ty),
                        ty,
                        ty,
                        unreachable!("the arm's pattern")
                        unworded: false,
                        |mut e| {
                        }
                        }
                        }
                        }
                        }
                        })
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
                    "the type signature of `{name}` is not followed by its definition `{name} = …`"
                    "this belongs to no declaration: a declaration starts at the beginning of a line, with no space or comment before it".into(),
                    "{} was not printed: written out as a tree it has more than {most} nodes",
                    (path.boundary.iter().zip(around..))
                    );
                    );
                    );
                    )?;
                    ..e
                    .map_err(|limit| not_printed("its type", limit))?
                    .ok_or(e)
                    // (`DataSig::first_unavailable_of`; `docs/kernel/signatures.md` "Names"): sorts
                    // at the item's name.
                    // constructor type is read, so the verdict depends on no later mention and no
                    // declaration nor a definition's, sort's or record's. Decided before any
                    // know (a handle of the prepared term, not of the check's read-back), else
                    // names first, on the raw names — the kernel's rule and words
                    // nothing after this item was ever looked at: its references were not resolved
                    // offending occurrence.
                    // Point at the offending subterm when the kernel names one the item's spans
                    // refused name is ever in scope while the types are resolved; reported at the
                    // sequential load would have died of
                    // the kernel panicked on this item, and on nothing before it: the panic a
                    // unique among all names, a constructor neither another name of this
                    antt_terms::ErrorKind::UnknownDefinition,
                    assert!(
                    assert!(
                    at.start,
                    bound,
                    break;
                    break;
                    cost: TaskCost::default(),
                    crate::binary::decode(it.bytes, globals, &it.under, &self.bodyless, None);
                    declared.insert(&name, DeclaredName::Def(id));
                    declared.insert(&name, DeclaredName::Def(id));
                    declared.insert(&rname, DeclaredName::Record(id));
                    definition: None,
                    else {
                    error: e, unworded, ..
                    false => Err(crate::binary::DecodeError {
                    fates.push(Checked::Panicked(panic));
                    fates.push(Checked::Rejected {
                    for (c, (con, (_, cspan, _))) in p.sig().cons.iter().zip(&dc.cons).enumerate() {
                    for (n, s) in item.sites {
                    for (s, sort) in p.sig().sorts.iter().enumerate() {
                    format!("no definition named `{name}`"),
                    globals.abandon_prepared();
                    if env.taken(&name) {
                    if env.taken(&name) {
                    if env.taken(&sig.name) {
                    if let Some((prev, _, _, pspan)) = &pending {
                    if let Some((prev, _, _, pspan)) = &pending {
                    if let Some((prev, _, _, pspan)) = &pending {
                    if let Some((prev, _, _, pspan)) = &pending {
                    if let Some((prev, _, _, pspan)) = &pending {
                    if let Some(seen) = &mut self.scoped {
                    if let Some(seen) = &mut self.scoped {
                    if let Some(ty) = ty {
                    if src.is_some() {
                    kernel_items.push(PreparedItem::Data(p));
                    kernel_items.push(PreparedItem::Def(p));
                    kernel_items.push(PreparedItem::Def(p));
                    kernel_items.push(PreparedItem::Record(p));
                    kind: FrontErrorKind::Parse,
                    let (_, a) = ts.field(con.fields, k);
                    let (bound, spans) = {
                    let (Clause::Sealed {
                    let (dname, dspan) = dc.names[0].clone();
                    let (rname, rspan) = dc.names[0].clone();
                    let (ty, spans) = {
                    let admitted = match item.id {
                    let asked = (self.words.zip(scoped)).filter(|_| unworded);
                    let at = e
                    let axiom = matches!(clause, Clause::Axiom { .. });
                    let body = [DefBody::Sealed, DefBody::Assumed][usize::from(axiom)];
                    let dim = |k: u32| tn(sc.name(np + nf + k as usize));
                    let e = worded.map_or(e, |it| Refusal::of(it, g.showing()));
                    let env = NameEnv {
                    let env = NameEnv {
                    let env = NameEnv {
                    let env = NameEnv {
                    let faces: Vec<String> = path
                    let g = table(&self.globals);
                    let id = p.id();
                    let id = p.id();
                    let id = p.id();
                    let id = p.id();
                    let mut sites: Vec<(String, Span)> = dc.names.clone();
                    let names: Vec<&str> = level_params.iter().map(String::as_str).collect();
                    let p = match axiom {
                    let p = table_mut(&mut self.globals).prepare_data(sig.clone());
                    let p = table_mut(&mut self.globals).prepare_record(&sig);
                    let p = table_mut(&mut self.globals).prepare_symbol(&name, bound);
                    let sig = crate::data::build_record_sig(src, env, &dc, Some(&self.refs))
                    let sig = crate::data::build_sig(src, env, &dc, Some(&self.refs)).map_err(
                    let table = table_mut(&mut self.globals);
                    let ty = (self.scoped.is_some())
                    let worded = asked.and_then(|(words, all)| words(g, &all[k], e.kind));
                    level_params,
                    limit: None,
                    message: format!("the module's binary form does not read back: {e}"),
                    message: format!("{}: {}", it.called, e.message),
                    micros: t.elapsed().as_micros(),
                    name,
                    name,
                    name_span,
                    None => {
                    pending = Some((name, level_params, ty, span));
                    pos: None,
                    prepared.push(Prepared {
                    prepared.push(Prepared {
                    prepared.push(Prepared {
                    prepared.push(Prepared {
                    return Err(FrontError {
                    return Err(FrontError {
                    return None;
                    self.data_sigs.insert(id, sig);
                    self.field_sites.extend(item.field_sites);
                    self.items.push(admitted);
                    self.refs.borrow_mut().truncate(item.refs_end);
                    self.saw(id, &name, &level_params, ty, body);
                    Some((sig_name, ..)) => {
                    Some((sig_name, level_params, ty, sig_span)) if sig_name == name => {
                    span,
                    span: None,
                    stated()
                    std::mem::replace(&mut checked[p], Checked::NotChecked)
                    std::panic::resume_unwind(panic)
                    true => Ok(read),
                    ty += &format!(
                    ty += &format!(" [{}]", faces.join(" | "));
                    ty += &format!("({} : 𝕀) → ", tn(sc.name(np + nf + k)));
                    ty += no_boundary(path.sort_tm);
                    ty,
                    unreachable!("an item before the first failure was not checked")
                    use antt_terms::data::Face;
                    {
                    | Clause::Axiom {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }) = clause
                    }),
                    });
                    });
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
                "{name}{params} : {}\n{name} = {}\n",
                && let Checked::Panicked(payload) =
                && p > r
                (false, false) => format!("{name} {{{}}}", levels.join(", ")),
                (false, true) => format!("in_s ({name} {{{}}})", levels.join(", ")),
                (true, false) => name,
                (true, true) => format!("in_s {name}"),
                )
                )
                ),
                ),
                );
                ..parse_err(
                .chain(decl.cons.iter().flat_map(faces))
                .chain(decl.cons.iter().map(|c| c.ctor_ty))
                .collect()
                .collect();
                .filter(|&d| g.is_prelude(d))
                .is_some_and(|(n, after)| n.starts_with(&**after))
                .iter()
                .iter()
                .iter()
                .level_names
                .map(|l| crate::names::text_name(l))
                .position(|c| matches!(c, Checked::Panicked(_)));
                .position(|c| matches!(c, Checked::Rejected { .. }));
                .term(&[], t)
                .with_level_names(names.to_vec())
                // (the ordinary read of the same item is recorded beside it; a rank is neither)
                // (what came before it stays, and is listed)
                // by the caller's `release_prepared`
                // whatever was half-built is dead scratch; the prepared items' ids are spent
                all.data_sigs.extend(more.data_sigs);
                all.items.extend(more.items);
                all.names.extend(more.names);
                all_terms.extend(
                all_terms.extend((0..nf).map(|k| in_short(short, field(k), (np + k, nth))));
                all_terms.push(in_short(short, path.sort_tm, (np + nf, nth)));
                antt_terms::ErrorKind::ResourceLimit,
                binders.extend((0..nf).map(|k| Some(ts.field(con.fields, k).0)));
                binders.extend(path.dims.iter().map(|&i| Some(i)));
                body,
                body.forget_the_latest();
                catch_resource_limit(|| self.type_of_declared(name, stack))
                Checked::Admitted { .. } if !whole => {}
                Checked::Admitted { .. } if src.is_none() && installed == Some(k) => {
                Checked::Admitted { micros, cost } => {
                Checked::NotChecked => {
                Checked::Panicked(panic) => {
                Checked::Rejected {
                clause @ (Clause::Sealed { .. } | Clause::Axiom { .. }) => {
                Clause::Data(dc) => {
                Clause::Def { name, body, span } => match pending.take() {
                Clause::Record(dc) => {
                Clause::Sig {
                Clause::Symbol {
                crate::pool::run(pool, checking, kernel_items, schedule, stack)
                Err(panic) => {
                faces.map(|&(_, t)| t).collect::<Vec<_>>()
                field_sites: Vec::new(),
                for k in 0..nf {
                for k in 0..path.dims.len() {
                format!(
                format!(
                g.con_of_sort(s, c)?
                globals.abandon_prepared();
                id,
                id: item.item(),
                if !globals.load_in_flight() {
                if path.boundary.is_empty() {
                Item::Data(d) => ItemRef::Data(d),
                Item::Def(d) => ItemRef::Def(d),
                Item::Record(r) => ItemRef::Record(r),
                ItemRef::Data(d) => catch_resource_limit(|| data_text(g, d, &short, stack)),
                ItemRef::Def(d) => print_def_as(g, d, &short, stack),
                ItemRef::Record(r) => catch_resource_limit(|| record_text(g, r, &short, stack)),
                let (mut all, more) = (all?, more?);
                let (name, boundary) = (tn(&con.name), no_boundary(ty));
                let (nf, field) = (con.fields.len(), |k| ts.field(con.fields, k).1);
                let (sort, c) = name.rsplit_once('.')?;
                let around = np + nf + path.dims.len();
                let d = g.data(s.data)?;
                let d = g.record(r)?;
                let faces = c.path.iter().flat_map(|p| &p.boundary);
                let mut binders = param_names.clone();
                let mut ty = String::new();
                let nf = con.fields.len();
                let read =
                let read = read.and_then(|read| match read.items.len() == it.items {
                let sc = p.scope(&binders, &[], &[], &[], &all_terms);
                let Some(DataName::Sort(s)) = g.lookup_data(sort) else {
                let ty = peel(con.ctor_ty).1;
                levels: levels.into(),
                matches!(r.item(), ItemRef::Def(d) if matches!(def(d), Some(DefBody::Symbol(_))));
                name,
                name: name.into(),
                name_span: (0, 0),
                Ok(all)
                Ok(Err(error)) => {
                Ok(Ok(())) => fates.push(Checked::Admitted {
                order.push(item);
                order.push(item);
                out += &format!("  {name} : {}{boundary}\n", p.term_in(&scope, ty));
                out += &format!("  {} : {}\n", tn(&con.name), ty);
                placed.insert(item);
                r
                read.map_err(|e| crate::binary::DecodeError {
                ReadKind::Answer | ReadKind::Rank => {}
                ReadKind::Body => bodies.push(dep),
                ReadKind::Body if symbol => {}
                ReadKind::Interface => interfaces.push(dep),
                refs_end,
                Refusal::new(
                return Err(FrontError {
                return None;
                return Some(p(&d.level_names, d.formation_ty));
                return Some(p(&d.level_names, d.sorts[s.sort as usize].formation_ty));
                sites: Vec::new(),
                span.start,
                span: Some((at.start, at.end)),
                spans: Default::default(),
                std::panic::resume_unwind(panic)
                std::panic::resume_unwind(payload);
                table_mut(&mut self.globals).discard_open_terms();
                term(short(body))?
                term(ty)?,
                ty += &p.term_in_at(&sc, np + nf, in_short(short, path.sort_tm, (np + nf, nth)));
                ty,
                unreachable!("a derived type is Π over the parameters")
                work.extend(by_name_last_first(item));
                work.push((item, true));
                worker.admit_trusted(grant, item)
                }
                }
                }
                }
                }
                }
                }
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
                } else {
                })
                }),
                });
                });
                },
                };
            "data {}{levels}{header} : {} where\n",
            "data {}{levels}{header} : {}",
            "items of one session mention each other in a circle: a bug in antt, please report it"
            "Session::with_globals: the table must hold nothing but the kernel's prelude"
            "{what} is nested too deep to compute on the {} MiB of stack that antt runs with",
            "{what} is nested too deep to print on the {} MiB of stack that the printer runs with",
            (decl.sorts.iter().map(|s| s.formation_ty))
            (kernel_items.iter().collect(), self.scoped.take());
            )
            ));
            ));
            .and_then(|d| Some((d, table(&self.globals).def(d)?)))
            .collect(),
            .collect(),
            .collect();
            .collect();
            .err();
            .flat_map(|def| [Some(def.ty), def.body.held()])
            .flatten()
            .items
            .iter()
            .map(|(item, name)| Prepared {
            .map(|c| ItemRef::Data(c.data))
            .map(|item| match *item {
            .map_err(|limit| not_printed(&stated(), limit))?
            .ok_or_else(|| {
            .prepare_all(src, &mut declared, &mut kernel_items, &mut prepared)
            .unwrap_or_default();
            .zip(decoded.names)
            // a constructor with dimensions is written as read: fields, the dimensions, the
            // a point constructor's type is its field telescope into the sort instance
            // empty) — under one scope for parameters, fields and dimensions
            // named shadows the builtin too, and is not a definition to print)
            // only when NOTHING installed bears the bare name (a sort, record or constructor so
            // sort instance, then the boundary as a system over the dimensions (none if
            [c] => c,
            _ => "",
            _ => {
            Admit::Check { pool, schedule } => {
            Admit::Trust(grant) => admit_on_trust(checking, kernel_items, grant, stack),
            admitted: Vec::new(),
            all.push(item);
            binders.push((x, a));
            bodies,
            bodyless: Default::default(),
            bodyless: Default::default(),
            continue;
            continue;
            data_sigs: Default::default(),
            data_sigs: Default::default(),
            DataName::Record(r) => ItemRef::Record(r),
            DataName::Sort(sort) => ItemRef::Data(sort.data),
            datas: Vec::new(),
            declared[0]
            declared[0]
            definition: None,
            definition: Some(definition.to_owned()),
            Err(e) => {
            Err(e) if e.kind == antt_terms::ErrorKind::UnknownDefinition => {
            Err(panic) => {
            field_sites: Vec::new(),
            field_sites: Vec::new(),
            format!(
            format!("`{}`", name.unwrap_or_default())
            format!("{what} could not be computed: {why}")
            format!("{what} was not printed: written out as a tree it has more than {most} nodes");
            g.lookup(&format!("Prim.{name}"))
            globals,
            globals,
            globals.holds_only_prelude(),
            if !placed.contains(&item) && g.mentions_of(item).iter().all(ready) {
            if after_its_mentions {
            if g.name_taken(name) {
            if let (Some(r), Some(p)) = (rejected, panicked)
            if outcome.is_err() {
            interfaces,
            item,
            Item::Data(d) => table(&self.globals).data(d).map(|x| &x.trace),
            Item::Def(d) => table(&self.globals).def(d).map(|x| &x.trace),
            Item::Record(r) => table(&self.globals).record(r).map(|x| &x.trace),
            items: Vec::new(),
            items: Vec::new(),
            kind: FrontErrorKind::Kernel(e.kind),
            kind: FrontErrorKind::Parse,
            known => known,
            known.insert(t, nodes);
            let (mut declared, mut items, mut prepared) = (Declared::default(), vec![], vec![]);
            let all = each.fold(first, |all, more| {
            let bodyless = self.bodyless.clone();
            let decoded = body.decode(globals, which, after, under, &bodyless);
            let def = |d| table(&self.globals).def(d).map(|it| it.body);
            let dep = dep.expect("what was read is held").to_string();
            let dep = table(&self.globals).items().name_of(r.item());
            let faces = |c: &antt_terms::data::ConDecl| {
            let fields = (0..decl.fields.len()).map(|k| ts.field(decl.fields, k).1);
            let first = each.next().expect("one body");
            let globals = table_mut(&mut self.globals);
            let globals = table_mut(&mut self.globals);
            let halted = (self.prepare_all(src, &mut declared, &mut items, &mut prepared)).err();
            let levels: Vec<_> = def
            let mut each = bodies.iter().map(|it| {
            let name = crate::names::text_name(&def.name).into_owned();
            let name = item_name(g, item).map(|n| crate::names::stated(n).into_owned());
            let nodes = (children.iter()).fold(1u64, |n, (c, _)| n.saturating_add(of(c)));
            let of = |c: &TmId| known.get(c).copied().unwrap_or(u64::MAX);
            let outcome = self.admit_decoded(decoded, Admit::Trust(grant));
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let panicked = checked
            let printed = match item {
            let ready = |m: &ItemRef| *m == item || !listed.contains(m) || placed.contains(m);
            let rejected = checked
            let schedule = Schedule::Fifo;
            let sealed = def.body == antt_terms::globals::DefBody::Sealed;
            let seen = self.scoped.take().unwrap_or_default();
            let symbol =
            let t = std::time::Instant::now();
            let Tm::Pi(x, a, b) = ts.get(ty) else {
            let why = e.message.replace("checking this", "computing it");
            limit.limit >> 20
            limit: e.limit,
            limit: None,
            look(table(&self.globals), &seen, halted)
            match fate {
            match outcome {
            match Parser::clause(src, &lines, start, start + text.len(), stack)? {
            match r.kind {
            message,
            message: Refusal::of_words(e).message,
            micros,
            name: name.to_string(),
            None => all_terms.push(peel(con.ctor_ty).1),
            None => Ok(outcome),
            None => {
            None => {}
            numbering: None,
            numbering: None,
            Ok(d) => d,
            Ok(r) => {
            order.len() > before,
            outcome
            peak_store_bytes: cost.peak_store_bytes,
            pos: Some(line_col(src, at.start)),
            pos: Some(line_col(src, off)),
            quoting(Printer::of(g, stack))
            records: Vec::new(),
            refs: Default::default(),
            refs: Default::default(),
            return Err(FrontError {
            return Err(no);
            return Err(parse_err(
            return Err(Refusal::new(
            return Ok(match (levels.is_empty(), sealed) {
            s += &format!(" | {} : {t}", tn(&sort.name));
            scoped: None,
            scoped: None,
            seen.push(Scoped::Def {
            self.admit_decoded(all, Admit::Check { pool, schedule })
            self.load_items_inner(bytes, under, admit)
            sites: Default::default(),
            sites: Default::default(),
            Some(DataName::Record(r)) => {
            Some(DataName::Sort(s)) => {
            Some(e) => Err(e),
            Some(path) => {
            Some(path) => {
            sort_names.join(" | "),
            span: Some((at.start, at.end)),
            span: Some((off, off + 1)),
            src.is_some() || (checked.iter()).all(|c| matches!(c, Checked::Admitted { .. }));
            stack.bytes() >> 20
            stats: LoadStats::default(),
            stats: LoadStats::default(),
            std::iter::once(decl.formation_ty).chain(fields).collect()
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.load_inner(src, admit)));
            steps: cost.steps,
            store_census: cost.store_census,
            text += &(printed.map_err(|limit| not_printed(&stated(), limit))?).unwrap_or_default();
            text.push('\n');
            timings: Vec::new(),
            timings: Vec::new(),
            Tm::App(_, last) if matches!(ts.get(last), Tm::Sys(_)) => " []",
            tn(&decl.sorts[0].name),
            ty = b;
            ty = rest;
            unreachable!("formation type is Π over the parameters")
            words: None,
            words: None,
            work.extend(children.iter().map(|&(c, _)| (c, false)));
            work.extend(g.mentions_of(item).iter().copied().filter(kept));
            work.push((t, true));
            {
            || (item_name(g, item).zip(after.as_ref()))
            || matches!(item, ItemRef::Def(d) if symbol(d))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if met.insert(item) {
            })
            })
            })
            }));
            });
            });
            });
            });
            });
            };
            };
            };
        #[cfg(test)]
        && let (Some(at), Some(def)) = (out_of_turn(d), g.def(d))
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
        &self.field_sites
        &self.items
        &self.stats
        &self.timings
        (binders, ty)
        (f, in_short(short, a, (decl.nparams() + k, 0)))
        (self.lookup_def(name))
        (self.print(d, def.ty, stack)).map_err(|limit| not_printed("its type", limit))
        (self.print(d, nf, stack)).map_err(|limit| not_printed("its normal form", limit))
        )
        ),
        ),
        );
        );
        );
        ..crate::pool::Stats::default()
        .def(d)
        .map(|def| def.level_names.to_vec())
        .unwrap_or_default();
        // (a constructor's type holds its fields' types and its target)
        // (a definition with no body is its own normal form, at its own levels. A sealed constant is
        // (a load that is dropped installs nothing; the caller's `release_prepared` spends its ids)
        // (but for one corner: a panic with a helper thread still holding the load; see
        // (guarded as `load_guarded` is)
        // (no bound: an item read from a text is no larger as a tree than that text)
        // (printing recurses as deep as the normal form. The task above opened with the session's
        // ---- Phase A: parse, scope, prepare — the whole file, nothing checked ----
        // ---- the outcome: the sequential one — items count up to the first not admitted ----
        // `in_s` of the reference to it, which has the base type: docs/kernel/sealed.md)
        // `release_prepared`)
        // a release build reports the file's real first error as the sequential checker would.
        // and passing over it would leave text that reads as checked and is not.
        // Before the first declaration stand comments and blank lines. A token there is on an
        // block before the caller's finish_checking
        // budget, which the store checks is this thread's: `StackBudget::check_thread`)
        // first, so that a text with a forbidden character anywhere in it admits nothing
        // however loading ends — including a panic out of the kernel, re-raised here — no
        // in debug builds, so that the tests and the oracle see what a parallel run found, while
        // indented line, or behind a comment that opens its line: it belongs to no declaration,
        // prepared-but-unsubmitted item may leave the kernel's id counters ahead of its tables
        // sequential one — but a kernel PANIC among them is a kernel bug all the same: surfaced
        // the kernel's duplicate-name verdict, given here — before anything is submitted — in
        // the kernel's words and at the place its own rejection would have been reported
        // the parser's descent is probed against the budget of the thread this session runs on
        // the worker's arena is a scratch over the session's shared arena, dropped with this
        // this thread checks items too: under the stack budget the session was opened with
        // were ready before it failed). Their verdicts do not count — the load's outcome is the
        // With helpers, items past the file's first rejection may have been checked too (they
        _ => format!("{what} was not printed: {}", crate::words::in_words(&limit)),
        admit: Admit<'_>,
        admit: Admit<'_>,
        admit: Admit<'_>,
        admit: Admit<'_>,
        after: u128,
        all.into_iter().map(|it| (it, false))
        all.retain(|it| !matches!(*it, ItemRef::Def(d) if g.is_prelude(d)));
        all.sort_by(|a, b| item_name(g, *b).cmp(&item_name(g, *a)));
        antt_terms::store::Resource::Stack => format!(
        assert!(
        assert!(
        available: 1,
        body: &mut crate::binary::Opened,
        body: DefBody,
        bytes: &[u8],
        bytes: &[u8],
        bytes: &[u8],
        bytes: &[u8],
        check_characters(src)?;
        children.clear();
        d: DataId,
        d: DefId,
        declared: &mut Declared,
        decoded: Result<crate::binary::Decoded, crate::binary::DecodeError>,
        DefBody::Assumed => format!("axiom {name}{params} : {}\n", term(ty)?),
        DefBody::Checked(body) => {
        DefBody::Sealed => format!("sealed {name}{params} : {}\n", term(ty)?),
        DefBody::Symbol(bound) => format!("symbol {name} ≤ {}\n", term(bound)?),
        DefBody::Withheld => unreachable!("{:?}: it unwinds", def.body.term()),
        false => {
        fates.extend(items.map(|_| Checked::NotChecked));
        for &item in &all {
        for (k, (item, fate)) in prepared.into_iter().zip(checked).enumerate() {
        for (sort, t) in decl.sorts.iter().zip(&declared).skip(1) {
        for (start, text) in blocks {
        for _ in 0..np {
        for item in items.by_ref() {
        for r in trace.into_iter().flat_map(|t| &t.reads) {
        format!(
        format!(" {{{}}}", level_names(&decl.level_names))
        format!(" {{{}}}", level_names(&def.level_names))
        g.lookup(name).or_else(|| {
        grant: TrustedAdmission,
        grant: TrustedAdmission,
        grant: TrustedAdmission,
        header += &format!(" ({} : {})", tn(scope.name(k)), p.term_in_at(&scope, k, a));
        id: DefId,
        if cfg!(debug_assertions) {
        if children_are_known {
        if def.body.term().is_none() {
        if known.contains_key(&t) {
        if let Some((_, at)) = lex(src, 0, first)?.first() {
        if let Some((name, _, _, span)) = pending {
        if let Some((short, _)) = short.flatten().filter(pays) {
        if let Some(no) = too_long_as_a_tree(table(&self.globals).terms(), def.ty, "its type") {
        if let Some(seen) = &mut self.scoped {
        if listed.insert(item) {
        if long {
        in_short(short, t, (0, 0))
        item == root
        ItemRef::Data(x) => g.data(x).map(|x| &x.block),
        ItemRef::Data(x) => g.data(x).map(|x| &x.sorts[0].name),
        ItemRef::Data(x) => g.data(x).map_or_else(Vec::new, |decl| {
        ItemRef::Data(x) => print_data(g, x, stack),
        ItemRef::Def(d) => (g.def(d).into_iter())
        ItemRef::Def(d) => g.def(d).map(|x| &x.block),
        ItemRef::Def(d) => g.def(d).map(|x| &x.name),
        ItemRef::Def(d) => print_def(g, d, stack),
        ItemRef::Record(r) => g.record(r).map(|x| &x.block),
        ItemRef::Record(r) => g.record(r).map(|x| &x.name),
        ItemRef::Record(r) => g.record(r).map_or_else(Vec::new, |decl| {
        ItemRef::Record(r) => print_record(g, r, stack),
        kept.push(x.clone());
        kept.push_new(ts.name_str(f));
        kernel_items: &mut Vec<PreparedItem>,
        kernel_items: Vec<PreparedItem>,
        let (bodyless, numbering) = (self.bodyless.clone(), self.numbering);
        let (checking, mut checked, stats) = match admit {
        let (d, def) = self.def_named(name)?;
        let (d, def) = self.def_named(name)?;
        let (f, a) = ts.field(decl.fields, k);
        let (mut interfaces, mut bodies) = (Vec::new(), Vec::new());
        let (mut ty, mut binders) = (in_short(short, ty, (0, 0)), Vec::with_capacity(np));
        let (refs, scoped): (Vec<&PreparedItem>, _) =
        let a = p.term_under(&mut names, floor, a);
        let before = order.len();
        let blocks = blocks(src);
        let c = match g.cons_named(name)[..] {
        let checking = table_mut(&mut self.globals).begin_checking(&refs);
        let con = &d.cons[c.con as usize];
        let d = g.data(c.data)?;
        let decoded = crate::binary::decode(bytes, globals, under, &bodyless, numbering);
        let decoded = match decoded {
        let first = blocks.first().map_or(src.len(), |b| b.0);
        let g = table(&self.globals);
        let g = table(&self.globals);
        let globals = table_mut(&mut self.globals);
        let globals = table_mut(&mut self.globals);
        let halted: Option<FrontError> = self
        let installed = whole.then(|| table_mut(&mut self.globals).finish_checking(checking));
        let items: Vec<ItemRef> = (self.items.iter())
        let lines = LineMap::new(src);
        let long = nodes > most;
        let mut all = g.mentions_of(item).to_vec();
        let mut declared = Declared::default();
        let mut items = items.into_iter();
        let mut kernel_items: Vec<PreparedItem> = Vec::new();
        let mut outcome = Outcome {
        let mut pending: Option<(String, Vec<String>, crate::ast::Raw, Span)> = None;
        let mut prepared: Vec<Prepared> = Vec::new();
        let mut s = format!(
        let mut work: Vec<_> = by_name_last_first(item).collect();
        let mut worker = checking.worker(stack);
        let name = ts.name_str(f);
        let nf = by(table(&self.globals), d)?;
        let nodes = nodes_as_a_tree(g.terms(), &printed_terms(g, item));
        let outcome = self.admit_prepared(None, decoded.items, prepared, admit)?;
        let outcome = self.admit_prepared(Some(src), kernel_items, prepared, admit)?;
        let p = |names: &[std::sync::Arc<str>], t| {
        let parse_err = |off: usize, message: String| FrontError {
        let pays = |it: &(_, u64)| it.1 <= most && (long || it.1 <= nodes / 8);
        let prepared: Vec<Prepared> = decoded
        let refs_end = self.refs.borrow().len();
        let refused = |e: antt_terms::Error, at: Span, definition: &str| FrontError {
        let result =
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let said =
        let short = (lets.filter(|_| nodes > LONG)).map(|shortened| shortened(g, item, stack));
        let sort_names: Vec<String> = decl.sorts.iter().map(|s| tn(&s.name)).collect();
        let stack = table(&self.globals).limits().stack;
        let stack = table(&self.globals).limits().stack;
        let stack = table(&self.globals).limits().stack;
        let stated = || {
        let symbol = |d| matches!(g.def(d), Some(def) if matches!(def.body, antt_terms::globals::DefBody::Symbol(_)));
        let t_prepare = std::time::Instant::now();
        let t_prepare = std::time::Instant::now();
        let Tm::Pi(x, a, b) = ts.get(universe) else {
        let trace = match item {
        let ty = con.path.as_ref().map_or(con.ctor_ty, |pc| pc.fn_ty);
        let whole =
        let x = kept.fresh(ts.name_str(x));
        levels: Vec<String>,
        look: impl FnOnce(&Globals, &[Scoped], Option<FrontError>) -> R,
        match &con.path {
        match &con.path {
        match g.lookup_data(name) {
        match halted {
        match result {
        match self.type_of(name, stack) {
        match ts.get(ty) {
        MEANWHILE.take().into_iter().for_each(|it| it());
        n.saturating_add(known.get(t).copied().unwrap_or(u64::MAX))
        name: String,
        names.push(n.clone());
        names.push(x);
        names.push_label(name);
        None => (g.cons_named(name).iter())
        Ok(())
        Ok(outcome)
        Ok(outcome)
        out += &format!("  {} : {}\n", tn(&name), p.term_under(&mut names, floor, a));
        out += &format!(" ({} : {a})", tn(&x));
        out += &format!(" {{{}}}", level_names(&decl.level_names));
        p.collect_fixed_names(t, &mut names);
        params.push((x, a));
        pool: &Pool,
        pool: &Pool,
        prepared: &mut Vec<Prepared>,
        prepared: Vec<Prepared>,
        print_data(table(&self.globals), d, stack)
        print_def_term(table(&self.globals), d, t, stack)
        print_items_of_at_most(table(&self.globals), &items, stack, u64::MAX)
        print_record(table(&self.globals), r, stack)
        r: RecordId,
        Refusal::new(antt_terms::ErrorKind::ResourceLimit, said)
        return (at, at, def.unfold_rank);
        return Ok(None);
        roots.iter().copied().filter(|root| keep(*root)).collect(),
        s + " where\n"
        schedule: Schedule,
        schedule: Schedule,
        self
        self
        self
        self.admit_decoded(decoded, admit)
        self.admitted.is_empty() && self.datas.is_empty() && self.records.is_empty()
        self.bodyless = bodyless;
        self.data_sigs.extend(decoded.data_sigs);
        self.data_sigs.get(&x)
        self.globals
        self.load_guarded(src, Admit::Check { pool, schedule })
        self.load_guarded(src, Admit::Trust(grant))
        self.load_items_guarded(bytes, under, Admit::Check { pool, schedule })
        self.load_items_guarded(bytes, under, Admit::Trust(grant))
        self.load_on(src, &Pool::new(0), Schedule::Fifo)
        self.numbering = Some(numbering);
        self.refs.borrow().clone()
        self.release_prepared(result)
        self.release_prepared(result)
        self.release_prepared(result)
        self.release_prepared(result)
        self.release_prepared(result)
        self.scoped = None;
        self.scoped = self.words.map(|_| Vec::new());
        self.scoped = Some(Vec::new());
        self.sites.get(name).copied()
        self.stats.checking = stats;
        self.stats.preparing = t_prepare.elapsed();
        self.stats.preparing = t_prepare.elapsed();
        self.timings.push(Timing {
        self.words = Some(words);
        Session {
        Session {
        Session::with_globals(Globals::on(stack))
        Some(item) => vec![item],
        Some(match g.lookup_data(name)? {
        Some(p(&d.level_names, ty))
        src: &str,
        src: &str,
        src: &str,
        src: &str,
        src: Option<&str>,
        stack: StackBudget,
        stack: StackBudget,
        stack: StackBudget,
        String::new()
        String::new()
        t: TmId,
        table(&self.globals)
        text += &(print_item(g, item, stack))
        text.push('\n');
        threads: 1,
        true => format!(
        ts.push_children_under(t, 0, &mut children);
        ty: TmId,
        under: &str,
        under: &str,
        under: &str,
        under: &str,
        under: &str,
        universe = b;
        use antt_terms::globals::DataName;
        use antt_terms::trace::ReadKind;
        Vec::new(),
        which: &[(usize, u128, crate::binary::Part)],
        while let Some((item, after_its_mentions)) = work.pop() {
        while let Tm::Pi(_, _, rest) = ts.get(ty) {
        work.retain(|it| !is_own.contains(&it.0));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }));
        }));
        }));
        }));
        }),
        }),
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
    #[must_use]
    #[must_use]
    #[must_use]
    (checking, fates, stats)
    (most, lets): (u64, Option<Shortens>),
    (nodes_as_a_tree(ts, &[t]) > most).then(|| {
    (roots.iter()).fold(0u64, |n, t| {
    ) -> R {
    ) -> Result<(), FrontError> {
    ) -> Result<Option<String>, ResourceLimitExceeded> {
    ) -> Result<Option<String>, ResourceLimitExceeded> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<Outcome, FrontError> {
    ) -> Result<String, ResourceLimitExceeded> {
    );
    // (a system at the end of a constructor's type is read as its boundary, so behind an index that is one the empty boundary is written)
    // (If the blocks' order is an order of installation, one pass places everything. An item mentions only what was installed before it, so
    // (What a nearer name of its spelling then hides, a global above all, the printer of terms marks.)
    // A field is written, and meant by the later fields, under the name it has.
    // every pass places something.)
    // every term the declaration prints, so that one scope's names avoid all their fixed names
    // every term to be printed.
    // peel the parameters off a Π-type, collecting their binders and domains
    // The names that cannot be renamed come first, as in `Printer::scope`: the level parameters', and those of
    // the per-sort form `data A (ps) : T₁ | B : T₂`
    // the shared form `data A | B (ps) : T` when every sort is declared at the same type, else
    // they cannot be renamed. (The kernel refuses a field of a parameter's own name.)
    // Where a parameter gets another name, that keeps off the fields' names too: a projection names them, so
    ///
    ///
    ///
    ///
    /// # Panics
    /// ([`print_def_term`]). `Err` with `UnknownDefinition` if there is no such definition, with
    /// ([`Session::load_items`]), whose errors name the item only and no flag, and of which
    /// (`antt_terms::trust`; `grant` is the user's grant of it): Phase A as always — the whole
    /// [`Session::load_items_trusted`] of some items of a body and not all (`crate::binary::Opened::decode`, which says what `which` and
    /// [`Session::load_items_trusted`], which is what antt-elab's artifact loader uses for a file
    /// [`Session::load_items`] of one body or more, none of which names an item of another, so that the pool checks them side by side: all go in, or none.
    /// [`Session::load_items`] with every item ADMITTED ON TRUST instead of checked, as
    /// [`Session::load_items`]); `None` for an id this session did not prepare.
    /// [`Session::load_trusted`] is to [`Session::load`]: for antt-elab's artifact loader and its
    /// [`Session::load`] with every prepared item ADMITTED ON TRUST instead of checked
    /// [`Session::load`] with the checking phase run on `pool`'s threads as well as this one,
    /// [`Session::numbering`]
    /// [`Session::type_of_name`] for a sort, a record or a constructor. Too deep a type unwinds.
    /// [`Session::type_of_name`], so that what is printed reads back. `Err` with
    /// [`Session::type_of`], an ambiguous name being unknown.
    /// [`Session::wording`]
    /// `after` are): as whole as there.
    /// `docs/kernel/universe.md`) comes with the kernel's table, so those names resolve in every
    /// `Err` with `ResourceLimit` names the first item that nests deeper than `stack` can follow.
    /// `ResourceLimit` if the type nests deeper than `stack` can follow.
    /// `under`: what every item's name must begin with (`crate::binary::decode`; `""` for any name).
    /// `UnknownDefinition` if there is no such definition, with `ResourceLimit` if normalizing it
    /// A data declaration printed back in the text format (parameters, sort universe,
    /// A definition by the name given to `antt nf` or `antt type`: the file's own or an earlier load's,
    /// A definition's declared type, printed. `stack` is the calling thread's budget
    /// A fresh session over a kernel table the caller configured — [`Globals::with_limits`]
    /// A fresh session. The kernel's built-in prelude (`Fiber`, `IsContr`, `Equiv` —
    /// A record declaration printed back in the text format, each field under the name it has (a
    /// A session over a table that ALREADY holds items (the kernel's prelude and whatever an
    /// admission, admit each in file order unchecked — then install them in file order and
    /// admitted. The outcome, the error, the refs and the resulting table are the same for every
    /// and `antt print` of a core file use). `stack` is the calling thread's budget ([`print_def_term`]).
    /// and installed as [`Session::load_on`] checks and installs a text's items.
    /// and its row in the timings.
    /// arena, data declarations derived by the kernel), then checked on `pool` under `schedule`
    /// artifact's body holds) instead of from text: every item decoded and prepared in file
    /// at the first item that cannot be prepared (a parse or scope error, a duplicate name),
    /// before its first declaration, is refused before any of that. Otherwise the outcome, the
    /// build the sequential outcome. `src` is the text the items were read from, for the
    /// by its sort, `X.c`, the one spelling that is unique (`docs/kernel/signatures.md`, "Names").
    /// cannot be prepared — whose error is returned (the items before it stay prepared). A
    /// check cost in a unit that does not move with the machine, the load or the schedule.
    /// checking stops at the first item the kernel rejects, and the earlier of the two in the file
    /// constructor bears it, or by its sort, `X.c`) — printed. `stack` and `Err`: as for
    /// constructor's fields and dimensions — and the terms under them are named by ONE settled
    /// constructors with their full field telescopes). Binders — parameters, a path
    /// Data declarations admitted, in order.
    /// declare against that table (`Globals::lookup`), so a module's core text can name the
    /// deep, say). Runs the evaluator to the end: call on the kernel stack.
    /// Definitions admitted, in order.
    /// definitions that it prepares get. Unless this is called they get the number that the kernel's table was last given.
    /// derived — without anything being checked; then the prepared items are checked and
    /// each item admitted on trust, unchecked (`antt_terms::trust`)
    /// each item checked by the kernel, on `pool` under `schedule`
    /// each item installed in file order with no CHECK task — its names still required to be
    /// Each of the store's tables at that peak, in declaration order (`Tables::census`): where
    /// each top-level name (definition, sort, constructor, record, field) is declared.
    /// elaborator or earlier loads admitted): a text loaded into it resolves the names it does not
    /// else — the outermost scope — the kernel's built-in `Prim.name` (`Fiber`, `IsContr`, `Equiv`),
    /// error, the refs and sites collected and what ends up admitted are exactly what admitting
    /// Every identifier occurrence resolved so far (`crate::scope::Ref`), in source order of
    /// Everything admitted so far, in file order.
    /// Everything admitted so far, in order (definitions and data declarations interleaved).
    /// field of its spelling carries a mark, `c@1`.
    /// file and no file may redefine them; they are not among the session's [`Session::items`].
    /// For a test: what happens between a load's admission and its installing.
    /// for another memory budget or stack budget. Unless a kernel is behind the table ([`Globals::before`]), it refuses every item.
    /// for declarations, whose errors point at the name).
    /// For the editor (`crate::ide`): every identifier occurrence the scopes resolved, and where
    /// forbidden character anywhere in `src`, or a token before its first declaration, is an error
    /// formation type, a constructor's function type (the constructor by its bare name if one
    /// free, the kernel's scope pass run over its terms (in a task whose cost is not reported),
    /// have been resolved.
    /// How many resolved references had been collected once this item was prepared: if the
    /// How the last load went, in time.
    /// If the table holds anything but the kernel's prelude.
    /// is a `Parse` error naming the byte; an item the kernel rejects is its error, with no
    /// is the error — an item the kernel rejects precedes any item that could not be prepared,
    /// It has no kernel, so it refuses every item: `antt_elab::session::kernel::core_session` makes a session that checks.
    /// item by item would give: preparing stops
    /// items are installed, those before it stay, and [`Session::items`] lists them. One that does not wholly decode
    /// items of the modules before it. What [`Session::with_globals`] is for a fresh table.
    /// its block, its kernel id fixed, a data declaration's sorts, constructors and eliminators
    /// its outcome, a caught panic re-raised. The kernel refuses the release while a load is
    /// Its tasks run under the kernel's default limits and probe `stack`, the budget of the thread
    /// its type signature, its `data`/`record` header, or its constructor line — a constructor
    /// keeps only what it derives from it; the binary form of a module, `crate::binary`, carries
    /// kernel rejects it, later items' references are dropped — item by item, they would never
    /// Load a module's items from their BINARY form (`crate::binary` — what a checked-module
    /// name that needs them stands in quotes, here as in [`Session::print`] and
    /// not attempted (the ids stay taken; the caller should drop the session).
    /// Nothing at all was admitted.
    /// nothing else.
    /// nothing is installed unless every item was admitted, and then all up to a name that another hand has taken.
    /// nothing typed. The outcome and the resulting table are those [`Session::load`] gives for a text
    /// of the cache; this one is exercised by the crate's tests of the
    /// order (names interned, references resolved in this session's tables, terms rebuilt in the
    /// outgrows the task's memory, the thread's stack or the step limit (a numeral read back a million levels
    /// Parse `src` and admit its definitions in order. On error nothing later is attempted; what
    /// Per-item admission cost of what was read from a text, in admission order (`antt check --timings`; bench/ notes).
    /// Per-item admission cost of what was read from a text, in file order.
    /// Phase A of [`Session::load`]: prepare every item of `src` in file order into `prepared`,
    /// Phase B of a load: check every prepared item (pool.rs) — or, under a grant of trusted
    /// pool and schedule. The pool may be shared with other sessions; their loads take turns.
    /// position (there is no text). No refs, sites or timings' positions are recorded.
    /// position of a kernel error; `None` for items that came from a module's binary form
    /// Print a closed term of definition `d` (so that its level parameters print by name) in the
    /// printer scope per telescope, so a parameter the printer must rename (one spelled like a
    /// projection writes it, so it cannot be renamed). A global that a later field's type means past a
    /// published in file order. A text with a forbidden character anywhere in it, or with a token
    /// Reads a text and resolves its names, admits nothing, and shows `look` the items up to the first that could not be read, with that error.
    /// Record declarations admitted, in order.
    /// record installer (`Elaborating::install`), which take so what the cache holds, and
    /// recurses deeper is rejected with `ResourceLimit`, not a stack overflow. Panics if the arena cannot be reserved; to
    /// registering its names in `declared`, until the end of the file or the first item that
    /// report that instead, call `Globals::try_with_limits`, then [`Session::with_globals`].
    /// resolution — including those of a declaration that was then rejected.
    /// scoped against the names declared before it, and PREPARED — its terms built and frozen into
    /// since only items before that one are submitted.
    /// sort it writes, say) is renamed where it is bound as well as where it is used.
    /// Source span of every term of a definition, for kernel errors that name a subterm (empty
    /// still being checked. After a panic that can be so, because a helper thread may still hold
    /// text format: [`print_def_term`].
    /// text parsed, scoped and prepared, so a text that does not read back admits nothing — then
    /// that it is made and used on (`antt_terms::with_large_stack` hands it over): an item that
    /// The body goes in
    /// the check's memory went.
    /// The declared type of any top-level name — a definition's signature, a sort's or record's
    /// The definition that [`Session::lookup_def`] finds under `name`, or `UnknownDefinition`.
    /// The end of a guarded load: release whatever it prepared and did not submit, then hand on
    /// The item's name (a data declaration's first sort): the `definition` of an error in it
    /// the load. The panic being re-raised is then what the caller must see, so the release is
    /// The most row bytes the check's value store held (`Stats::peak_bytes`).
    /// The numbers of the last load's checking phase (`antt check --timings`).
    /// The rest of a binary load: what was decoded and prepared is admitted, or the refusal is worded.
    /// The signature data declaration `x` of this session was prepared from (by a text load or
    /// The signature each data declaration of this session was prepared from, by id (the kernel
    /// the signature itself) — declarations later rejected included, which nobody asks about.
    /// The steps the check's task took (`antt_terms::store::Limits::max_steps`): what the
    /// The table (or the `&mut` to it) back, with everything this session admitted in it.
    /// The top-level names the item declares and where, recorded once it is admitted.
    /// The whole session printed back as a file in the text format (what the round-trip test
    /// The β-normal form of a definition's body, everything unfolded, printed in the text format: a
    /// This session with `words` for the refusals of a text's items. What it finds is told in place of the kind alone.
    /// This session with each of its binary loads ([`Session::load_items`], [`Session::load_items_trusted`]) told which numbers the
    /// This session with its binary loads ([`Session::load_items`], [`Session::load_items_trusted`])
    /// told what to do with a definition that has no body: refused unless this says otherwise.
    /// trusted door.
    /// Two phases (`docs/parallelism.md`, stage two): first every item of the file is parsed,
    /// under `schedule` (`pool.rs`): items starting as soon as everything they mention is
    /// unlike a text, whose items before an error are admitted), but for one case: if another hand takes a name while the
    /// was admitted before the error stays admitted.
    /// What [`Session::scoped`] collects.
    /// Where a kernel error that names no subterm points: the item's name in the source.
    /// Where record fields are declared (by position only: field names are per record).
    /// Where the top-level name `name` is declared in the loaded text: its name at the head of
    /// Whether [`Session::load_items`] takes a definition with no body ([`Session::taking_bodyless`]).
    /// which `Prim.Fiber` also names directly. (Also the Kan rules' four, which no text can mean.)
    /// WHOLE OR NOT AT ALL (there is no prefix of a record or of a module's file worth keeping —
    /// whose every item the kernel admits; the timings record no steps. The text-format twin of
    /// with nothing prepared.
    all.sort_by_key(|&item| (block_of(g, item, out_of_turn), item));
    all_terms.extend(&declared_tys);
    block.map_or((u32::MAX, u32::MAX, 0), |b| (b.start, b.end, 0))
    bodyless: crate::binary::Bodyless,
    catch_resource_limit(|| data_text(g, d, &Shortened::default(), stack))
    catch_resource_limit(|| p.term(&[], t))
    catch_resource_limit(|| record_text(g, r, &Shortened::default(), stack))
    Check { pool: &'p Pool, schedule: Schedule },
    checking: Checking,
    d: DataId,
    d: DefId,
    d: DefId,
    d: DefId,
    Data(DataId),
    Data(DataId, antt_terms::data::DataSig),
    data_sigs: crate::hashed::Map<DataId, antt_terms::data::DataSig>,
    Def {
    Def(DefId),
    e
    e.message = match e.message.starts_with("deep recursion") {
    field_sites: Vec<Span>,
    field_sites: Vec<Span>,
    fn admit_decoded(
    fn admit_prepared(
    fn def_named(&self, name: &str) -> Result<(DefId, &antt_terms::globals::Def), Refusal> {
    fn load_guarded(&mut self, src: &str, admit: Admit<'_>) -> Result<Outcome, FrontError> {
    fn load_inner(&mut self, src: &str, admit: Admit<'_>) -> Result<Outcome, FrontError> {
    fn load_items_guarded(
    fn load_items_inner(
    fn lookup_def(&self, name: &str) -> Option<DefId> {
    fn note_timing(&mut self, name: &str, item: Item, micros: u128, cost: TaskCost) {
    fn prepare_all(
    fn release_prepared<R>(&mut self, result: std::thread::Result<R>) -> R {
    fn saw(&mut self, id: DefId, name: &str, levels: &[String], ty: TmId, body: DefBody) {
    fn type_of_declared(&self, name: &str, stack: StackBudget) -> Option<String> {
    for &item in items {
    for &item in own {
    for (f, _) in fields() {
    for (f, a) in fields() {
    for (k, &(_, a)) in params.iter().enumerate() {
    for (nth, con) in (1..).zip(&decl.cons) {
    for (nth, con) in (1..).zip(&decl.cons) {
    for (x, a) in params {
    for _ in 0..decl.nparams() {
    for n in decl.level_names.iter() {
    for t in types.chain([universe]) {
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    g: &Globals,
    globals: G,
    grant: TrustedAdmission,
    held.borrow()
    held.borrow_mut()
    id: ItemRef,
    if !decl.level_names.is_empty() {
    if let ItemRef::Def(d) = item
    item: ItemRef,
    items
    items.dedup();
    items: &[ItemRef],
    items: &[ItemRef],
    items: &[ItemRef],
    items: Vec<Item>,
    items: Vec<PreparedItem>,
    keep: &dyn Fn(ItemRef) -> bool,
    let (mut all, mut work): (Vec<ItemRef>, Vec<ItemRef>) = (
    let (mut met, mut order) = (crate::hashed::Set::new(), Vec::new());
    let (params, _) = peel(decl.sorts[0].formation_ty);
    let (ty, short) = (in_short(short, def.ty, (0, 0)), |t| {
    let after = item_name(g, root).map(|name| format!("{name}."));
    let block = match item {
    let by_name_last_first = |item: ItemRef| {
    let decl = (*g).data(d)?;
    let decl = (*g).record(r)?;
    let declared = (g.lookup(name).map(ItemRef::Def)).or_else(|| {
    let declared: Vec<String> = declared_tys.iter().map(|&t| p.term_in(&scope, t)).collect();
    let declared_tys: Vec<TmId> = decl.sorts.iter().map(|s| peel(s.formation_ty).1).collect();
    let field = |k| {
    let fields = || (0..decl.fields.len()).map(field);
    let floor = names.len();
    let is_own: crate::hashed::Set<ItemRef> = own.iter().copied().collect();
    let keep = |item: ItemRef| {
    let kept = |item: &ItemRef| keep(*item) && !matches!(*item, ItemRef::Def(d) if g.is_prelude(d));
    let levels = if decl.level_names.is_empty() {
    let message = match limit.resource {
    let most = MOST_NODES_AS_A_TREE;
    let mut all_terms: Vec<TmId> = params.iter().map(|&(_, a)| a).collect();
    let mut children: Vec<(TmId, u32)> = Vec::new();
    let mut fates: Vec<Checked> = Vec::with_capacity(items.len());
    let mut header = String::new();
    let mut items: Vec<ItemRef> = match declared {
    let mut kept = names.clone();
    let mut known: crate::hashed::Map<TmId, u64> = Default::default();
    let mut listed: crate::hashed::Set<ItemRef> = Default::default();
    let mut names = Names::default();
    let mut order = Vec::with_capacity(all.len());
    let mut out = format!("record {}", tn(&decl.name));
    let mut out = if declared.iter().all(|t| *t == declared[0]) {
    let mut params = Vec::new();
    let mut placed: crate::hashed::Set<ItemRef> = Default::default();
    let mut text = String::new();
    let mut universe = in_short(short, decl.formation_ty, (0, 0));
    let mut work: Vec<(TmId, bool)> = roots.iter().map(|&t| (t, false)).collect();
    let name = crate::names::text_name(&def.name);
    let names = g
    let no_boundary = |mut ty: TmId| {
    let np = decl.nparams();
    let p = quoting(Printer::of(g, stack)).with_level_names(decl.level_names.to_vec());
    let p = quoting(Printer::of(g, stack)).with_level_names(decl.level_names.to_vec());
    let p = quoting(Printer::of(g, stack)).with_level_names(names);
    let param_names: Vec<_> = params.iter().map(|&(x, _)| Some(x)).collect();
    let params = if def.level_names.is_empty() {
    let peel = |ty: TmId| {
    let scope = p.scope(&param_names, &[], &[], &[], &all_terms);
    let Some(def) = g.def(d) else {
    let stats = crate::pool::Stats {
    let term = |t| print_def_term(g, d, t, stack);
    let tn = |n: &str| crate::names::text_name(n).into_owned();
    let tn = |n: &str| crate::names::text_name(n).into_owned();
    let ts = (*g).terms();
    let ts = (*g).terms();
    let ts = g.terms();
    let types = (params.iter().map(|&(_, a)| a)).chain(fields().map(|(_, a)| a));
    let written: Vec<_> = (names.iter()).map(|n| crate::names::text_name(n)).collect();
    lets: Shortens,
    match item {
    match item {
    match item {
    most: u64,
    name: String,
    name_span: (usize, usize),
    numbering: Option<crate::binary::Numbering>,
    Ok(Some(match def.body {
    Ok(text)
    order
    order
    order.extend(own.iter().filter(|item| !met.contains(item)));
    out += &format!(" : {} where\n", p.term_under(&mut names, floor, universe));
    out_of_turn: &OutOfTurn<'_>,
    out_of_turn: &OutOfTurn<'_>,
    print_def_as(g, d, &Shortened::default(), stack)
    print_items_of_at_most(g, items, stack, MOST_NODES_AS_A_TREE)
    printed_items(g, items, stack, (most, None))
    printed_items(g, items, stack, (MOST_NODES_AS_A_TREE, Some(lets)))
    pub admitted: Vec<DefId>,
    pub bodies: Vec<String>,
    pub bytes: &'a [u8],
    pub called: &'a str,
    pub checking: crate::pool::Stats,
    pub datas: Vec<DataId>,
    pub fn data_sig(&self, x: DataId) -> Option<&antt_terms::data::DataSig> {
    pub fn field_sites(&self) -> &[Span] {
    pub fn globals(&self) -> &Globals {
    pub fn into_globals(self) -> G {
    pub fn is_empty(&self) -> bool {
    pub fn items(&self) -> &[Item] {
    pub fn load(&mut self, src: &str) -> Result<Outcome, FrontError> {
    pub fn load_bodies(&mut self, bodies: &[Body<'_>], pool: &Pool) -> Result<Outcome, FrontError> {
    pub fn load_items(
    pub fn load_items_trusted(
    pub fn load_on(
    pub fn load_some_items_trusted(
    pub fn load_trusted(
    pub fn normal_form(&self, name: &str, by: Normalizes) -> Result<String, Refusal> {
    pub fn numbering(mut self, numbering: crate::binary::Numbering) -> Session<G> {
    pub fn on_globals(globals: G) -> Session<G> {
    pub fn on_stack(stack: antt_terms::StackBudget) -> Session {
    pub fn print(
    pub fn print_all(&self, stack: StackBudget) -> Result<String, Refusal> {
    pub fn print_data(
    pub fn print_record(
    pub fn refs(&self) -> Vec<crate::scope::Ref> {
    pub fn scoped<R>(
    pub fn site(&self, name: &str) -> Option<Span> {
    pub fn stats(&self) -> &LoadStats {
    pub fn taking_bodyless(mut self, bodyless: crate::binary::Bodyless) -> Session<G> {
    pub fn timings(&self) -> &[Timing] {
    pub fn type_of(&self, name: &str, stack: StackBudget) -> Result<String, Refusal> {
    pub fn type_of_name(&self, name: &str, stack: StackBudget) -> Result<String, Refusal> {
    pub fn with_globals(globals: Globals) -> Session {
    pub fn wording(mut self, words: Words) -> Session<G> {
    pub interfaces: Vec<String>,
    pub item: Item,
    pub items: usize,
    pub micros: u128,
    pub name: String,
    pub peak_store_bytes: u64,
    pub preparing: std::time::Duration,
    pub records: Vec<RecordId>,
    pub steps: u64,
    pub store_census: Vec<antt_terms::store::TableCensus>,
    pub under: String,
    pub(crate) static MEANWHILE: std::cell::Cell<Option<Box<dyn FnOnce()>>> = const { std::cell::Cell::new(None) };
    r: RecordId,
    Record(RecordId),
    Record(RecordId, antt_terms::record::RecordSig),
    refs: crate::scope::RefSink,
    refs_end: usize,
    Refusal::new(antt_terms::ErrorKind::ResourceLimit, message)
    root: ItemRef,
    roots: &[ItemRef],
    scoped: Option<Vec<Scoped>>,
    short.get(&(t, of.0 as u32, of.1)).copied().unwrap_or(t)
    short: &Shortened,
    sites: crate::hashed::TextMap<String, Span>,
    sites: Vec<(String, Span)>,
    Some(out)
    Some(out)
    spans: std::collections::BTreeMap<TmId, Span>,
    stack: antt_terms::stack::StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stats: LoadStats,
    t: TmId,
    timings: Vec<Timing>,
    Trust(TrustedAdmission),
    use antt_terms::globals::DataName;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    while let Some((t, children_are_known)) = work.pop() {
    while let Some(item) = work.pop() {
    while order.len() < all.len() {
    with_what_they_mention(g, &[root], &keep, out_of_turn)
    words: Option<Words>,
    written.join(" ")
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
    } else {
    } else {
    } else {
    })
    })
    }))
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
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Debug)]
) -> (Checking, Vec<Checked>, crate::pool::Stats) {
) -> Result<Option<String>, ResourceLimitExceeded> {
) -> Result<Option<String>, ResourceLimitExceeded> {
) -> Result<Option<String>, ResourceLimitExceeded> {
) -> Result<Option<String>, ResourceLimitExceeded> {
) -> Result<Option<String>, ResourceLimitExceeded> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, Refusal> {
) -> Result<String, ResourceLimitExceeded> {
) -> Vec<ItemRef> {
) -> Vec<ItemRef> {
//
// ======================================================================= printing over a table
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// text: antt-elab's `artifact.rs`) prints exactly what `antt print` prints.
// that is not this crate's session (the surface elaborator writing a checked module back as core
// The printers above as free functions of a kernel table, so that a caller holding a `Globals`
//! A checking session: a [`Globals`] driven from text. [`Session::load`] parses a file and
//! submits its definitions to the kernel in order, stopping at the first error.
/// (`PRINT_NODE_BUDGET` in `binary.rs`, whose comment gives the measurement).
/// (each one's mentions are earlier items or already installed, so in that order everything an
/// [`print_data`]. Too deep a term unwinds.
/// [`print_def`], with the terms of `short` in place of the definition's own.
/// [`print_items`], but that an item with more nodes than that, or a long one that they bring to an eighth, gets `let`s for the large parts that it repeats.
/// [`print_items`], with the bound given.
/// [`print_record`]. Too deep a term unwinds.
/// [`Session::load_trusted`]).
/// `&mut Globals` lent by a caller that cannot move its table out.
/// `antt_elab::panic_hook::quiet_resource_limit_unwinds` writes one line for the first; a hook that
/// `f.@where.g` is from `f` (a front end names in that way what it makes for a declaration beside the item itself); and the proposition
/// `g` has no such declaration; `stack` and `Err`: as for [`print_def_term`].
/// `limit`. It has words of its own: the limit's speak of checking, and what is printed was checked.
/// `of`: the numbers by which [`Shortened`] goes.
/// `out_of_turn`: of a definition that was prepared later than its turn, where the arena stood then; its number orders it among its like.
/// `own`, in the order given, after all else that it mentions, directly or not, but for the built-in prelude. The order of those goes by names and
/// `Rc<RefCell<…>>`, would resolve to the trait's method and not `RefCell`'s.)
/// A checking session over the kernel table `G`: its own (`Globals`, the default), or a
/// A closed term of definition `d` of `g`, its level parameters printed by name. Printing recurses
/// A data declaration of `g` printed back in the text format ([`Session::print_data`]). `None` if
/// A header's level parameters, each as the text format writes a name.
/// A record declaration of `g` printed back in the text format ([`Session::print_record`]). `None`
/// A tree of at most so many nodes is left as it is.
/// An item of a text with its names resolved, as it is handed to the kernel ([`Session::scoped`]).
/// and `Err`: as for [`print_def_term`].
/// and are not included) and what its trace
/// as deep as the term, outside any task. So `stack` is the budget of the calling thread, which
/// ASSUMED one (an axiom, or under `antt check --allow-holes` a declaration with holes) prints as `axiom name {levels} : type`, a sealed
/// budget can follow. The printer raises that refusal as a panic, which is caught here after the
/// checked, with what reporting its verdict and recording its admission will need.
/// checks of what was derived, whose TIME is in here though their steps are not — its
/// computed from these (`bench/workload/README.md`).
/// constant as `sealed name {levels} : type`, a proposition symbol as `symbol name ≤ bound`. `None` if `g` has no such definition; `stack`
/// data declaration — a reference to any sort or constructor of a mutual block included — is
/// Definition `d` of `g` as a text-format item: `name {levels} : type` and `name = body`. A definition with no body is one line: an
/// definition; signature check and boundary typing for a data declaration, and with debug assertions also the
/// derivation and the freezing of every item's block happen earlier, when the item is prepared,
/// freeze — sequential), then checking it (`pool.rs`).
/// from nothing else: whoever built the items has no say in it beyond the names that they gave. `Err` with `ResourceLimit` names the first
/// graph: forty nodes, each of which holds the one before it twice, are a text of 2⁴⁰ leaves. It is the bound of a cached file's listing
/// have a constructor of that name, which are several where declarations share one. Empty if `g` holds nothing under that name.
/// here as the pool catches a check's, so that the caller installs what precedes it before
/// How many nodes `roots` have together when each is written out as a tree; `u64::MAX` if that is more than a `u64` holds. It takes time in
/// How many nodes one item may have, written out as a tree, for [`print_items`] to print it. A text has no sharing, and an item's terms are a
/// How Phase B of a load admits the prepared items ([`Session::load_on`] /
/// How the last [`Session::load`] went, in time: preparing the file (parse, scope, derive,
/// if `g` has no such declaration; `stack` and `Err`: as for [`print_def_term`].
/// item needs is published), none checked. `stack` is this thread's budget: the scope pass, the one
/// item that nests deeper than `stack` can follow, or that has more than [`MOST_NODES_AS_A_TREE`] nodes when it is written out.
/// kernel pass such an item gets, recurses on the term's nesting and probes it. The fates are
/// mentions alone, so it does not turn on when an item came into the session: each item stands after what it mentions, and those go by name.
/// name is the `name` of an earlier item. The workload's dependency-graph measurements are
/// named by its first sort, the same string as that declaration's own `name`, so every listed
/// need not be the one that `g`'s tasks ran on, and `Err` is a term nested deeper than that
/// need not import the `Borrow` traits: with them in scope, `self.refs.borrow_mut()`, on an
/// One admitted item, in file order.
/// One body for [`Session::load_bodies`]: what its items' names begin with, how many it holds, and what a refusal calls it.
/// One item of `g` as a declaration of the text format ([`print_def`], [`print_data`], [`print_record`]).
/// One item of the file after Phase A of [`Session::load`]: prepared by the kernel, not yet
/// out: every session has it, and no text may declare its names. (A root is listed even if it is built in: it was asked for.)
/// Phase B under a grant of trusted admission: every item admitted in file order on this thread
/// picked items, each once. With `keep` always true that is all that `roots` rest on. Of what is mentioned, the kernel's built-in prelude is left
/// process's panic hook has run. Rust's own hook writes a "thread panicked" line to stderr for each.
/// proportion to the graph.
/// Puts into words why the kernel refuses an item, of which it has given the kind alone ([`Session::wording`]).
/// re-raising it); everything after either `NotChecked`.
/// recorded — the items whose interfaces it read and the definitions whose bodies it looked
/// returns at once for this payload writes none.
/// shaped as the pool's: `Admitted` with no cost; `Rejected` for an item whose names are taken or
/// symbols that those mention, each of which is one line. In the order of [`with_what_they_mention`].
/// Terms of `item` that between them hold every term that its print writes.
/// texts are worth more than a refusal of them all (an editor's hovers, a check's report).
/// The `ResourceLimit` error for a print of `what` ("its type", an item's name in backquotes) that met
/// The `ResourceLimit` error for a print of `what`, if `t` has more than [`MOST_NODES_AS_A_TREE`] nodes when it is written out.
/// The error `e` of the task that computed `what` ("its normal form") of something that checked, reworded
/// The items that `g` holds under `name`: a definition, a data declaration by one of its sorts, or a record; or else the data declarations that
/// The name under which `g` holds `item`: a data declaration's is its first sort's. `None` if `g` has no such item.
/// The table a session holds as `G`. (Functions with the bound written out, so that this file
/// the task ran on: the words give its size.
/// The terms of an item under `let`s, and how many nodes they have then, from whoever can give the `let`s their types.
/// The β-normal form of a definition that has a body.
/// These items of `g`, in the order given, as a text in the text format, with an empty line after each. It is made from what the kernel holds and
/// They stand in the order in which the kernel prepared them, or of their turns, except that no item comes before one that it mentions.
/// this puts items in that order (an empty block stands before the one that begins where it does).
/// Those of `roots` that `keep` picks, and every item that `keep` picks and that they mention ([`Globals::mentions_of`]), directly or through other
/// through (`docs/parallelism.md`), by name, in first-read order, each at most once per list. A
/// to speak of computing, because the kernel's own words speak of checking. `stack` is the budget that
/// What admitting one item cost: wall-clock time of the kernel's CHECK (type and body check for a
/// What is printed in place of a term of an item. Keyed by the term, the number of variables around it (and of faces before it), and the path constructor's number from 1 (else 0).
/// What loading a file achieved.
/// What stands where a term was to be shown and nests too deep to print, for a caller whose other
/// What the kernel holds for one declaration: `root`; the items that it mentions, at any remove, under names made from its own, as
/// Where `item`'s block of terms lies in the arena of `g`. The kernel closes the blocks in the order in which the items were prepared, so
/// Where the arena stood when it was a definition's turn, if it was prepared later.
/// whose data signature nothing can be derived for; `Panicked` if admitting it panicked (caught
enum Admit<'p> {
fn admit_on_trust(
fn block_of(g: &Globals, item: ItemRef, out_of_turn: &OutOfTurn<'_>) -> (u32, u32, u128) {
fn data_text(g: &Globals, d: DataId, short: &Shortened, stack: StackBudget) -> Option<String> {
fn in_short(short: &Shortened, t: TmId, of: (usize, u32)) -> TmId {
fn level_names(names: &[std::sync::Arc<str>]) -> String {
fn print_def_as(
fn printed_items(
fn printed_terms(g: &Globals, item: ItemRef) -> Vec<TmId> {
fn record_text(g: &Globals, r: RecordId, short: &Shortened, stack: StackBudget) -> Option<String> {
fn table<G: std::borrow::Borrow<Globals>>(held: &G) -> &Globals {
fn table_mut<G: std::borrow::BorrowMut<Globals>>(held: &mut G) -> &mut Globals {
impl Outcome {
impl Session {
impl<G: std::borrow::BorrowMut<Globals>> Session<G> {
pub const LONG: u64 = 10_000;
pub const MOST_NODES_AS_A_TREE: u64 = crate::binary::PRINT_NODE_BUDGET;
pub const TOO_DEEP: &str = "(nested too deep to print)";
pub enum Item {
pub enum Scoped {
pub fn after_all_that_they_rest_on(g: &Globals, own: &[ItemRef]) -> Vec<ItemRef> {
pub fn item_name(g: &Globals, item: ItemRef) -> Option<&std::sync::Arc<str>> {
pub fn items_named(g: &Globals, name: &str) -> Vec<ItemRef> {
pub fn nodes_as_a_tree(ts: &antt_terms::syntax::Terms, roots: &[TmId]) -> u64 {
pub fn not_computed(what: &str, stack: StackBudget, mut e: Refusal) -> Refusal {
pub fn not_printed(what: &str, limit: ResourceLimitExceeded) -> Refusal {
pub fn print_data(
pub fn print_def(
pub fn print_def_term(
pub fn print_item(
pub fn print_items(g: &Globals, items: &[ItemRef], stack: StackBudget) -> Result<String, Refusal> {
pub fn print_items_with_lets(
pub fn print_record(
pub fn too_long_as_a_tree(ts: &antt_terms::syntax::Terms, t: TmId, what: &str) -> Option<Refusal> {
pub fn with_what_is_named_after_it(
pub fn with_what_they_mention(
pub struct Body<'a> {
pub struct LoadStats {
pub struct Outcome {
pub struct Session<G = Globals> {
pub struct Timing {
pub type Normalizes = fn(&Globals, DefId) -> Result<TmId, Refusal>;
pub type OutOfTurn<'a> = dyn Fn(DefId) -> Option<u32> + 'a;
pub type Shortened = crate::hashed::Map<(TmId, u32, u32), TmId>;
pub type Shortens = fn(&Globals, ItemRef, StackBudget) -> Option<(Shortened, u64)>;
pub type Words = fn(&Globals, &Scoped, antt_terms::ErrorKind) -> Option<antt_terms::Error>;
pub(crate) fn print_items_of_at_most(
struct Prepared {
thread_local! {
use antt_terms::globals::{Checking, DefBody, ItemRef, PreparedItem, TaskCost};
use antt_terms::store::{ResourceLimitExceeded, catch_resource_limit};
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use crate::ast::{Clause, Decl, Span};
use crate::lexer::{LineMap, blocks, check_characters, lex, line_col};
use crate::names::quoting;
use crate::parser::Parser;
use crate::pool::{Checked, Pool, Schedule};
use crate::print::{Names, Printer};
use crate::refusal::Refusal;
use crate::scope::{Declared, DeclaredName, KnownCon, NameEnv, Scope};
use crate::{FrontError, FrontErrorKind};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
