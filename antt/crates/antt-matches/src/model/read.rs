























































































                            // (its own variable: an earlier file's module may have had the name)
                            faces.push((face(m, cx, fx)?, check(m, cx, value, Some(family))?));
                            let x = self.declare_outer(&name, &ty)?;
                            self.module.push((name, x));
                            Some((self.positions(&cons, z), self.call_arg(t)))
                        "_".to_owned()
                        (true, Sx::NamedArg(z, t)) => {
                        .collect();
                        .count();
                        .iter()
                        .iter()
                        .map(|n| (vars[n.name.0 as usize].clone(), n.value, n.ty))
                        .names
                        .rev()
                        .take_while(|b| is_the_interval(&b.2))
                        _ => CallArg::Other,
                        _ => None,
                        _ if implicit(j) => CallArg::Blank,
                        after: explicit.len(),
                        binders.push(r.clone());
                        calls: &texts,
                        clauses: Vec::new(),
                        continue;
                        cx.locals.push((z.clone(), x_value, Some(ty)));
                        Err(why) => m.refuse_outside(why),
                        explicit.push(self.pat(arg)?);
                        fields.push((x, *plicity == Plicity::Implicit));
                        for (fx, value) in rows {
                        for (name, _, ty) in group {
                        hypothesis.clone_from(h);
                        indent: item[0].len() - item[0].trim_start().len(),
                        leaf: Some(at_a_leaf),
                        let (x, x_value) = self.m.generic(z, ty);
                        let base = m.params_of_record(r, &ps);
                        let family = check(m, cx, family, None)?;
                        let mut faces = Vec::new();
                        let tele = m.records[r.0 as usize].fields.clone();
                        let ty = check(&mut self.m, &mut cx, ty, None)?;
                        lines: String::new(),
                        locals,
                        members: &shared,
                        n.clone()
                        name,
                        name_at: self.m.span(z),
                        named_arg(arg).ok_or("`{…}` in a pattern is `{z}` or `{z = p}`")?;
                        names: &names,
                        nodes: &leaf.nodes,
                        Ok(m.ext_value(dims, family, faces))
                        Ok(value) => Ok(m.read_back(value)),
                        parts.insert(0, first);
                        passed_over: false,
                        pat: self.pat(p)?,
                        positions: self.positions(&cons, z),
                        serve: &serve,
                        Some(ran(m.entry_type(&tele, &base, &values))?)
                        Some(ran(m.sigma_field(&fields, &values))?)
                        Some(Some(arg)) => lhs.call_arg(arg),
                        Sx::Tuple(parts)
                        ty: parser.term()?,
                        word.rsplit('.').take_while(|k| numbered(k)).collect();
                        }
                        }
                        }
                    && self.toks.get(self.at + 1).is_some_and(|t| t == "}") =>
                    &mut found,
                    &mut next,
                    &p.clauses[0].1,
                    (1, one) => one,
                    (1, Sx::Restricted(ty, rows, _)) => Sx::Restricted(ty, rows, true),
                    ([(_, _, Sx::Name(r))], Sx::Name(h)) => {
                    (_, first) => {
                    (self.confirmed).push(("mutual".to_owned(), clause.0, holds, binders))
                    (self.confirmed).push((p.name.clone(), clause.0, holds, binders))
                    (|| {
                    ..
                    .and_then(|c| cx.names.cons.get(c));
                    .binders
                    .collect(),
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .collect::<Read<Vec<_>>>()?;
                    .count();
                    .filter(|a| !a.0)
                    .filter_map(|a| match a {
                    .insert(0, (x_name.clone(), Plicity::Explicit));
                    .iter()
                    .iter()
                    .iter()
                    .map(|(b, a)| (*b, mark_calls(a, fs, found, next)))
                    .map(|a| self.call_arg(&a.1))
                    .map(|j| match laid.get(j) {
                    .map(|p| self.pat(p))
                    .map(|x| x.0)
                    .max()
                    .strip_prefix("ap_")
                    .take_while(|x| at_the_interval(&self.m, x))
                    .unwrap_or(0);
                    _ => Body::Term,
                    _ => None,
                    _ => return Err("a case of `elim … as` is flat".to_owned()),
                    after: patterns.len(),
                    args
                    args,
                    args.push((true, arg));
                    as_a_dimension(pat);
                    as_a_dimension(pat);
                    at,
                    at,
                    at: lhs.m.span("call"),
                    at: self.m.span("_"),
                    at: self.m.span(h),
                    binders: named_binders,
                    break;
                    cases.push((pattern, self.term()?));
                    clauses,
                    columns,
                    cons,
                    cons,
                    continue;
                    end = cod;
                    end => (end, &no_rows),
                    explicit,
                    explicit: explicit.into(),
                    faces.push((at, check(&mut self.m, &mut cx, value, Some(whole))?));
                    field: Rc::new(self.pat(r)?),
                    field: Rc::new(self.pat(r)?),
                    fields.push((None, self.application()?));
                    fields.push((Some(name), ty));
                    fields.truncate(word.matches('.').count());
                    flush(&mut word, &mut out);
                    for (z, plicity, ty) in binders {
                    hypothesis: None,
                    hypothesis: Some(self.var(h)),
                    id: CallId(id),
                    if !braced {
                    if binders.last().is_some_and(|b| is_the_interval(&b.2)) =>
                    indent: 0,
                    info.implicit[k] && self.m.vars[info.fields[k].0 as usize].name == name
                    labels: crate::text::Labels::places(),
                    last.push('\n');
                    last.push_str(line);
                    leaf: None,
                    left -= usize::from(!implicit(short));
                    let (name, _, ty) = group.remove(0);
                    let (z, p) =
                    let arg = self.braced()?;
                    let at = face(&mut self.m, &mut cx, fx)?;
                    let at_a_leaf = AtALeaf {
                    let dims = vars.split_off(vars.len() - own);
                    let locals = leaf
                    let mut cx = Cx {
                    let mut fields: Vec<&str> =
                    let mut parser = Parser::new(&whole);
                    let mut parser = Parser::new(&whole);
                    let name = parser.next()?;
                    let numbered = |k: &str| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit());
                    let own = binders
                    let pattern = self.application()?;
                    let stem = word.len() - fields.iter().map(|k| k.len() + 1).sum::<usize>();
                    lines: String::new(),
                    locals: locals.clone(),
                    match check(m, &mut cx, &marked, Some(leaf.against)) {
                    matches!(m.node(m.vars[x.0.0 as usize].ty), Node::Interval)
                    module_at = Some(indent);
                    n.parse().ok()
                    n.parse().ok()
                    name: word,
                    name_at: lhs.m.span(x),
                    named,
                    named.push(Named {
                    named: named.into(),
                    names.push(if let Sx::Name(n) = arg {
                    names.push(name.clone());
                    names: &self.names,
                    None
                    None
                    None
                    of: FunctionId(callee as u32),
                    out.extend((stem > 0).then(|| word[..stem].to_owned()));
                    out.extend(fields.iter().rev().map(|k| format!(".{k}")));
                    out.push(".".to_owned());
                    out.push(ch.to_string());
                    out.push(stem.to_owned());
                    parser.at = 2; // `mod _`
                    parser.expect(":")?;
                    parts.push(self.term()?);
                    parts: parts.into(),
                    passed_over: false,
                    pat: lhs.pat(q)?,
                    patterns.push(lhs.pat(arg)?);
                    pending = Some(Pending {
                    positions: vec![binder_names.iter().position(|b| b == x)],
                    return Err(format!("`{con}`'s type does not end in `{name}`"));
                    return Err(format!("`{con}`'s type does not end in `{name}`"));
                    self.at += 1;
                    self.at = start;
                    self.atom()?
                    self.eat("|");
                    self.expect("↦")?;
                    self.finish(p, serve, compile)?;
                    self.m.declare_faces(id, dims, faces);
                    short += 1;
                    Some(Box::new(self.atom()?))
                    Some(Node::Record(r, ps)) => {
                    Some(Node::Sigma(fields)) if values.len() < fields.len() => {
                    std::slice::from_ref(&p.name),
                    Sx::Blank
                    Sx::Name(y) if lhs.vars.contains(y) => Body::ElimOfNoCase(lhs.var(y)),
                    Sx::Restricted(end, rows, _) => (&**end, rows),
                    ty,
                    Vec::new()
                    while let Some(group) = parser.binder_group()? {
                    written.next();
                    |j: usize| named_binders.get(j).map(|b| b.1) == Some(Plicity::Implicit);
                    || (explicit.peek().is_none() && (!implicit || braced.is_empty()))
                    || matches!(a, Sx::Blank)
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
                    })()
                    });
                    });
                    });
                    };
                    };
                "`{name}` is not applied to all its parameters and indices"
                "data" => self.data(first, &item[1..])?,
                "mod" if !first.trim_start().starts_with("mod _") => {}
                "module" | "mod" => {
                "mutual" => self.mutual(&item[1..], serve)?,
                "record" | "axiom" => return Err(format!("`{word}` is not read")),
                "use" | "from" => {}
                && !first[word.len()..].trim_start().starts_with(':')
                && p.name == word
                '(' | ')' | '{' | '}' | '[' | ']' | ',' | '|' | 'λ' => {
                (0..info.fields.len()).find(|&k| {
                ([(_, _, r)], Sx::Blank) => Pat::WithHypothesis {
                ([(_, _, r)], Sx::Name(h)) => Pat::WithHypothesis {
                (names.clone(), serve.clone(), members.clone(), calls.clone());
                );
                *con.ok_or_else(|| format!("`{name}` is no constructor of the expected type"))?,
                .any(|it| code.trim_start().starts_with(it))
                .as_ref()
                .chain(is)
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .collect();
                .collect::<Read<Vec<_>>>()?;
                .collect::<Read<Vec<_>>>()?;
                .filter(|a| !matches!(a, Sx::NamedArg(..)))
                .filter(|a| a.0)
                .filter_map(|a| named_arg(&a.1))
                .find(|(x, _)| x == z)
                .find(|p| p.name == word)
                .find_map(|(n, p)| (*n == m.vars[z.0 as usize].name).then_some(p));
                .first()
                .fold(cod?, |cod, x| m.pi_value(x, cod)))
                .for_each(|(x, y)| read_off(m, *x, *y, found));
                .for_each(|(x, y)| read_off(m, *x, *y, found));
                .for_each(|(x, y)| read_off(m, *x, *y, found));
                .into_iter()
                .into_iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter_mut()
                .map(|(_, v)| *v)
                .map(|(b, a)| (*b, mark_calls(a, fs, found, next)))
                .map(|(n, p, ty)| (n.clone(), *p, mark_calls(ty, fs, found, next)));
                .map(|(n, ty)| (n.clone(), mark_calls(ty, fs, found, next)))
                .map(|(p, t)| (p.clone(), mark_calls(t, fs, found, next)))
                .map(|_| 0)
                .map(|m| Box::new(mark_calls(m, fs, found, next)));
                .map(|n| (n, plicity, ty.clone()))
                .map(|p| face(m, cx, p))
                .map(|p| face(m, cx, p))
                .map(|p| mark_calls(p, fs, found, next))
                .next()
                .ok_or("a call that does not write every explicit column")?;
                .ok_or("a clause with no signature")?;
                .ok_or_else(|| format!("a field of `{name}` that is not written"))?,
                .rev()
                .zip(qs.iter().chain(js))
                .zip(ys)
                .zip(ys)
                // `p.0.1`: each numbered field is a token
                // a column that the call leaves out: an implicit one is a blank; an explicit one is
                // a path constructor's dimensions stand last, and scope checking binds them as dimensions
                // a path constructor: the binders at 𝕀 that stand last are its dimensions; its boundary follows
                // the η-expansion's (11.1)
                _ => binders.push("_".to_owned()),
                _ => Body::Term,
                _ => format!(" {x}"),
                _ => return Err("no pattern".to_owned()),
                _ => texts.push((*line).to_owned()),
                _ => {
                _ => {
                _ => {
                applied_to.push(Typed { value, ty: dom });
                args
                args.iter()
                at,
                at,
                at.push(check(m, cx, arg, Some(interval))?);
                at: self.m.span(x),
                binders.push(hypothesis);
                binders: info.binders.clone(),
                block.push(Pending {
                body.clone()
                body: kind,
                c => word.push(c),
                c if c.is_whitespace() => flush(&mut word, &mut out),
                CallArg::Con {
                CallArg::Variable(PatVar(k as u32), args.len())
                calls,
                calls.push(Call {
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), cod)
                check(m, cx, &Sx::Lam(rest.to_vec(), body.clone()), Some(family))
                check(m, cx, body, cod)
                check(m, cx, body, Some(family))
                check(m, cx, plain[1], Some(ty))?,
                check(m, cx, plain[2], Some(ty))?,
                Check::TheClause => {
                Check::TheClause => {
                Check::TheLeaf => self.leaves.push(("mutual".to_owned(), clause.0, holds)),
                Check::TheLeaf => self.leaves.push((p.name.clone(), clause.0, holds)),
                cod => check(m, cx, cod, None),
                cons.push(parser.next()?);
                continue;
                continue;
                continue;
                crate::text::Labels::places(),
                cx.locals.push((name, x_value, Some(ty)));
                cx.locals.push((name.clone(), x_value, Some(interval)));
                cx.locals.push((name.clone(), x_value, Some(ty)));
                cx.locals.push((p, x_value, Some(ty)));
                cx.locals.push((y.clone(), x_value, Some(ty)));
                explicit: patterns,
                f = ran(m.app_value(f, values[k]))?;
                f = ran(m.app_value(f, values[k]))?;
                f = ran(m.ext_app_value(f, at))?;
                faces.push((face(m, cx, fx)?, check(m, cx, value, Some(ty))?));
                family
                first = rest.trim_start().to_owned();
                first = rest.trim_start();
                for (braced, arg) in args {
                for (fx, value) in rows {
                for pat in &mut explicit[from..] {
                found.is_empty()
                global
                global.ty = self.m.pi_value(*x, global.ty);
                global.value = self.m.lam_value(*x, global.value);
                head,
                heads.push(self.data_head(&stripped(item))?);
                id,
                id,
                if !braced {
                if !dims.is_empty() {
                if *braced == (*plicity == Plicity::Implicit) {
                if *dimension {
                if let Some(p) = pending.take() {
                if let Sx::Name(n) = a {
                if let Sx::Name(n) = a {
                if s != sort {
                if self.peek() == Some("{")
                indices.push(x);
                info.fields.clone(),
                info.implicit.clone(),
                info.name.clone(),
                is,
                j == binders.len()
                JForm::J => m.data_value(prelude::ID, vec![ty, a], vec![end_value]),
                JForm::JPrime => m.data_value(prelude::ID, vec![ty, end_value], vec![a]),
                k += 1;
                k += 1;
                k += dims.len();
                leaf: None,
                leaf: None,
                let (dom, var, cod) = pi_parts(m, Some(zty)).ok_or("applied to too much")?;
                let (end, rows) = match end {
                let (laid, _) = laid_out(named_binders, Some(short), &written)?;
                let (mut explicit, mut named) = (Vec::new(), Vec::new());
                let (name, _, ty) = binders.remove(0);
                let (ty, clauses) = (parser.term()?, Vec::new());
                let (x, q) = named_arg(arg).ok_or("`{…}` in a clause is `{x}` or `{x = p}`")?;
                let (x, x_value) = m.generic(&name, ty);
                let (x, x_value) = m.generic(name, interval);
                let (x, x_value) = m.generic(name, ty);
                let (x, x_value) = self.m.generic(&p, ty);
                let (x, x_value) = self.m.generic(y, ty);
                let args = (0..columns)
                let args = if let Sx::App(_, args) = lhs {
                let at = &values[k..k + dims.len()];
                let at = self.m.span("tuple");
                let at = self.m.span(c);
                let at_the_interval = |m: &Model, x: &(VarId, bool)| {
                let binder = ("_".to_owned(), Plicity::Constraint, proofs);
                let columns = *columns;
                let con = con.and_then(|cs| cs.iter().find(|c| m.cons[c.0 as usize].sort == s));
                let con = derived
                let cons = self.names.cons[c].clone();
                let cons = self.names.cons[c].clone();
                let dims = (cons.iter().map(|c| self.m.cons[c.0 as usize].dims.len()))
                let dims: Vec<VarId> = (fields.split_off(fields.len() - own).into_iter())
                let explicit = args
                let first = self.term()?;
                let from = explicit.len().saturating_sub(dims);
                let holds = self.holds(ty)?;
                let id = self.m.declare_con(sort, &con, fields, target);
                let implicit =
                let info = &self.m.cons[c.0 as usize];
                let k = self.vars.iter().position(|v| v == x).expect("just found");
                let lhs = parser.application()?;
                let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at.iter().copied()).collect();
                let MemberInfo {
                let motive = if self.eat("as") {
                let mut cases = Vec::new();
                let mut cx = Cx {
                let mut end = &ty;
                let mut faces = Vec::new();
                let mut fields = Vec::new();
                let mut left = reach;
                let mut parser = Parser::new(&whole);
                let mut parts = vec![first];
                let mut short = 0;
                let name = name.clone().unwrap_or_else(|| "_".to_owned());
                let named = args
                let no_rows = Vec::new();
                let Node::Data(s, _, target) = self.m.node(whole).clone() else {
                let own = (fields.iter().rev())
                let parts = parts
                let reach = written.iter().filter(|a| !a.0).count();
                let scrutinee = if self.peek() == Some("[") {
                let Some((braced, arg)) = written.peek() else {
                let ty = check(&mut self.m, &mut cx, &ty, None)?;
                let ty = check(&mut self.m, &mut cx, ty, None)?;
                let ty = check(m, cx, ty, None)?;
                let ty = check(m, cx, ty, None)?;
                let ty = match expected.map(|ty| m.node(ty).clone()) {
                let value = check(m, cx, t, Some(dom))?;
                let whole = check(&mut self.m, &mut cx, end, None)?;
                locals: Vec::new(),
                locals: Vec::new(),
                m.ext_value(dims, family, faces)
                m: &mut self.m,
                map.push((*i, x_value));
                mark_calls(
                match (parts.len(), parts.remove(0)) {
                matches!(a, Sx::Name(n) if !self.names.cons.contains_key(n))
                module_at = None;
                name: self.var(x),
                name: Some(name),
                named,
                named.push(Named {
                names.push(self.next()?);
                names: &self.names,
                names: &self.names,
                names: &self.names,
                None
                None => break,
                None => None,
                out.push((x, ty));
                p.clauses.push((args, parser.term()?));
                p.lines.push_str(&(item.join("\n") + "\n"));
                params.push(x);
                parser.expect(":")?;
                parser.expect("=")?;
                parser.next()?;
                parts.iter().map(|p| self.call_arg(p)).collect(),
                Pat::Con {
                Pat::Tuple {
                Plicity::Explicit
                Plicity::Implicit
                Plicity::Implicit => format!(" {{{b} = {x}}}"),
                Prim::Ap(*con.ok_or_else(|| format!("no derived definition `{name}`"))?)
                ps,
                Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
                return Err("a λ at an extension type binds all its dimensions".to_owned());
                return Err("an extension type takes all its dimensions at once".to_owned());
                return Err("an extension type takes all its dimensions at once".to_owned());
                return Err(format!("a term cannot begin with `{t}`"));
                return Err(format!("clause {} is not confirmed", clause.0));
                return Err(format!("clause {} is not confirmed", clause.0));
                return Ok(());
                return Ok(());
                return Ok(Sx::Pi(binders, Box::new(self.term()?)));
                return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
                return self.sigma(vec![(Some(name), ty)]);
                return;
                self.at += 2;
                self.close_the_module();
                self.constructors(head, &item[1..])?;
                self.expect(")")?;
                self.expect("[")?;
                self.finish(p, serve, compile)?;
                self.names.cons.entry(con).or_default().push(id);
                self.statements.push((p.name, holds));
                Some("{") => {
                Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, x_value)]))?),
                Some(_) => args.push((false, self.atom()?)),
                Some(_) => return Err("a case of `elim … as` is flat".to_owned()),
                Some(indent)
                Some(last) if indent(line) > indent(lines[0]) => {
                Some(mut group) if group.len() == 1 && self.peek() == Some("×") => {
                Some(stem) if !stem.is_empty() => {
                Some(Sx::Blank) | None => binders.push("_".to_owned()),
                Some(Sx::Name(i)) => binders.push(i.clone()),
                Some(Sx::Name(n)) => binders.push(n.clone()),
                Some(Sx::Pi(b, h)) => match (&b[..], &**h) {
                Some(t) if CLOSERS.contains(&t) || t == "[" => break,
                Sx::Elim(Box::new(scrutinee), motive, cases)
                Sx::Elim(y, None, cases) if cases.is_empty() => match &**y {
                Sx::Lam(names, Box::new(body.clone()))
                Sx::Restricted(family, rows, false)
                Sx::Tuple(Vec::new())
                ty = ran(m.subst(cod, &[(var, values[k])]))?;
                ty = ran(m.subst(family, &map))?;
                ty: info.ty,
                unreachable!("just asked")
                value,
                values.push(check(m, cx, part, ty)?);
                vars.push(x);
                vars.push(x);
                vars: Vec::new(),
                Vec::new()
                while !self.eat("]") {
                while left > 0 && short < columns {
                while let Sx::Pi(binders, cod) = end {
                while self.eat(",") {
                zty = ran(m.subst(cod, &[(var, value)]))?;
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
                } = &members[callee];
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                })
                }),
                });
                });
                });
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
            "(" => {
            "_" => Sx::Blank,
            "Below" => Prim::Below(level),
            "below" => Prim::BelowValue(level),
            "elim" => {
            "expected `{tok}`, found `{}`",
            "no_confusion" => Prim::NoConfusion(level),
            "rec_below" => Prim::RecBelow(level),
            "record"
            "Type" => Sx::Type(self.next()?.parse().map_err(|_| "a level is a number")?),
            && !matches!(p.clauses[0].1, Sx::Elim(_, None, _))
            && (1..variables.len()).all(|k| !variables[..k].contains(&variables[k]))
            && let Some((_, _, Some(mut zty))) = cx.locals.iter().rev().find(|l| l.0 == *z).cloned()
            && let Sx::Name(z) = &**head
            && p.clauses[0].0.iter().all(|(_, a)| {
            && {
            &no_args
            (
            (
            (d.params.clone(), d.indices.clone())
            (m.vars[z.0 as usize].name.clone(), plicity)
            )
            )
            )
            ));
            ));
            ),
            );
            *next += 1;
            *pat = Pat::Dimension {
            .0
            .and_then(|(_, a)| {
            .and_then(|k| k.parse().ok())
            .and_then(|t| t.strip_prefix('.'))
            .as_ref()
            .calls
            .chain(names.globals.keys())
            .clone()
            .cloned()
            .cloned()
            .collect()
            .collect();
            .collect();
            .collect();
            .compile_block
            .filter(|n| *n != "Id" && *n != "refl")
            .filter_map(|(_, a)| if let Sx::Name(n) = a { Some(n) } else { None })
            .find(|(b, a)| is_a_level(*b, a))
            .find(|(p, _)| heads(p))
            .find(|c| c.id.0 == id)
            .get(k)
            .get(self.at)
            .globals
            .insert(name.to_owned(), Global { value, ty, binders });
            .is_some_and(|t| !CLOSERS.contains(&t.as_str()) && t != "(" && t != "{")
            .iter()
            .iter()
            .iter()
            .iter()
            .leaf
            .map(|c| {
            .map(|info| self.m.outer(&info.name, info.ty))
            .map(|i| (m.vars[i.0 as usize].name.clone(), Plicity::Explicit)),
            .ok_or("a call of the function outside its bodies")?;
            .ok_or("a call with no number")?;
            .ok_or("no compiler of `mutual` blocks was given")?;
            .ok_or("the text ends too soon")?;
            .ok_or_else(|| format!("no case for `{name}`"))?;
            .or_else(|| self.names.globals.get(name).map(|g| g.ty))
            .or_else(|| self.names.globals.get(name).map(|g| g.value))
            .peek()
            .push_str(&format!("{pad}{lhs} = {}\n", self.m.antt(body)));
            .toks
            .toks
            .unwrap_or(0);
            // `(r → h)` parses as a function type
            // `true false : Bool`: several names, one type
            // `λ x y. t`: the dot that ends the binders clings to the last of them
            // `… (ī : 𝕀) → A [ φ ↦ u | … ]`: the binders at 𝕀 that stand last are the extension type's own
            // a clause of the signature that stands before it
            // an implicit binder that the clause does not write is bound under its own name
            // an implicit field is bound by `{z = x}` or `{z}`, by its declared name, or not at all
            // an item that is indented no more than the `mod _` line ends the module
            // the motive's type: (b' : T) → Id T a b' → Type, or Id T b' a at J'
            _ => CallArg::Other,
            _ => false,
            _ => None,
            _ => read
            _ => return Err("no pattern".to_owned()),
            _ => return Ok(None),
            _ => Sx::Name(tok),
            _ => {
            _ => {
            admitted.push(value);
            args
            at,
            at: 0,
            base = if ["module ", "mod _"]
            binders.extend(group);
            binders.get(columns).map(|b| b.1),
            binders: members[me].binders.iter().map(|b| b.1).collect(),
            body = inner;
            body.clone()
            braced
            break;
            clauses,
            clauses.push(Clause {
            compile_block: None,
            confirmed: Vec::new(),
            continue;
            continue;
            continue;
            continue;
            cx.locals.pop();
            cx.locals.push((name.clone(), x_value, Some(dom)));
            cx.locals.truncate(depth);
            cx.locals.truncate(depth);
            cx.locals.truncate(depth);
            differed: None,
            echo: String::new(),
            end = cod;
            explicit,
            f = ran(m.ext_app_value(f, &at))?;
            faces,
            family,
            fields
            first
            for (_, t) in ts {
            for (braced, arg) in args {
            for (fx, value) in rows {
            for (head, item) in heads.iter().zip(&inner) {
            for (id, callee, written) in found {
            for (name, _, ty) in binders {
            for (name, i) in names.iter().zip(&dims) {
            for (name, plicity) in &binders {
            for (name, ty) in fields {
            for (p, _, ty) in group {
            for (pat, dimension) in patterns.iter_mut().zip(&dimensions) {
            for (x_name, x) in params.iter().rev() {
            for (y, _, ty) in binders {
            for arg in &written[k..k + dims.len()] {
            for con in cons {
            for item in &inner {
            for part in parts {
            found.push((id, member(head).expect("just asked"), args.clone()));
            found.retain(|(x, _)| holes.contains(x) && !solved.iter().any(|(y, _)| x == y));
            functions.push(self.function(p, me, &members, &mut next, serve)?);
            functions: Vec::new(),
            Fx::And(parts)
            Fx::Eq(first, self.next()?)
            Fx::Or(parts)
            Fx::Var(first)
            head
            id: FunctionId(me as u32),
            if !holds {
            if !holds {
            if !self.eat("×") {
            if binders.len() == 1 && self.eat("×") {
            if first[word.len()..].trim_start().starts_with(':') {
            if k + dims.len() > written.len() {
            if let Some(p) = &mut pending
            if let Some(p) = pending.take() {
            if m.ends_in(m.vars[z.0 as usize].ty, sort) {
            if matches!(body, Sx::Name(n) if n == "refl") {
            if module_at.is_some_and(|at| indent <= at) {
            if names.len() < dims.len() {
            if self.eat("→") {
            if self.eat("→") {
            if word.is_empty() {
            in_the_module: Vec::new(),
            info.dims.clone(),
            info.fields.clone(),
            info.implicit.clone(),
            info.sort,
            info.target.clone(),
            inside: HashMap::new(),
            item.push(code);
            k += 1;
            k += dims.len();
            leaf: None,
            leaf: None,
            leaf: None,
            leaf: None,
            leaves: Vec::new(),
            let (_, x) = self.m.outer(&name, dom);
            let (a, b) = (
            let (args, body) = &p.clauses[0];
            let (end, end_value) = m.generic("b'", ty);
            let (interval, depth) = (m.interval(), cx.locals.len());
            let (mut patterns, mut named) = (Vec::new(), Vec::new());
            let (mut vars, mut map) = (Vec::new(), Vec::new());
            let (name, rest) = names.split_first().ok_or("a λ binds something")?;
            let (names, serve, shared, texts) =
            let (x, x_value) = m.generic(name, dom);
            let a = check(m, cx, plain[1], Some(ty))?;
            let a = check(m, cx, plain[1], Some(ty))?;
            let arg = explicit
            let args = args
            let args = if let Sx::App(_, args) = lhs {
            let at = self.m.span(&p.name);
            let b = check(m, cx, plain[3], Some(ty))?;
            let b = check(m, cx, plain[4], Some(ty))?;
            let base = check(m, cx, plain[3], Some(base_ty))?;
            let base_ty = ran(m.app_all(motive, &[a, refl]))?;
            let binder = ("_".to_owned(), Plicity::Explicit, first);
            let binder = ("_".to_owned(), Plicity::Explicit, sigma);
            let binders = binders
            let binders = binders.collect();
            let by_name = args
            let cases = cases
            let cod = match &**cod {
            let cod = match parts {
            let cofibrations = m.cofibrations();
            let con = candidates.iter().find(|c| m.cons[c.0 as usize].sort == s);
            let d = &m.data[sort.0 as usize];
            let depth = cx.locals.len();
            let depth = cx.locals.len();
            let dom = parts.map_or_else(|| m.universe_value(0), |p| p.0);
            let e = check(m, cx, plain[4], None)?;
            let face = face(m, cx, fx)?;
            let face = self.face()?;
            let face = self.face()?;
            let face = self.face()?;
            let family = check(m, cx, plain[2], Some(family_ty))?;
            let family = ran(m.subst(family, &map))?;
            let family_ty = m.arrow(ty, universe);
            let first = dims.remove(0);
            let first = stripped(item);
            let form = if name == "J" { JForm::J } else { JForm::JPrime };
            let from = ran(m.app_value(family, b))?;
            let global = Global {
            let head = Box::new(go(head));
            let holds = self.holds(stated)?;
            let holds = self.holds(stated)?;
            let id = *next;
            let id = ClauseId(next.1);
            let id = match form {
            let indent = item[0].len() - item[0].trim_start().len();
            let info = &m.cons[con.0 as usize];
            let inner = if rest.is_empty() {
            let inner = if rest.is_empty() {
            let interval = m.interval();
            let interval = m.interval();
            let kind = match body {
            let lam = if names.is_empty() {
            let level = args.iter().find(|(b, a)| is_a_level(*b, a));
            let level = level.and_then(|(_, a)| {
            let lhs = parser.application()?;
            let map: Vec<(VarId, Val)> = dims.iter().copied().zip(at).collect();
            let marked = mark_calls(body, &member_names, &mut found, &mut next.0);
            let motive = check(m, cx, plain[2], Some(motive_ty))?;
            let motive = motive
            let motive_ty = m.pi_value(end, over_q);
            let mut at = Vec::new();
            let mut calls = Vec::new();
            let mut cons = Vec::new();
            let mut cx = Cx {
            let mut cx = Cx {
            let mut faces = Vec::new();
            let mut first = item[0].trim_start().to_owned();
            let mut first = item[0].trim_start();
            let mut found = Vec::new();
            let mut found = Vec::new();
            let mut heads = Vec::new();
            let mut hypothesis = "_".to_owned();
            let mut lhs = Lhs {
            let mut names = Vec::new();
            let mut names = Vec::new();
            let mut out = Vec::new();
            let mut parser = Parser::new(&text);
            let mut parser = Parser::new(&whole.collect::<Vec<_>>().join("\n"));
            let mut values = Vec::new();
            let mut vars = Vec::new();
            let mut written = args.iter().peekable();
            let name = self.m.vars[var.0 as usize].name.clone();
            let name = self.next()?;
            let of = check(m, cx, of, None)?;
            let over_q = m.arrow(id, universe);
            let p = block
            let parts = parts
            let parts = parts
            let parts = pi_parts(m, expected);
            let phi = check(m, cx, &Sx::Name(phi.clone()), Some(cofibrations))?;
            let plicity = if *i {
            let proofs = Sx::Proofs(face);
            let q = check(m, cx, plain[5], None)?;
            let r = check(m, cx, &Sx::Name(r.clone()), Some(interval))?;
            let refl = m.con_value(prelude::REFL, Vec::new());
            let rest = &names[dims.len()..];
            let rest = if dims.is_empty() {
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            let rest: Vec<(bool, Sx)> = plain[6..].iter().map(|a| (false, (*a).clone())).collect();
            let result_ty = ran(m.app_all(motive, &[b, q]))?;
            let s = check(m, cx, &Sx::Name(s.clone()), Some(interval))?;
            let scrutinee = Box::new(mark_calls(scrutinee, fs, found, next));
            let Some(global) = self.names.globals.get_mut(&name) else {
            let Some(Node::Ext { dims, family, .. }) = expected.map(|ty| m.node(ty).clone()) else {
            let sorts: Vec<SortId> = heads.iter().map(|h| h.sort).collect();
            let start = self.at;
            let stated = ran(self.m.eval_term(&stated))?;
            let stated = ran(self.m.eval_term(&stated))?;
            let stated = ran(self.m.instance(stated, &[(opaque.0, value)]))?;
            let stated = ran(self.m.instance(stated, &sigma))?;
            let t = check(m, cx, plain[5], Some(from))?;
            let t = self.term()?;
            let Term::Lam(x, inner) = body else { break };
            let to = ran(m.app_value(family, a))?;
            let ty = check(&mut self.m, &mut cx, &p.ty, None)?;
            let ty = check(m, cx, plain[0], None)?;
            let ty = check(m, cx, plain[0], None)?;
            let ty = check(m, cx, plain[0], None)?;
            let ty = check(m, cx, ty, None)?;
            let ty = parser.term()?;
            let universe = m.universe_value(0);
            let universe = m.universe_value(0);
            let value = check(&mut self.m, &mut cx, &lam, Some(ty))?;
            let value = m.j_value(form, ty, a, motive, base, b, q);
            let value = ran(m.tr_value(ty, a, family, b, e, t))?;
            let value = ran(self.m.eval_term(&term))?;
            let vars = lhs.vars;
            let whole = std::iter::once(first).chain(item[1..].iter().copied());
            let whole = std::iter::once(first.as_str()).chain(item[1..].iter().copied());
            let whole = whole.collect::<Vec<_>>().join("\n");
            let word = first.split_whitespace().next().unwrap_or("").to_owned();
            let word = first.split_whitespace().next().unwrap_or("");
            let x = self.m.antt(&Term::Var(*x));
            lhs.push_str(&match plicity {
            locals: Vec::new(),
            locals: Vec::new(),
            locals: Vec::new(),
            locals: Vec::new(),
            m,
            m.face_and(&parts)
            m.face_eq(r, s)
            m.face_of(phi)
            m.face_or(&parts)
            m.refused_call = Some(failed);
            match ch {
            match check {
            match check {
            match if implicit[k] { by_name } else { written.next() } {
            match self.binder_group()? {
            match self.peek() {
            match texts.last_mut() {
            match word {
            match word.strip_suffix('.') {
            match written.next() {
            members.push(member_info(p, ty));
            module: Vec::new(),
            mut dims,
            names
            names,
            names: &self.names,
            names: &self.names,
            names: &self.names,
            names: &self.names,
            next.1 += 1;
            Node::Ext { .. } => {
            Node::Ext { dims, family, .. } if k + dims.len() <= values.len() => {
            Node::Pi { var, cod, .. } => {
            Node::Var(x) => Some(*x),
            None
            None => None,
            None => {
            Ok(m.ext_lam_value(vars, inner?))
            Ok(m.lam_value(x, inner?))
            Ok(m.proj_value(of, *k))
            Ok(m.proofs(face))
            Ok(m.put(Node::Sigma(out)))
            Ok(m.sub_value(ty, faces))
            Ok(m.tuple_value(values))
            Ok(vars
            other => (other, &no_args),
            other => (other, &no_args),
            other => other,
            out.push(Some(arg));
            out.push(vec![code]);
            outers: HashMap::new(),
            p.clauses.push((args, parser.term()?));
            parser.expect("=")?;
            parts
            parts.push(self.conjunction()?);
            parts.push(self.face_atom()?);
            parts.remove(0)
            parts.remove(0)
            ps.iter()
            read_off(m, dom, actual, &mut found);
            return apply_to(m, cx, value, Some(result_ty), &rest);
            return apply_to(m, cx, value, Some(to), &rest);
            return Err("a data type ends in `Type ℓ`".to_owned());
            return Err("a statement's type ends in an `Id`".to_owned());
            return Err("the call is refused".to_owned());
            return Err(format!(
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(face);
            return Ok(m.data_value(prelude::ID, vec![ty, a], vec![b]));
            return Ok(m.put(Node::Unit(level.unwrap_or(0))));
            return Ok(None);
            return Ok(proofs);
            return Ok(Sx::Lam(names, Box::new(self.term()?)));
            return Ok(Sx::NamedArg(name, Box::new(t)));
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
            return Ok(Sx::Pi(vec![binder], Box::new(self.term()?)));
            return Ok(ty);
            return self.declare_outer(&p.name, &p.ty).map(|_| ());
            return self.sigma(vec![(None, first)]);
            return Some(*x);
            rows.push((face, self.term()?));
            self.at += 1;
            self.at += 1;
            self.at = start; // it was no binder after all
            self.define(info.name.clone(), global);
            self.define(p.name, Global { value, ty, binders });
            self.differed = Some((ps[1], is[0]));
            self.eat("|");
            self.echo.push_str(&(item.join("\n") + "\n"));
            self.expect(")")?;
            self.expect("]")?;
            self.expect("}")?;
            self.expect("↦")?;
            self.finish(p, serve, compile)?;
            self.functions.push((info.name.clone(), Rc::new(f)));
            self.in_the_module.push(name.clone());
            self.inside.insert(name.clone(), (global.value, global.ty));
            self.m.bodies.push((
            self.m.declare_together(&sorts);
            self.names.globals.remove(&name);
            self.outers.insert(name, x);
            self.peek().unwrap_or("the end")
            self.vars.len() - 1
            self.vars.push(name.to_owned());
            solved.extend(found);
            Some("(") => (")", Plicity::Explicit),
            Some("{") => ("}", Plicity::Implicit),
            Some((_, var, cod)) => Some(ran(m.subst(cod, &[(var, value)]))?),
            Some((m.interval(), first, rest))
            Some(arg) if !matches!(arg, Sx::Blank) => check(m, cx, arg, ty)?,
            Some(c) => j == c,
            Some(Plicity::Implicit | Plicity::Constraint)
            Some(ran(m.entry_type(&tele, &base, &fields))?)
            statements: Vec::new(),
            sx = Sx::Proj(Box::new(sx), k);
            Sx::App(
            Sx::App(Box::new(head), args)
            Sx::App(head, _) => matches!(&**head, Sx::Name(n) if *n == name),
            Sx::App(head, args) => (&**head, args),
            Sx::App(head, args) => (&**head, args),
            Sx::Blank => CallArg::Blank,
            Sx::Blank => Pat::blank(self.m.span("_")),
            Sx::Call(id, args)
            Sx::Elim(scrutinee, motive, cases)
            Sx::Lam(binders, Box::new(body.clone()))
            Sx::Lam(names.clone(), Box::new(go(body)))
            Sx::Name(c) if self.names.cons.contains_key(c) => {
            Sx::Name(c) if self.names.cons.contains_key(c) => {
            Sx::Name(n) => *n == name,
            Sx::Name(x) if args.is_empty() => Pat::Variable {
            Sx::Name(x) if self.vars.contains(x) => {
            Sx::NamedArg(_, t) => &**t,
            Sx::Pi(binder, h) => match (&binder[..], &**h) {
            Sx::Pi(binders, Box::new(mark_calls(cod, fs, found, next)))
            Sx::Tuple(parts) => CallArg::Tuple(
            Sx::Tuple(parts) => {
            t if CLOSERS.contains(&t) || t == "[" => {
            toks: tokens(text),
            ty = ran(self.m.subst(cod, &[(var, x)]))?;
            ty = Some(ran(m.subst(family, &map))?);
            ty,
            ty: ran(m.subst(ty, &solved))?,
            value: ran(m.subst(value, &solved))?,
            while !parser.eat(":") {
            while !self.eat(".") {
            while let Some(rest) = first.strip_prefix("pub ").or(first.strip_prefix("abbrev ")) {
            while let Some(rest) = first.strip_prefix("pub ").or(first.strip_prefix("abbrev ")) {
            word.clear();
            xs.iter()
            xs.iter()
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
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            })
            })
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
            };
            };
            };
            };
            };
            };
            };
            };
            };
            };
        "0" | "1" if plain.is_empty() => return Ok(m.end(name == "1")),
        "Id" if plain.len() == 3 => {
        "J" | "J'" if plain.len() >= 6 => {
        "Prim.tr" if plain.len() >= 6 => {
        "refl" if plain.is_empty() => return Ok(m.con_value(prelude::REFL, Vec::new())),
        "Unit" if plain.is_empty() && !cx.names.sorts.contains_key("Unit") => {
        "𝔽" if plain.is_empty() => return Ok(m.cofibrations()),
        "𝕀" if plain.is_empty() => return Ok(m.interval()),
        && let Some(&s) = cx.names.sorts.get(sort)
        &[Typed<Val>],
        &[Typed<Val>],
        &Call<M>,
        &mut Model,
        &mut self,
        &Nodes<M>,
        (
        (callee.ty, callee.columns, callee.binders.clone())
        (false, true) if expected.is_some() => ran(m.out_value(value))?,
        (Node::Con(c, xs), Node::Con(d, ys)) if c == d => {
        (Node::Data(s, ps, is), Node::Data(t, qs, js)) if s == t => {
        (Node::Tuple(xs), Node::Tuple(ys)) => {
        (Node::Var(x), _) => found.push((*x, value)),
        (self.inside.get(name).map(|inside| inside.0))
        (self.inside.get(name).map(|inside| inside.1))
        (true, false) => m.put(Node::InS(value)),
        )
        ))
        ))
        ),
        ),
        );
        .calls
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|(b, a)| !is_a_level(*b, a))
        .filter(|(b, a)| *b && !is_a_level(*b, a))
        .find(|c| c.id.0 == id)
        .fold(universe, |cod, y| m.pi_value(y, cod));
        .for_each(|(t, i)| read_off(m, *t, *i, &mut read));
        .into_iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|(z, i)| {
        .map(|a| &a.1)
        .map(|a| &a.1)
        .map(|a| &a.1)
        .map_err(|_| format!("`{name}` is not applied to all its fields"))?;
        .ok_or("a call with no number")?;
        .rev()
        .zip(&implicit)
        .zip(&indices)
        // 13.7: each clause's question, the block's functions being what was compiled.
        // 13.7: each clause's question, the function being what was compiled.
        // `{κ}`, where it is written
        // `λ ī. t` at an extension type binds all its dimensions
        // a constructor begins at each line that is indented as the first of them is
        // an extension type takes all its dimensions at once
        // by its name; or, if the first in braces has no name, that one
        // functions: each signature, and each clause to the signature of its name
        // term: an `elim` with no motive is the tree's (4.8) or the local form's (section 12)
        // variables alone, each once (4.1's NonLinear is the crate's to refuse), and a body that is a
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => None,
        _ => return Err(format!("`{name}` is overloaded, and no type is expected")),
        _ => value,
        _ => {}
        _ => {}
        _ => {}
        _ if candidates.len() == 1 => (candidates[0], Vec::new(), Vec::new()),
        all
        all.dedup();
        all.sort();
        binders,
        check(&mut self.m, &mut cx, &sx, ty)
        columns += 1;
        columns,
        cons.iter()
        dims.iter()
        Err(failed) => {
        Err(format!(
        explicit,
        f = ran(m.app_value(f, value))?;
        fields.push(check(m, cx, r, Some(interval))?);
        fields.push(match written {
        flush(&mut word, &mut out);
        for ((f, info), term) in functions.into_iter().zip(members.iter()).zip(terms) {
        for (args, body) in &p.clauses {
        for (b, plicity) in &binders {
        for (clause, stated, binders, check) in std::mem::take(&mut self.m.questions) {
        for (clause, stated, binders, check) in std::mem::take(&mut self.m.questions) {
        for (k, z) in fields.iter().enumerate() {
        for (me, p) in block.iter().enumerate() {
        for (name, x) in params {
        for _ in 0..m.cons[con.0 as usize].dims.len() {
        for ch in line.chars() {
        for item in &inner {
        for item in items(text) {
        for line in lines {
        for name in std::mem::take(&mut self.in_the_module) {
        for p in &block {
        for text in texts {
        Fx::And(parts) => {
        Fx::Eq(r, s) => {
        Fx::Or(parts) => {
        Fx::Var(phi) => {
        holes.push(h);
        if !binders.is_empty() {
        if !holds {
        if !implicit {
        if !self.eat("[") {
        if !self.module.is_empty() {
        if code.trim().is_empty() {
        if done {
        if inner.iter().all(|item| stripped(item).starts_with("data ")) {
        if k == self.at + 1 || self.toks.get(k).map(String::as_str) != Some(":") {
        if let Some(Node::Ext { dims, family, .. }) = ty.map(|ty| m.node(ty).clone()) {
        if let Some(p) = pending {
        if let Some(x) = self.outers.get(name) {
        if let Sx::App(head, ts) = arg
        if open && let Some(actual) = ran(m.type_of_neutral(value))? {
        if p.clauses.is_empty() {
        if plain {
        if plain.len() != params.len() + indices.len() {
        if self.eat("(") {
        if self.eat("[") {
        if self.eat("×") {
        if self.eat("λ") {
        if self.eat("→") {
        if self.eat("→") {
        if self.eat(tok) {
        if self.toks.get(self.at + 1).map(String::as_str) == Some("=") {
        if starts {
        indices,
        k += 1;
        left -= usize::from(!unwritten);
        let (close, plicity) = match self.peek() {
        let (dom, var, cod) = binder_parts(m, Some(ty)).ok_or("applied to too much")?;
        let (h, h_value) = m.generic("?", dom);
        let (head, args) = match sx {
        let (head, args) = match sx {
        let (mut found, mut next) = (Vec::new(), 0);
        let (mut functions, mut next) = (Vec::new(), (0, 0));
        let (mut lhs, mut body): (String, &Term) = (p.name.clone(), &term);
        let (name, fields, implicit) = {
        let (params, indices) = {
        let (pattern, body) = cases
        let (value, ty) = (m.var_value(*h), m.vars[h.0 as usize].ty);
        let (value, ty) = (ran(m.subst(value, &solved))?, ran(m.subst(ty, &solved))?);
        let (values, ty, rest) = spine(m, cx, global.ty, &global.binders, None, args, expected)?;
        let (x, value) = self.m.outer(name, ty);
        let (y, y_value) = m.generic("y", ty);
        let args = if let Sx::App(_, args) = pattern {
        let at = braced.iter().position(named).or_else(|| {
        let at = self.m.span(&p.name);
        let at: Vec<Val> = values.iter().map(|v| v.value).collect();
        let base = m.params_of_data(sort, &ps);
        let binder_names: Vec<String> = members[me].binders.iter().map(|b| b.0.clone()).collect();
        let binders = leading_binders(&p.ty);
        let binders = leading_binders(ty);
        let callee = &leaf.members[text.of.0 as usize];
        let code = line.split("--").next().unwrap_or("");
        let compile = self
        let DataHead { name, sort, locals } = head;
        let dimensions = explicit_dimensions(&p.ty);
        let dom = ran(m.subst(m.vars[holes[j].0 as usize].ty, &solved))?;
        let done = match columns {
        let echoed = self.echo.len();
        let explicit = binders.iter().filter(|b| b.1 == Plicity::Explicit);
        let f = (m.opaque.get(text.of.0 as usize)).ok_or("no opaque variable for the function")?;
        let f = app_along(m, global.value, global.ty, &values)?;
        let f = check(m, cx, head, None)?;
        let f = f.1;
        let f = ran(m.prim_value(prim, s, Vec::new()))?;
        let f = Rc::new(self.function(&p, 0, &members, &mut (0, 0), serve)?);
        let first = self.application()?;
        let first = self.next()?;
        let first = self.restricted(first)?;
        let flush = |word: &mut String, out: &mut Vec<String>| {
        let head = self.atom()?;
        let head = self.data_head(head)?;
        let heads = |p: &Sx| match p {
        let holds = ran(self.m.conv(ps[1], is[0], ps[0]))?;
        let implicit = binders.get(j).map(|b| b.1) == Some(Plicity::Implicit);
        let indent = code.len() - code.trim_start().len();
        let indent = |l: &str| l.len() - l.trim_start().len();
        let info = &m.cons[con.0 as usize];
        let inner = items(&text);
        let is = along(m, cx, &indices, &base, &plain[params.len()..])?;
        let j = out.len();
        let k = self.vars.iter().position(|v| v == name).unwrap_or_else(|| {
        let kind = parser.term()?;
        let leaf = cx
        let level = args
        let line = line.split("--").next().unwrap_or("");
        let locals: Vec<_> = cx.locals[..params.len()].to_vec();
        let member_names: Vec<String> = members.iter().map(|m| m.name.clone()).collect();
        let MemberInfo { ty, explicit, .. } = members[me];
        let members: Rc<[MemberInfo]> = members.into();
        let members: Rc<[MemberInfo]> = vec![member_info(&p, ty)].into();
        let method = if binders.is_empty() {
        let mut admitted = Vec::new();
        let mut all: Vec<String> = (names.sorts.keys().chain(names.cons.keys()))
        let mut args = Vec::new();
        let mut binders = Vec::new();
        let mut binders = Vec::new();
        let mut block: Vec<Pending> = Vec::new();
        let mut clauses = Vec::new();
        let mut cx = Cx {
        let mut cx = Cx {
        let mut cx = Cx {
        let mut cx = Cx {
        let mut end = &kind;
        let mut indices = Vec::new();
        let mut k = self.at + 1;
        let mut m = Model::new();
        let mut members = Vec::new();
        let mut module_at: Option<usize> = None;
        let mut names = Names::default();
        let mut params = Vec::new();
        let mut parser = Parser::new(head);
        let mut parts = vec![self.conjunction()?];
        let mut parts = vec![self.face_atom()?];
        let mut pending: Option<Pending> = None;
        let mut rows = Vec::new();
        let mut sx = match tok.as_str() {
        let mut texts: Vec<String> = Vec::new();
        let mut word = String::new();
        let mut written = args.iter().filter(|a| !a.0).map(|a| &a.1);
        let name = parser.next()?;
        let named = |a: &&Sx| matches!(a, Sx::NamedArg(n, _) if *n == binders[j].0);
        let names = &self.names;
        let names = Rc::new(self.names.clone());
        let names = self.toks[self.at + 1..k].to_vec();
        let no_args = Vec::new();
        let no_args = Vec::new();
        let no_args = Vec::new();
        let Node::Data(prelude::ID, ps, is) = self.m.node(ty).clone() else {
        let opaque = self.m.outer(&p.name, ty);
        let opaque: Vec<(VarId, Val)> = (members.iter())
        let open = m.mentions(dom, &holes);
        let pad = " ".repeat(p.indent);
        let params = std::mem::take(&mut self.module);
        let parts = pi_parts(m, ty);
        let plain = p.clauses.len() == 1
        let prim = match derived {
        let ps = along(m, cx, &params, &[], &plain[..params.len()])?;
        let r = r.ok_or_else(|| format!("a dimension of `{name}` that is not written"))?;
        let sigma = Sx::Sigma(fields);
        let sigma: Vec<(VarId, Val)> = opaque.iter().map(|f| f.0).zip(admitted).collect();
        let Some(arg) = arg.filter(|a| !matches!(a, Sx::Blank)) else {
        let sort = *sort;
        let sort = self.m.declare_data(&name, *level, params, indices);
        let start = self.at;
        let starts = base.is_none_or(|b| indent <= b);
        let stripped = |item: &Vec<&str>| {
        let sx = Parser::new(text).term()?;
        let Sx::Type(level) = end else {
        let t = self.term()?;
        let term = compile(&mut self.m, &f)?;
        let terms = compile(&mut self.m, &functions)?;
        let text = leaf
        let text = lines.join("\n");
        let tok = self
        let tok = self.next()?;
        let ty = check(&mut self.m, &mut cx, &p.ty, None)?;
        let ty = check(&mut self.m, &mut cx, ty, None)?;
        let ty = if ps.is_empty() && !m.data[sort.0 as usize].params.is_empty() {
        let ty = ran(m.entry_type(&tele, &base, &ys))?;
        let ty = ran(m.entry_type(tele, base, &values))?;
        let ty = ran(m.method_type_value(&node, con))?;
        let ty = ran(m.type_of_neutral(f))?;
        let ty = self.term()?;
        let unwritten = matches!(
        let value = app_along(m, f, head_ty, &at)?;
        let value = check(m, cx, arg, (!open).then_some(dom))?;
        let value = check(m, cx, written[k], parts.map(|p| p.0))?;
        let value = ran(self.m.eval_term(&term))?;
        let values: Vec<Val> = values.iter().map(|v| v.value).collect();
        let variables: Vec<&String> = p.clauses[0]
        let yes = self.peek() == Some(tok);
        level: 0,
        loop {
        loop {
        match head {
        match m.node(ty).clone() {
        match self.m.node(self.value(name)?) {
        me: usize,
        members: &Rc<[MemberInfo]>,
        methods: Vec::new(),
        motive,
        name: p.name.clone(),
        names.cons.insert("refl".to_owned(), vec![prelude::REFL]);
        names.sorts.insert("Id".to_owned(), prelude::ID);
        next: &mut (u32, u32),
        node.methods.push(check(m, cx, &method, Some(ty))?);
        Node::Ext {
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        Node::Pi { dom, var, cod } => Some((dom, var, cod)),
        None => matches!(m.node(value), Node::InS(_)),
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(DataHead { name, sort, locals })
        Ok(first)
        Ok(Function {
        Ok(holds)
        Ok(if args.is_empty() {
        Ok(if parts.len() == 1 {
        Ok(if parts.len() == 1 {
        Ok(if self.eat("=") {
        Ok(match head {
        Ok(sigma)
        Ok(Some(
        Ok(sx)
        Ok(Sx::Restricted(Box::new(ty), rows, false))
        Ok(t)
        Ok(term) => term,
        Ok(tok)
        Ok(x)
        other => other.clone(),
        out.extend(binders.iter().map(|(n, p, _)| (n.clone(), *p)));
        out.extend(explicit.map(|b| is_the_interval(&b.2)));
        out.push(at.map(|k| match braced.remove(k) {
        p: &Pending,
        Parser {
        parser.expect(":")?;
        parser.expect("data")?;
        Pat::Blank { at, .. } => *pat = Pat::Dimension { name: None, at },
        Pat::Variable { name, at } => {
        PatVar(k as u32)
        prelude::declare_id(&mut m);
        Program {
        ps,
        read_off(m, ty, expected, &mut solved);
        return apply_to(m, cx, f, None, args);
        return apply_to(m, cx, f, Some(ty), &rest);
        return apply_to(m, cx, f, ty, args);
        return apply_to(m, cx, value, Some(ty), &rest);
        return apply_to(m, cx, value, ty, args);
        return constructor(m, cx, name, candidates, args, expected);
        return Err("an argument that is not written, and that nothing here decides".to_owned());
        return Err("the scrutinee of an `elim … as` is a neutral at a data type".to_owned());
        return Err(format!("`{name}` is applied to too much"));
        return Ok(m.data_value(sort, ps, is));
        scrutinee: x,
        self.at += 1;
        self.at += usize::from(yes);
        self.at = k + 1;
        self.close_the_module();
        self.constructors(&head, lines)
        self.define(p.name, Global { value, ty, binders });
        self.echo
        self.echo.push_str(&p.lines);
        self.echo.truncate(echoed);
        self.expect("}")?;
        self.expect(close)?;
        self.functions.push((p.name.clone(), f.clone()));
        self.m.bodies.clear();
        self.m.bodies.clear();
        self.m.opaque = opaque.clone();
        self.m.opaque = vec![opaque];
        self.m.questions.clear();
        self.m.questions.clear();
        self.names
        self.names.globals.insert(name, global);
        self.names.sorts.insert(name.clone(), sort);
        self.sigma_rest(&mut fields)?;
        self.toks.get(self.at).map(String::as_str)
        serve: &Serve,
        siblings: Vec::new(),
        solved.push((holes[j], value));
        solved.retain(|(x, _)| *x != holes[j]);
        Some(Node::Data(s, ps, is)) => {
        Some(Node::Sub { ty, .. }) => Some(*ty),
        Some(ty) => matches!(m.node(ty), Node::Sub { .. }),
        sort,
        Sx::App(head, args) => applied(m, cx, head, args, expected),
        Sx::App(head, args) => {
        Sx::App(head, args) if member(head).is_some() => {
        Sx::Blank => Err("a `_` in a term: the reader infers nothing".to_owned()),
        Sx::Call(id, args) => call(m, cx, *id, args, expected),
        Sx::Elim(_, None, _) => Err("a local `elim` with no motive".to_owned()),
        Sx::Elim(scrutinee, motive, cases) => {
        Sx::Elim(scrutinee, Some(motive), cases) => eliminator(m, cx, scrutinee, motive, cases),
        Sx::Lam(names, body) => {
        Sx::Lam(names, body) if !names.iter().any(|n| fs.contains(n)) => {
        Sx::Lam(names, body) if matches!(expected.map(|ty| m.node(ty)), Some(Node::Ext { .. })) => {
        Sx::Name(_) => applied(m, cx, sx, &[], expected),
        Sx::Name(_) if member(sx).is_some() => go(&Sx::App(Box::new(sx.clone()), Vec::new())),
        Sx::Name(n) => fs.iter().position(|f| f == n),
        Sx::Name(z) => Some((z, arg)),
        Sx::NamedArg(..) => Err("`{x = t}` where no constructor takes it".to_owned()),
        Sx::NamedArg(z, p) => Some((z, p)),
        Sx::Pi(binders, cod) => {
        Sx::Pi(binders, cod) => {
        Sx::Proj(of, k) => Sx::Proj(Box::new(go(of)), *k),
        Sx::Proj(of, k) => {
        Sx::Proofs(fx) => {
        Sx::Restricted(ty, rows, _) => {
        Sx::Sigma(fields) => Sx::Sigma(
        Sx::Sigma(fields) => {
        Sx::Tuple(parts) => Sx::Tuple(
        Sx::Tuple(parts) => {
        Sx::Type(l) => Ok(m.universe_value(*l)),
        ty = cod;
        ty = cod;
        ty = match parts {
        ty = ran(m.subst(cod, &[(var, h_value)]))?;
        ty,
        values.push(check(m, cx, arg, Some(ty))?);
        values.push(Typed {
        vars.push(y);
        while !self.eat("]") {
        while let Some((dom, var, cod)) = pi_parts(&self.m, Some(ty)) {
        while let Some(group) = parser.binder_group()? {
        while let Some(group) = self.binder_group()? {
        while let Some(k) = self
        while let Sx::Pi(binders, cod) = end {
        while self
        while self.eat("∧") {
        while self.eat("∨") {
        yes
        ys.push(y_value);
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
        } => {
        } else if let Some(item) = out.last_mut() {
        } else {
        } else {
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
        }));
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
    ")", "}", "]", ",", "|", "→", "↦", "=", ":", "×", ".", "as", "where", "∧", "∨",
    ) -> Ask<Result<Rc<Term>, Failed<M, ()>>>,
    ) -> Read<Function<M>> {
    );
    // 13.6: with the function opaque no call is served.
    // a hole for every binder; then what the expected type says of them
    // a solution can stand over another hole: twice through is enough for what is read here
    // the columns: the binders up to the last that the clauses' explicit patterns fill (3.8)
    // the motive's type: (ȳ : I) → X ps ȳ → Type
    // the written arguments, in order, each at its binder's type as far as that is decided
    // t̄ of a part `z t̄`
    /// `(x y : A) {z : B} → C`: each binder with its name, how it is written and its type.
    /// `(x y : A)` or `{x y : A}`, if that is what stands here.
    /// `[ φ ]`.
    /// `A [ φ ↦ u | … ]`: a cubical subtype; right under binders `(ī : 𝕀) →`, and in no brackets of its own, an
    /// `A × B`, `(x : A) × B x`: each field with its name, if it has one.
    /// `data X (p : A) … : I → … → Type ℓ where`, and a line for each constructor.
    /// `elim e as P [ c x (y → h) ↦ t | … ]`; the motive is missing at the forms that are not read.
    /// `me` is its place among `members`: 0 of one, at a lone function. `next` numbers the calls and the
    /// `mod _ (x : A) … where` is given as it stood INSIDE the module, over the module's binders as
    /// `mutual`, and what is indented under it: data types (one signature), or functions (one block,
    /// `r = s`.
    /// `{x = p}` in a pattern or among a call's arguments.
    /// `φ ∨ ψ`, `φ ∧ ψ`, `(φ)`, `r = s`, a cofibration variable.
    /// A call of the function that is being defined, once [`mark_calls`] has numbered it.
    /// A call's text at a place, as far as 11.1 reads it.
    /// A cofibration variable.
    /// A file's end closes its `mod _ (x : A) … where`: from outside, what was defined in it is a
    /// A model in which `Id` alone is declared.
    /// A signature with its clauses: a variable of Γ (no clause), a definition or a statement (one
    /// A term, read in the scope of what has been declared; `ty` is its type, if it is wanted.
    /// A variable of Γ, by its name: for [`Model::instance`].
    /// After a `{`: `x = t }` or `t }`.
    /// After the first field and its `×`: the × type; and, since × binds tighter than →, the function
    /// An application: the head, and each argument with whether it stands in braces.
    /// between two files.
    /// clause, of variables alone, that does not call itself), or a function by clauses.
    /// clauses of each function that was compiled are replaced by one line, `f = ` its emitted term**
    /// clauses through the whole block, so that a body is found by its clause's number alone.
    /// definitions. An emitted term can name what its clauses did not: the constructor of a case that
    /// Every function by clauses that was read, by its name, in order.
    /// Every name that has been declared so far, but `Id` and `refl`: data types, constructors,
    /// Every statement that was read (a definition `s : … → Id T a b` with `s … = refl`), with whether
    /// extension type's family with its boundary. The last part says whether it stands in brackets.
    /// For each candidate, the position of its implicit field of that name.
    /// function of the module's binders (`tl A R rc m …`), and their names are out of scope. They stay
    /// handed to [`Program::compile_block`]).
    /// How a `mutual` block of functions is compiled: a test that reads one sets it.
    /// How far the signature is indented, and the clauses' own lines: for [`Program::echo`].
    /// How many explicit patterns its clauses write, and how many columns that makes (3.8).
    /// in surface text ([`Model::antt`]): what antt's kernel can be asked to judge. A test empties it
    /// in what follows; its bodies' calls go to `serve`.
    /// is refuted, say.
    /// Its parameters, in scope in its constructors' types.
    /// its two sides convert at open arguments.
    /// name is a function of those binders.
    /// number, with whether it holds of the compiled function.
    /// Reads a text. A function by clauses goes to `compile`, and its term's value stands for its name
    /// The binders of the file's `mod _ … where`, and what has been defined under it.
    /// The binders of the modules that are closed, and what was defined in them, as it stood inside.
    /// The crate's own text of a function by clauses, with a body for each clause in the model.
    /// The line `data X (p : A) … : I → … → Type ℓ where`: X is declared, with no constructor yet.
    /// The model.
    /// The names declared so far.
    /// The text that was read, line for line (less its comments and blank lines), but that **the
    /// The two sides of the last statement that did not hold.
    /// The type of what a name stands for, as [`Program::value`] gives it: inside its module.
    /// The value that a name stands for: a variable of Γ, or a definition. What was defined under a
    /// type from it if an arrow follows.
    /// variables of Γ, and [`Program::outer`] still finds them.
    /// variables of Γ, so that [`Model::instance`] can put values for them (Law 2); to later text the
    /// What follows a `×`: the later fields, flat (`A × B × C` is one record of three fields).
    /// What follows a type: `[ φ ↦ u | … ]`, if that stands here.
    /// Where [`Model::states`] is set: every clause's question (13.7), by its function's name and its clause's number,
    /// Where [`Model::tests_leaves`] is set: 20.7's test of every clause at its leaf, by its function's name and its clause's
    /// Whether a statement's two sides convert, at variables of Γ for its binders.
    /// with whether it holds of the compiled function, and how many binders its Λ has.
    And(Vec<Fx>),
    answer.map_err(|_| "a judgment stopped".to_owned())
    App(Box<Sx>, Vec<(bool, Sx)>),
    apply_to(m, cx, value, Some(ty), &rest)
    args: &'a [(bool, Sx)],
    args: &[&Sx],
    args: &[(bool, Sx)],
    args: &[(bool, Sx)],
    args: &[(bool, Sx)],
    args: &[(bool, Sx)],
    args: &[(bool, Sx)],
    at: usize,
    base: &[(VarId, Val)],
    binders.extend(
    binders: &[(String, Plicity)],
    binders: &[(String, Plicity)],
    binders: Vec<(String, Plicity)>,
    binders: Vec<(String, Plicity)>,
    Blank,
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Named, Pat, PatVar,
    braced && matches!(sx, Sx::Name(n) if n.parse::<u8>().is_ok())
    Call(u32, Vec<(bool, Sx)>),
    calls: &'a [Call<M>],
    candidates: &[ConId],
    cases: &[(Sx, Sx)],
    clauses: Vec<(Vec<(bool, Sx)>, Sx)>,
    columns: Option<usize>,
    columns: Option<usize>,
    columns: usize,
    cons: HashMap<String, Vec<ConId>>,
    cx: &mut Cx,
    cx: &mut Cx,
    cx: &mut Cx,
    cx: &mut Cx,
    cx: &mut Cx,
    cx: &mut Cx,
    cx: &mut Cx,
    dyn Fn(
    Elim(Box<Sx>, Option<Box<Sx>>, Vec<(Sx, Sx)>),
    Eq(String, String),
    Err(format!("`{name}` is not in scope"))
    expected: Option<Val>,
    expected: Option<Val>,
    expected: Option<Val>,
    expected: Option<Val>,
    explicit: usize,
    fn application(&mut self) -> Read<Sx> {
    fn atom(&mut self) -> Read<Sx> {
    fn binder_group(&mut self) -> Read<Option<Vec<(String, Plicity, Sx)>>> {
    fn braced(&mut self) -> Read<Sx> {
    fn call_arg(&self, sx: &Sx) -> CallArg<M> {
    fn close_the_module(&mut self) {
    fn conjunction(&mut self) -> Read<Fx> {
    fn constructors(&mut self, head: &DataHead, lines: &[&str]) -> Read<()> {
    fn data(&mut self, head: &str, lines: &[&str]) -> Read<()> {
    fn data_head(&mut self, head: &str) -> Read<DataHead> {
    fn declare_outer(&mut self, name: &str, ty: &Sx) -> Read<VarId> {
    fn define(&mut self, name: String, global: Global) {
    fn eat(&mut self, tok: &str) -> bool {
    fn expect(&mut self, tok: &str) -> Read<()> {
    fn face(&mut self) -> Read<Fx> {
    fn face_atom(&mut self) -> Read<Fx> {
    fn finish(&mut self, p: Pending, serve: &Serve, compile: Compile) -> Read<()> {
    fn function(
    fn holds(&mut self, mut ty: Val) -> Read<bool> {
    fn mutual(&mut self, lines: &[&str], serve: &Serve) -> Read<()> {
    fn new(text: &str) -> Parser {
    fn next(&mut self) -> Read<String> {
    fn pat(&mut self, sx: &Sx) -> Read<Pat<M>> {
    fn peek(&self) -> Option<&str> {
    fn positions(&self, cons: &[ConId], name: &str) -> Vec<Option<usize>> {
    fn restricted(&mut self, ty: Sx) -> Read<Sx> {
    fn sigma(&mut self, mut fields: Vec<(Option<String>, Sx)>) -> Read<Sx> {
    fn sigma_rest(&mut self, fields: &mut Vec<(Option<String>, Sx)>) -> Read<()> {
    fn term(&mut self) -> Read<Sx> {
    fn var(&mut self, name: &str) -> PatVar {
    for (_, arg) in args {
    for (j, arg) in written.iter().enumerate() {
    for (z, written) in tele.iter().zip(written) {
    for _ in &written {
    for _ in 0..tele.len() {
    for arg in args {
    for con in m.data[sort.0 as usize].cons.clone() {
    for h in &holes {
    for line in text.lines() {
    for line in text.lines() {
    for r in at {
    globals: HashMap<String, Global>,
    head: &Sx,
    head_ty: Val,
    id: u32,
    if !rest.is_empty() {
    if holes.iter().any(|h| !solved.iter().any(|(x, _)| x == h)) {
    if let (Some(expected), true) = (expected, rest.is_empty()) {
    if let Some(&sort) = cx.names.sorts.get(name) {
    if let Some((_, value, ty)) = cx.locals.iter().rev().find(|l| l.0 == *name).cloned() {
    if let Some((sort, derived)) = name.rsplit_once('.')
    if let Some(candidates) = cx.names.cons.get(name) {
    if let Some(global) = cx.names.globals.get(name).cloned() {
    if m.reading_opaque {
    in_the_module: Vec<String>,
    indent: usize,
    inside: HashMap<String, (Val, Val)>,
    Lam(Vec<String>, Box<Sx>),
    leaf: Option<AtALeaf<'a>>,
    let (con, ps, indices) = match at {
    let (head_ty, columns, binders) = {
    let (mut columns, mut left) = (0, explicit);
    let (mut holes, mut ty) = (Vec::new(), head_ty);
    let (mut vars, mut ys) = (Vec::new(), Vec::new());
    let (mut written, rest) = laid_out(&binders, Some(binders.len()), args)
    let (served, _) = m.aside(|m| (leaf.serve)(m, leaf.nodes, text, &values, &applied_to));
    let (sort, tele, implicit, target, dims) = {
    let (values, ty, rest) = spine(m, cx, head_ty, &binders, Some(columns), args, expected)?;
    let (written, rest) = laid_out(binders, columns, args)?;
    let at = expected.map(|ty| m.node(ty).clone());
    let at = m.data_value(sort, ps.clone(), ys);
    let at = written.split_off(tele.len());
    let at_a_subtype = match ran(m.type_of_neutral(value))? {
    let base = m.params_of_data(sort, &ps);
    let base = m.params_of_data(sort, &ps);
    let beneath = match expected.map(|ty| m.node(ty)) {
    let binders = leading_binders(&p.ty);
    let explicit = p.clauses[0].0.iter().filter(|a| !a.0).count();
    let interval = m.interval();
    let leaf = cx.leaf.as_ref().expect("asked above");
    let member = |head: &Sx| match head {
    let motive = check(m, cx, motive, Some(motive_ty))?;
    let motive_ty = vars
    let mut applied_to = Vec::new();
    let mut base = None; // the first line's own indentation
    let mut binders: Vec<(String, Plicity)> = tele
    let mut braced: Vec<&Sx> = args
    let mut explicit = args.iter().filter(|(b, _)| !b).map(|a| &a.1).peekable();
    let mut fields = Vec::new();
    let mut go = |sx: &Sx| mark_calls(sx, fs, found, next);
    let mut k = 0;
    let mut k = 0;
    let mut node = ElimNode {
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out: Vec<Vec<&str>> = Vec::new();
    let mut read = Vec::new();
    let mut solved: Vec<(VarId, Val)> = Vec::new();
    let mut values = Vec::new();
    let mut values = Vec::new();
    let plain: Vec<&Sx> = args
    let Some(Node::Data(sort, ps, indices)) = ty else {
    let Sx::Name(name) = head else {
    let tele = m.data[sort.0 as usize].indices.clone();
    let term = match ran(served)? {
    let text = leaf
    let ty = ran(m.subst(ty, &solved))?;
    let ty = ran(m.type_of_neutral(x))?.map(|ty| m.node(ty).clone());
    let universe = m.universe_value(0);
    let value = check_as_written(m, cx, sx, beneath.or(expected))?;
    let value = ran(m.eval_term(&term))?;
    let written: Vec<&Sx> = (args.iter().filter(|(b, a)| !is_a_level(*b, a)))
    let x = check(m, cx, scrutinee, None)?;
    lines: String,
    locals: Vec<(String, Val, Option<Val>)>,
    locals: Vec<(String, Val, Option<Val>)>,
    loop {
    m: &'a mut Model,
    m: &mut Model,
    m: &mut Model,
    m: &mut Model,
    m: &mut Model,
    m: &mut Model,
    m: &mut Model,
    m: &mut Model,
    match (m.node(declared), m.node(value)) {
    match *m.node(ty?) {
    match *pat {
    match arg {
    match m.node(ty?).clone() {
    match name.as_str() {
    match sx {
    match sx {
    matches!(sx, Sx::Name(n) if n == "𝕀")
    MemberInfo {
    members: &'a [MemberInfo],
    module: Vec<(String, VarId)>,
    motive: &Sx,
    mut f: Val,
    mut ty: Option<Val>,
    Name(String),
    name: &str,
    name: String,
    name: String,
    name: String,
    NamedArg(String, Box<Sx>),
    names: &'a Names,
    names: &'a Names,
    nodes: &'a Nodes<M>,
    Ok((out, explicit.map(|a| (false, a.clone())).collect()))
    Ok((values, ran(m.subst(ty, &solved))?, rest))
    Ok(f)
    Ok(f)
    Ok(m.con_value(con, fields))
    Ok(match (beneath.is_some(), at_a_subtype) {
    Ok(match fx {
    Ok(values)
    Or(Vec<Fx>),
    out
    out
    out
    out
    outers: HashMap<String, VarId>,
    Pi(Vec<(String, Plicity, Sx)>, Box<Sx>),
    Plicity,
    Proj(Box<Sx>, usize),
    Proofs(Fx),
    pub compile_block: Option<CompileBlock>,
    pub confirmed: Vec<(String, u32, bool, usize)>,
    pub differed: Option<(Val, Val)>,
    pub echo: String,
    pub fn declared_names(&self) -> Vec<String> {
    pub fn new() -> Program {
    pub fn outer(&self, name: &str) -> Option<VarId> {
    pub fn read(&mut self, text: &str, serve: &Serve, compile: Compile) -> Read<()> {
    pub fn term(&mut self, text: &str, ty: Option<Val>) -> Read<Val> {
    pub fn ty(&self, name: &str) -> Option<Val> {
    pub fn value(&self, name: &str) -> Option<Val> {
    pub functions: Vec<(String, Rc<Function<M>>)>,
    pub leaves: Vec<(String, u32, bool)>,
    pub m: Model,
    pub names: Names,
    pub statements: Vec<(String, bool)>,
    ran(m.elim_value(node))
    Restricted(Box<Sx>, Vec<(Fx, Sx)>, bool),
    scrutinee: &Sx,
    serve: &'a Serve,
    Sigma(Vec<(Option<String>, Sx)>),
    solved.retain(|(x, _)| holes.contains(x));
    sort: SortId,
    sorts: HashMap<String, SortId>,
    target
    tele: &[VarId],
    toks: Vec<String>,
    Tuple(Vec<Sx>),
    ty: Sx,
    ty: Val,
    ty: Val,
    Type(u8),
    value: Val,
    Var(String),
    vars.push(m.generic("x'", at).0);
    vars: Vec<String>,
    while k < values.len() {
    while k < written.len() {
    while left > 0 {
    while let Sx::Pi(binders, cod) = ty {
    while let Sx::Pi(binders, cod) = ty {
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
    })
    })
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Default)]
) -> Read<(Vec<Option<&'a Sx>>, Vec<(bool, Sx)>)> {
) -> Read<(Vec<Typed<Val>>, Val, Vec<(bool, Sx)>)> {
) -> Read<Val> {
) -> Read<Val> {
) -> Read<Val> {
) -> Read<Val> {
) -> Read<Val> {
) -> Read<Vec<Val>> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// A text, item by item
// Copyright 2026 Anthropic PBC
// From the tree to the model's values
// Left-hand sides and calls, as the crate's own text
// SPDX-License-Identifier: Apache-2.0
// The text as a tree
//!
//!
//!
//! **Of the cubical forms it reads:** `𝕀`, `0`, `1`, `𝔽`; a face (`i = 0`, `i = j`, a cofibration variable, `∧`, `∨`,
//! `harness/terms/fx`: `data … where` with its constructors; `mod _ (x : A) … where`, whose binders
//! `p i j`; a path constructor `c : … (i : 𝕀) → X [ φ ↦ u | … ]`, applied, as a pattern and as a case; a cubical
//! a `where` block, a `let` and a local `elim` with no motive are each an error that says so, and a test skips
//! A reader of a small part of antt's surface text, for tests: declarations, signatures, clauses and
//! any other is handed, as a [`Function`], to the compiler that the test gives. A definition whose
//! become variables of Γ; a signature `f : T` followed by its clauses. `pub`, `abbrev` and `use` lines
//! brackets); `[ φ ] → T`; an extension type `(i j : 𝕀) → A [ φ ↦ u | … ]`, its `λ i j. t` and its application
//! It is no elaborator. It infers nothing: an implicit argument that is not written, a `_` in a term,
//! It reads the form of the specification's run texts and of the fixtures under
//! say nothing here. A definition whose one clause has variables alone is read as a λ (so a term
//! statements in; the model's tables, a [`Function`] with its bodies, and definitions out.
//! subtype `A [ φ ↦ u | … ]`, whose elements go in and out unwritten.
//! such a text.
//! type ends in an `Id` and whose body is `refl` is a *statement*, and is held by conversion.
//! written by hand, with `elim x as P [ … ]`, J, J' and the derived definitions, is read to a value);
/// (No boundary is checked: the reader is no elaborator.)
/// `A [ φ ↦ u ]` where an `A` is wanted is taken out of the subtype, and an `A` where the subtype is wanted is put in.
/// `elim e as P [ c x (y → h) ↦ t | … ]`: the kernel's eliminator (12.1), a flat case for each
/// `f` at values, along its type: an extension type takes all its dimensions at once.
/// `mutual` block.
/// `{z}` or `{z = p}`: the name, and the pattern.
/// A call of the function that is being defined, in a body: its arguments are read to values along
/// A call that was found: its number, which member of the block it calls, and its arguments.
/// A constructor applied. Its name is resolved by the expected type, where there is one. An implicit
/// A data type whose head has been read.
/// A face as it is written.
/// A left-hand side being read: the clause's variables, in the order in which they are met.
/// A model with what has been read into it.
/// A name or a blank, where scope checking has bound it as a dimension.
/// A name that stands for a value: a variable of Γ, or a definition.
/// A signature with the clauses that follow it.
/// A term as it is written.
/// A term at the type that is expected. **What the surface text does not write is put in here:** an element of
/// and what is left. (What is left of an extension type of several dimensions is that type over the rest of
/// belongs to it. What follows a `mod _ … where` is indented once, and is read as if it were not.
/// binders are filled; with none, as many as the explicit arguments reach. What is left over is
/// constructor.
/// field that is not written is read off the expected type's indices, if it stands there outright.
/// First-order matching of a declared target against an index's value: what an implicit field that
/// given back.
/// How a test compiles a `mutual` block of functions: [`crate::tree::compile_block`].
/// How a test compiles a function by clauses: [`crate::tree::compile`], or a stand-in for it.
/// How a test serves a call: [`crate::rec::serve`], or a stand-in for it. The last argument is t̄, the
/// is not written must be, where the expected type says it outright.
/// left to right.
/// Numbers the calls of the block's members (of `f`, at a lone function) in a body, outermost first,
/// Of the leading binders for which a clause writes an explicit pattern: whether each is written `(i : 𝕀)`.
/// read off by first-order matching, from the expected type against the head's result type, or from
/// reader works out for itself:** an argument that is not written (an implicit left out, a `_`) is
/// that the text writes there, or nothing (an implicit that is left out). `columns` says how many
/// the declared type, and the test's [`Serve`] is run aside, as on an instance of its own (19.8).
/// The lines of a text, gathered into items: a line that is indented more than the item's first
/// The names that a text has declared so far.
/// the result's type, and the arguments that are left over.
/// the type of a later argument against its binder's. It gives back the values with their types,
/// them: no type of antt's, and good enough to walk a spine along.)
/// Values along a declared telescope.
/// Values for arguments, along the head's type as far as it is known. Nothing is implicit here.
/// Values for the arguments of a head whose type and binders are known. **The one thing that the
/// values that a part `z t̄` of an infinitary field is applied to.
/// What a body is read in: the leaf's handle, and the function's calls.
/// What a call needs to know of the function that it calls: the function itself, or a member of its
/// What a signature and its clauses say of a function, for whoever calls it.
/// What a type binds first, an extension type's first dimension among it: the binder's type, its variable,
/// What stands at each binder of a head whose binders are known by name and plicity: the argument
/// What the reader gives back: what it was to read, or why it could not.
>;
];
const CLOSERS: [&str; 15] = [
enum Fx {
enum Sx {
fn along(
fn app_along(m: &mut Model, mut f: Val, mut ty: Val, values: &[Val]) -> Read<Val> {
fn applied(
fn apply_to(
fn as_a_dimension(pat: &mut Pat<M>) {
fn binder_parts(m: &mut Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
fn call(
fn check(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
fn check_as_written(m: &mut Model, cx: &mut Cx, sx: &Sx, expected: Option<Val>) -> Read<Val> {
fn constructor(
fn eliminator(
fn explicit_dimensions(mut ty: &Sx) -> Vec<bool> {
fn face(m: &mut Model, cx: &mut Cx, fx: &Fx) -> Read<Face> {
fn is_a_level(braced: bool, sx: &Sx) -> bool {
fn is_the_interval(sx: &Sx) -> bool {
fn items(text: &str) -> Vec<Vec<&str>> {
fn laid_out<'a>(
fn leading_binders(mut ty: &Sx) -> Vec<(String, Plicity)> {
fn mark_calls(sx: &Sx, fs: &[String], found: &mut Vec<Found>, next: &mut u32) -> Sx {
fn member_info(p: &Pending, ty: Val) -> MemberInfo {
fn named_arg(arg: &Sx) -> Option<(&String, &Sx)> {
fn pi_parts(m: &Model, ty: Option<Val>) -> Option<(Val, VarId, Val)> {
fn ran<R>(answer: Ask<R>) -> Read<R> {
fn read_off(m: &Model, declared: Val, value: Val, found: &mut Vec<(VarId, Val)>) {
fn spine(
fn tokens(text: &str) -> Vec<String> {
impl Lhs<'_> {
impl Parser {
impl Program {
pub struct Names {
pub struct Program {
pub type Compile<'a> = &'a mut dyn FnMut(&mut Model, &Function<M>) -> Read<Rc<Term>>;
pub type CompileBlock = Rc<dyn Fn(&mut Model, &[Function<M>]) -> Read<Vec<Rc<Term>>>>;
pub type Read<R> = Result<R, String>;
pub type Serve = Rc<
struct AtALeaf<'a> {
struct Cx<'a> {
struct DataHead {
struct Global {
struct Lhs<'a> {
struct MemberInfo {
struct Parser {
struct Pending {
type Found = (u32, usize, Vec<(bool, Sx)>);
use crate::sem::{Ask, Check, JForm, Leaf, Typed};
use crate::state::Nodes;
use crate::text::{
use crate::why::Failed;
use std::collections::HashMap;
use std::rc::Rc;
use super::{ConId, ElimNode, Face, M, Model, Node, Prim, SortId, Term, Val, VarId, prelude};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
