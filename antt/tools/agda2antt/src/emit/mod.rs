























































































































                                .filter(|f| em.fields.contains_key(&f.value))
                                .iter()
                                .map(|f| f.value.clone()),
                                imported_ctors.push((cn.local.clone(), c.clone()));
                                index: i,
                                record: q.clone(),
                            &d("After", &["(var 2)", "(var 1)"]),
                            &d("After", &[&suc("(var 1)"), "(var 0)"]),
                            &d("Both", &["(var 2)", "(var 1)"]),
                            &d("Both", &[&lsuc("(var 1)"), &suc("(var 0)")]),
                            &d("DotIndex", &["(var 2)", "(var 1)"]),
                            &d("DotIndex", &[&suc("(var 1)"), "(var 0)"]),
                            &d("Erased", &["(var 1)", &suc("(var 0)")]),
                            &d("Erased", &["(var 2)", "(var 1)"]),
                            &d("First", &["(var 2)", "(var 1)"]),
                            &d("First", &[&suc("(var 1)"), "(var 0)"]),
                            &d("Index", &["(var 2)", "(var 1)"]),
                            &d("Index", &[&suc("(var 1)"), "(var 0)"]),
                            &d("Inside", &["(var 1)", &suc("(var 0)")]),
                            &d("Inside", &["(var 2)", "(var 1)"]),
                            &d("Lev", &["(var 2)", "(var 1)"]),
                            &d("Lev", &[&lsuc("(var 1)"), "(var 0)"]),
                            &d("Quiet", &["(var 1)", &suc("(var 0)")]),
                            &d("Quiet", &["(var 2)", "(var 1)"]),
                            &d("Second", &["(var 1)", &suc("(var 0)")]),
                            &d("Second", &["(var 2)", "(var 1)"]),
                            &Rc::new(projected(f, *npars, a.clone())),
                            &sub.value,
                            .and_then(|fi| self.records.get(&fi.record))
                            .entry(n.local.clone())
                            .fields
                            .get(f)
                            .insert((path.to_string(), target.clone()));
                            .map(|r| r.npars)
                            .or_default()
                            .unwrap_or(0);
                            continue;
                            ctors.insert(c.clone(), (q.clone(), *pars));
                            em,
                            em.lib.entries.get(owner).map(|e| &e.defn)
                            emitted.insert(con.clone());
                            f.value.clone(),
                            FieldInfo {
                            fields
                            fields: fs.iter().map(|f| f.value.clone()).collect(),
                            if let Some(cn) = em.names.get(c) {
                            line.replacen(path, &library.path_of(names.path_to(m, module)), 1)
                            M::No
                            M::Yes
                            npars,
                            sigma,
                            Some(hargs.iter().cloned().map(Elim::App).collect())
                            || (fields.contains_key(&f.value) && !owns(q, &f.value))
                            }
                            },
                        "a name the converter has in scope there (a field of the record being declared, or a hypothesis it names)",
                        "viw",
                        && !em.records.contains_key(owner)
                        && let Some(Defn::Data { cons, .. }) =
                        && matches!(l.kind, cx::LocalKind::Term(_) | cx::LocalKind::Dim)
                        && member.text.starts_with(&format!("{}.", owner.text))
                        &d("ErasedCon", &["(var 1)"]),
                        &d("ErasedCon", &[&suc("(var 0)")]),
                        &level,
                        &level,
                        &level,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &nat,
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(
                        &pi(&d("Dot", &[&suc("(var 1)")]), &d("Dot", &["(var 2)"])),
                        &pi(&d("Field", &[&suc("(var 1)")]), &d("Field", &["(var 2)"])),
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
                        )?;
                        _ => None,
                        bind(
                        by_local
                        ctors.insert(con.clone(), (q.clone(), npars));
                        cur = Rc::new(t);
                        emitted.extend(
                        emitted.extend(cons.iter().filter(|c| em.ctors.contains_key(*c)).cloned())
                        fields.insert(
                        for c in cons {
                        fuel -= 1;
                        if !may_keep(q, &f.value)
                        if em.ctors.contains_key(con) {
                        if may_keep(q, c) && (!ctors.contains_key(c) || owns(q, c)) {
                        if q == q2 {
                        let npars = self
                        M::Yes => {}
                        name: "x".into(),
                        name: "y".into(),
                        None => line,
                        other => return other,
                        projected(f, npars, Rc::new(out))
                        q.clone(),
                        RecordInfo {
                        return None;
                        Some(m) => {
                        Some(Term::Var(x, on)) if on.is_empty() && *x == depth + pars - 1 - i)
                        Term::Def(h, hargs) if h == g => {
                        ty: v(0),
                        ty: v(0),
                        {
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        } else {
                        },
                    "(entry {} (type {ty}) (data {pars} {}) (fixity non unrelated))\n(entry {} (type {con}) (data-cons {} {}) (fixity non unrelated))\n",
                    "agda2antt: override {module}/{local}.antt cites {other}, which depends on {local}: Agda's order kept (if that is a citation rather than a bound name, it will fail in scope)"
                    "{} prints as '{local}' here, and so does {nearer}; antt would read the latter, and it has no qualified name for what is being declared. Rename one of them in the Agda source.",
                    && !em.qualify.borrow().contains(&target)
                    && !names.stands_in(n, module)
                    && !u_qualified
                    && (self.current_locals.borrow().contains(&n.local) || self.never_bare(q))
                    && by_unit.get(owner).is_some_and(|d| !d.overridden)
                    && let Some((_, lv)) = em.squash_of(&u)
                    && let Some((path, _)) = imported(&u)
                    && let Some((path, local)) = imported(&u)
                    && let Some(e) = em.lib.entries.get(&u)
                    && let Some(fe) = em.lib.entries.get(&u)
                    && visited.insert(u.clone())
                    &level,
                    &level,
                    &level,
                    &marked(
                    &marked("viw", &nat, &nat),
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &nat,
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(
                    &pi(&d("Same", &["(var 0)"]), &d("Same", &["(var 1)"])),
                    (&*lead, x, fields)
                    (p, Elim::App(a)) => match_pat(self, p, &a.value, &mut sigma, 0),
                    (Pattern::Proj(_), Elim::App(_)) | (_, Elim::Proj(_)) => M::No,
                    (Pattern::Proj(q), Elim::Proj(q2)) => {
                    (short.get(&**local).zip(names.get(q))).is_some_and(|(m, n)| *m != n.module);
                    )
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
                    *sigma.get_mut(*x)? = Some(a.clone());
                    .all(|m| !self.taken(&format!("{w}-{m}"), taboo, true))
                    .all(|q| out[at..at + len].iter().any(|(o, _)| o == q))
                    .any(|part| !part.is_empty() && own.contains(part));
                    .collect::<Vec<_>>()
                    .ctors
                    .ctors
                    .fields
                    .file_stem()
                    .filter(|p| !p.is_empty())
                    .filter_map(|c| em.names.get(c))
                    .find(|(k, _)| &*k.text == c)
                    .get(&members[0])
                    .get(&target)
                    .get(f)
                    .get(q)
                    .get(unit)
                    .is_some_and(|(owner, _)| !em.records.contains_key(owner))
                    .is_some_and(|fi| fi.record == *r && fi.index < *k),
                    .is_some_and(|n| dir.join(module).join(format!("{}.antt", n.local)).is_file())
                    .is_some_and(|n| dir.join(module).join(format!("{}.antt", n.local)).is_file())
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .join(", ")
                    .map(str::to_string),
                    .map(|n| n.local.clone()),
                    .map(|q| &*q.text)
                    .map(|s| s.to_string_lossy().into_owned())
                    .map(|u| u.local.clone())
                    .or_else(|| em.unfold_match_fuel(g, gargs, fuel - 1)) =>
                    .or_else(|| match &*recv.value {
                    .own_spine(g, &recv.value)
                    .split(HOLE)
                    .split(HOLE)
                    .unfold_once(g, gargs)
                    .unwrap_or_default();
                    .unwrap_or_else(|| panic!("no {c}"));
                    .unwrap_or_else(|| unit.text.to_string())
                    // a constructor: import its data type as well as its name
                    // a data constructor, and with it the others of its type: a catch-all clause
                    // is printed once for each of them (cover.rs), whatever the entry mentions
                    // term is not yet a redex (Agda leaves it neutral)
                    // the spine is a proper prefix of this left-hand side and matches so far: the
                    _ => break,
                    _ => s,
                    _ => {}
                    adj[i].push(j);
                    b.slot = sig::Slot::Explicit;
                    bare_ctors.insert(local);
                    bare_ctors.insert(lv.hub().into());
                    bare_ctors.insert(lv.spoke().into());
                    Binder {
                    Binder {
                    break;
                    collect_refs(e, em, &mut refs);
                    collect_refs(e, em, &mut refs);
                    collect_refs(fe, em, &mut refs);
                    con: mk.clone(),
                    con: mk.clone(),
                    con: mk.clone(),
                    cons: vec![tt.clone(), ff.clone()],
                    cons: vec![zero.clone(), suc.clone()],
                    cons: vec![zero.clone()],
                    continue;
                    continue;
                    continue;
                    cur = b.clone();
                    data == owner
                    data: nat.clone(),
                    Defn::Data { cons, .. } => {
                    Defn::Record { con, fields } => {
                    doms.push((a.clone(), x.clone()));
                    e.insert(lv.hub().into());
                    e.insert(lv.spoke().into());
                    Elim::App(a) => db::apply(&out, std::slice::from_ref(a)),
                    Elim::Proj(f) => {
                    erased: false,
                    false => s,
                    fields: vec![vis_q(&fst), vis_q(&snd), vis_q(&thd)],
                    fields: vec![vis_q(&fst), vis_q(&snd)],
                    fields: vec![vis_q(&fst), vis_q(&snd)],
                    for (f, sub) in rec.fields.iter().zip(ps) {
                    for (i, f) in fs.iter().enumerate() {
                    for c in cons {
                    had.principal = e.principal;
                    holes.push(why);
                    holes: Vec::new(),
                    if !names.behind_its_module(n) {
                    if *name == "ErasedCon" { "0" } else { "w" }
                    if let Some((owner, _)) = em.ctors.get(&target)
                    if may_keep(q, con) && (!ctors.contains_key(con) || owns(q, con)) {
                    if rec.fields.len() != ps.len() {
                    imports.entry(path).or_default().insert(local);
                    imports.entry(path).or_default().insert(local);
                    imports.entry(path).or_default();
                    info: a.info,
                    info: a.info,
                    l.name == *local
                    last.extend(spaced.then_some(' '));
                    last.push(' ');
                    last.truncate(last.trim_end_matches([',', ';']).len());
                    let (owner, npars) = em.ctors.get(c)?;
                    let (x, fields) = core.split_at(core.find(['.', ')']).unwrap_or(core.len()));
                    let _ = writeln!(text, "-- HOLE: {line}");
                    let e = imports.entry(path).or_default();
                    let npars = pi_arity(&e.ty);
                    let path = Import::read(&line).map_or("", |it| it.path());
                    let path = names.path_from(n, module);
                    let rec = em.records.get(owner)?;
                    let spaced = last.ends_with(';') || last.ends_with("!,");
                    M::No => continue 'clauses,
                    M::No => continue 'clauses,
                    M::Stuck => return None,
                    M::Stuck => return None,
                    M::Yes => {}
                    M::Yes => {}
                    M::Yes => {}
                    match library.module_at(path) {
                    match match_pat(em, &p.value, &a.value, sigma, fuel) {
                    matches!(args.get(i).map(|a| &*a.value),
                    matches!(e, Elim::App(a) if cover::arg_is_pat(self, &a.value, &p.value, d))
                    member.module_hash == owner.module_hash
                    n.local.clone()
                    name: "a".into(),
                    name: "b".into(),
                    name: "x".into(),
                    name: q.clone(),
                    named_modules.extend(names.named_module(path));
                    None
                    omega: true,
                    omega: true,
                    omega: true,
                    other => return other,
                    out[at + k] = (members[i].clone(), true);
                    overridden: true,
                    own.insert(n.local.clone());
                    pars: 0,
                    pars: 0,
                    pars: 0,
                    pat(Pattern::Proj(snd.clone())),
                    pat(Pattern::Proj(snd.clone())),
                    pat(Pattern::Proj(snd.clone())),
                    pat(Pattern::Proj(thd.clone())),
                    pat(Pattern::Proj(thd.clone())),
                    pat(Pattern::Var(0)),
                    pat(Pattern::Var(0)),
                    pat(Pattern::Var(0)),
                    pat(Pattern::Var(0)),
                    pat(Pattern::Var(1)),
                    pat(Pattern::Var(1)),
                    pat(Pattern::Var(1)),
                    pat(pcon(&suc, vec![pat(Pattern::Var(0))])),
                    pat(pcon(&tt, vec![])),
                    pat(pcon(&zero, vec![])),
                    paths: BTreeSet::from(["override"]),
                    pattern_vars: BTreeSet::new(),
                    q(&format!("{name}.c")),
                    q(&format!("{name}.c")),
                    q(name),
                    q(name),
                    q.text
                    qualify.insert(q.clone());
                    r.clone()
                    records.insert(
                    relevant: true,
                    relevant: true,
                    relevant: true,
                    return M::Stuck;
                    return M::Stuck;
                    return None;
                    return s;
                    return self.whole_path(module, local);
                    same_parameters(q, pars, b, depth + c.tel.len(), uniform);
                    self.entries.insert(q, e.clone());
                    self.order.push(q.clone());
                    self.qualified(self.names.path_from(n, from), &n.local)
                    skipped: None,
                    Some(
                    Some("a hidden argument, whose name is a label and cannot be changed")
                    Some(())
                    Some(())
                    Some((module, _)) if hidden(module) => self.whole_path(path, &n.local),
                    Some(t @ (Term::Pi(..) | Term::Def(..))) => {
                    term_refs(&ce.ty, out);
                    term_refs(&fe.ty, out);
                    text: block,
                    true => self.qualified(path, &n.local),
                    ty: v(0),
                    ty: v(0),
                    ty: v(0),
                    u.clone()
                    value: rec(&a.value, d),
                    value: rec(&a.value, d),
                    visibility: Visibility::Visible,
                    visibility: Visibility::Visible,
                    visibility: Visibility::Visible,
                    {
                    || code.starts_with(['-', '!'])
                    || em.is_face_function(q)
                    || em.is_interval_function(q)
                    || em.is_level_function(q)) =>
                    || module_clash
                    || own_part_clash
                    || part_clash
                    || support_clash
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })?;
                    },
                    },
                "(data 0 {} {})",
                "(entry [\"{name}\" {idx} 9] (type (sort (set (unknown)))) (axiom) (fixity non unrelated))\n"
                "(entry [\"{name}\" {idx} {file}] (type {set}) {defn} (fixity non unrelated))\n"
                "-".to_string()
                "-- (cubical-0.9, Agda 2.8.0). Do not edit by hand: regenerate (port/cubical/regen.sh). Only the",
                "-- declarations antt admits are kept here; the rest, and why, are the residue tables that",
                "-- regeneration writes into its work directory (tools/agda2antt/README.md).",
                "?".into()
                "After",
                "Agda.Builtin.Cubical.HCompU.Helpers.fill",
                "agda2antt: cycle kept as holes ({}): {why}",
                "agda2antt: nothing to do: {} recurses through a constructor field that is a function into the matched type, where antt matches by index equations; its clauses are printed as Agda has them ({} of them with such a call)",
                "agda2antt: STALE OVERRIDE overrides/{folder}/{}.antt — its signature line no longer matches the generated one; not applied\n  override:  {}\n  generated: {}",
                "Both",
                "Dot",
                "DotIndex",
                "Erased",
                "ErasedCon",
                "Field",
                "First",
                "Index",
                "inline"
                "Inside",
                "Lev",
                "pattern variables spelled like constructors in scope in this module, which antt will read as those constructors: {}",
                "Quiet",
                "Same",
                "Second",
                && !em.is_face_function(q)
                && !em.is_interval_function(q)
                && !em.is_level_function(q);
                && !matches!(&**t, Term::Def(g, _) if em.ctors.contains_key(g))
                && !q.text.contains(".generalizedField")
                && (q.text.contains(".extendedlambda")
                && let Some((owner, npars)) = em.ctors.get(c)
                && let Some(rec) = em.records.get(owner)
                && let Some(t2) = em
                && let Some(text) = read_override(&p)
                && let Term::Def(g, gargs) = &**t
                && local
                && qualified.contains(last(m)))
                && rec.fields.len() == ps.len() =>
                && spine[..p0].iter().zip(&cl.pats[..p0]).all(|(e, p)| {
                &adj,
                &in_module,
                &mut comps,
                &mut counter,
                &mut idx,
                &mut low,
                &mut on,
                &mut out,
                &mut stack,
                (Some((x, _)), Some(lead)) if !x.contains('.') => (lead, x, &core[x.len() + 1..]),
                (Some(Elim::Proj(f)), Some((r, k))) => self
                (ty.text.to_string(), *pars)
                )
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
                *slot = Some(t.clone());
                *uniform = (0..*uniform).find(|i| !own(*i)).unwrap_or(*uniform);
                .borrow()
                .bytes()
                .chars()
                .collect()
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .contains_key(*q)
                .fields
                .filter(|alias| qualified.contains(&**alias))
                .find(|(k, _)| &*k.text == c)
                .find(|(name, _)| *name == n.local)
                .fold(7u64, |h, b| (h * 31 + u64::from(b)) % 1_000_003);
                .get(name)
                .invented
                .is_some_and(|top_level| *top_level || !top_level_only)
                .iter()
                .iter()
                .iter()
                .join(" ")
                .join(", ")
                .map(|(_, (ty, pars))| (ty.text.to_string(), *pars))
                .map(|(_, given)| given.to_string())
                .map(|alias| format!("use {path} as {alias}")),
                .map(|a| Arg {
                .map(|q| &*q.text)
                .replace(" ,", ",")
                .rev()
                .take_while(|c| matches!(c, ')' | '}' | ','))
                .then(|| format!(".{}", em.field_local(q))),
                // (a constructor can also arrive as a Def — apply_def routes those to apply_con —
                // (a listed member that no type keeps, above, is emitted by nothing: a use of it
                // (a system inlined at its uses: its references are ours, as above)
                // (also the last argument of an application that is projected from, 'x).f')
                // (an override writes a module as other files do)
                // (before a dot antt looks among the members of an item of the module's name first)
                // (once per declaration, however often the name occurs)
                // a constructor term carries its type's parameters first; the pattern
                // a hub/spoke-rewritten type this declaration eliminates brings its two
                // a projection: import the record type (for R.f uses the type must be in scope)
                // a system inlined at its uses: its references are ours
                // an imported name spelled like one of this module's own, or like another
                // and a projection of a literal would not reduce in the output: leave it to the
                // for antt; 'self' and an IsOne proof are never written)
                // generated constructors, named by the truncation's level (trunc.rs)
                // import's, is used qualified
                // is then a hole, "not in the dump", like any name without a definition here)
                // literal arm)
                // name, or a local that is a term binder there (levels are another namespace
                // only the proper arguments
                // referred to qualified: make sure the module is imported at all
                // the override's own references were not collected: its import lines carry them
                // unit); fields import their record
                // what in the OUTPUT's term scope is spelled like it and is nearer: a reserved
                // what the import logic below will import for r: the name itself (ctor or
                0,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1341489570009264285
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                2,
                ],
                ],
                ],
                ],
                ],
                ],
                _ => break,
                _ => collect_refs(e, em, &mut refs),
                _ => false,
                _ => None,
                _ => {
                _ => {
                _ => {}
                adj[i].push(j);
                Arg {
                assoc: Assoc::Non,
                Binder {
                Binder {
                body: Some(k(1)),
                body: Some(k(2)),
                body: Some(k(3)),
                body: Some(v(0)),
                body: Some(v(0)),
                body: Some(v(0)),
                body: Some(v(0)),
                bool_.clone(),
                break;
                break;
                break;
                collisions.join(", ")
                comp.push(w);
                cons.iter()
                constructors.push(name.trim_start_matches("| ").trim());
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                decls.push(Decl {
                Defn::Axiom => "postulate",
                Defn::Data {
                Defn::Data {
                Defn::Data {
                Defn::Data { .. } => "data",
                Defn::Data { pars, cons } => {
                Defn::DataCons {
                Defn::DataCons { .. } => "constructor",
                Defn::Error => "function",
                Defn::Function(_) => "function",
                Defn::Function(_) => term_refs(&e.ty, &mut refs),
                Defn::Function(_) | Defn::Axiom | Defn::Data { .. } | Defn::Record { .. }
                Defn::Prim => "primitive",
                Defn::Record {
                Defn::Record {
                Defn::Record {
                Defn::Record { .. } => "record",
                Defn::Record { con, fields: fs } => {
                e.defn,
                em.cycle_reason.borrow_mut().insert(q.clone(), why.clone());
                em.holes.borrow_mut().clear();
                em.names
                em.names
                em.names
                em.refs.borrow_mut().clear();
                em.squash_of(owner).is_some_and(|(sq, _)| sq == **q)
                em.support.borrow_mut().clear();
                em.support2.borrow_mut().clear();
                emitted.insert(q.clone());
                entries.insert(e.name.clone(), e);
                eprintln!(
                extra_imports.extend(override_imports.into_iter().map(|line| {
                f.clone(),
                for (k, &i) in order.iter().enumerate() {
                for (p, a) in ps.iter().zip(&cargs[npars..]) {
                for line in h.lines() {
                format!(
                head = is_a_head(line).then_some(indent);
                if !em.emitted.contains(&r) {
                if !holes.contains(&why) {
                if !seen.insert(r.clone()) {
                if !self.names.stands_in(n, from)
                if (homes.len() > 1 && k > 0)
                if b.slot == sig::Slot::Implicit {
                if cargs.len() < npars + ps.len() {
                if code.starts_with([')', '}']) {
                if em
                if em.elim_on.borrow().contains(&u)
                if em.is_face_function(&u)
                if em.is_face_function(&u)
                if j != i && seen.insert(j) {
                if let Some((path, _)) = imported(&u) {
                if let Some((path, local)) = imported(&u) {
                if let Some(b) = &c.body {
                if let Some(ce) = em.entry(c) {
                if let Some(e) = em.lib.entries.get(&u) {
                if let Some(fe) = em.entry(&f.value) {
                if let Some(n) = em.names.get(&target)
                if let Some(n) = em.names.get(c) {
                if self.current_def.borrow().as_ref() != Some(&unit_of(self, q)) {
                if target != u
                if w == v {
                imports.entry(path).or_default().insert(local.clone());
                in_data = false;
                in_data = true;
                info: ArgInfo {
                info: ArgInfo {
                info: ArgInfo {
                last.push_str(first_case.unwrap_or(code));
                let (_, (ty, pars)) = em
                let (block, override_imports) = spliced_override(folder, &n.local, text);
                let _ = writeln!(text, "{line}");
                let deps: Vec<HashSet<QName>> = members.iter().map(printed_refs).collect();
                let first_case = code.strip_prefix("| ").filter(|_| last.ends_with(" [ "));
                let module_clash =
                let mut holes = self.holes.borrow_mut();
                let mut spine = self
                let n = names.get(q).filter(|n| !names.stands_in(n, module))?;
                let nearer = if cx.reserved.contains(local) {
                let npars = self.records.get(&fi.record).map(|r| r.npars).unwrap_or(0);
                let order = names_before_uses(len, &|i, j| deps[i].contains(&members[j]));
                let own = |i: usize| {
                let path = self.names.path_from(n, from);
                let proj = Rc::new(projected(f, *npars, t.clone()));
                let r = match (&p.value, e) {
                let recv = args.get(npars)?;
                let s = match s == n.local && hidden(&s) {
                let Some((_, npars)) = em.ctors.get(c).map(|(o, n)| (o, *n)) else {
                let Some(e) = spine.get(i) else {
                let Some(nearer) = nearer else {
                let stem = p
                let target = if em.fields.contains_key(&r) && !em.ctors.contains_key(&r) {
                let Term::Pi(_, _, b) = &**ty else { break };
                let u = unit_of(em, &r);
                let u = unit_of(em, &r);
                let w = stack.pop().unwrap();
                let why = format!(
                lines.push(line.to_string());
                low[v] = low[v].min(idx[w]);
                low[v] = low[v].min(low[w]);
                M::Yes
                M::Yes
                marked("vr0", &nat, &pi(&nat, set)),
                match &e.defn {
                match match_pat(em, &sub.value, &proj, sigma, fuel) {
                match match_pat(self, &p.value, &a.value, &mut sigma, fuel) {
                match r {
                match s.split_once('.') {
                members
                members
                members
                n.local
                n.local,
                n.local.clone()
                n.local.clone()
                nat.clone(),
                nat.clone(),
                None => {
                omega: true,
                omega: true,
                omega: true,
                on[w] = false;
                order.push(e.name.clone());
                ours.clone().unwrap_or_default()
                out = match e {
                out.push((names[w].clone(), cyclic));
                out.push(syntax::qname(q).map_err(|e| format!("dump line {}: {e}", lineno + 1))?);
                override_text.insert(stem, text);
                pass_tags.entry(unit).or_default().insert(tag);
                pats: vec![
                pats: vec![
                pats: vec![
                pats: vec![
                pats: vec![
                pats: vec![pat(Pattern::Var(0)), pat(Pattern::Proj(fst.clone()))],
                pats: vec![pat(Pattern::Var(0)), pat(Pattern::Proj(fst.clone()))],
                Pattern::Con(c, ps) => {
                Pattern::Var(x) => {
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(
                pi(&level, &pi(&nat, set)),
                pi(&level, &pi(&nat, set)),
                pi(&level, &pi(&nat, set)),
                pi(&marked("viw", &nat, &nat), &pi(&nat, set)),
                pi(&nat, &marked("viw", &nat, set)),
                pi(&nat, &pi(&level, set)),
                pi(&nat, &pi(&level, set)),
                pi(&nat, &pi(&nat, set)),
                pi(&nat, &pi(&nat, set)),
                pi(&nat, set),
                pi(&nat, set),
                pi(&nat, set),
                pi(&nat, set),
                plan.clauses.len()
                plan.parent.text,
                prec: None,
                q("A.B.N.one", 5, 8),
                q("A.B.N.T.two", 3, 9)
                r.clone()
                r.clone(),
                r.clone(),
                r.clone(),
                rec(b, d + 1),
                relevant: true,
                relevant: true,
                relevant: true,
                return None;
                return t.to_string();
                return true;
                set.clone(),
                set.clone(),
                set.clone(),
                short.entry(last(m)).or_insert(m);
                sig_line(generated, "f").as_deref(),
                sig_line(written, "f").as_deref(),
                Some((names.path_from(n, module).to_string(), n.local.clone()))
                Some(_) => {}
                Some(Defn::DataCons { data, .. }) if lib.entries.contains_key(data) => {
                Some(had) if had.principal == syntax::Principal::NotSaid => {
                Some(spine)
                spine.extend(args[npars + 1..].iter().cloned().map(Elim::App));
                spine.push(Elim::Proj(f.clone()));
                stack.extend(adj[v].iter().copied());
                strong(w, adj, idx, low, on, stack, counter, out, comps, names);
                tel: vec![
                tel: vec![b1("x"), b1("b")],
                tel: vec![b1("x"), b1("n")],
                tel: vec![b1("x")],
                tel: vec![b1("x")],
                tel: vec![b1("x")],
                tel: vec![Binder {
                Term::Def(g, args) if fuel > 0 => match self.unfold_once(g, args) {
                Term::Def(nat.clone(), vec![]),
                Term::Pi(a, x, b) => {
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                Term::Pi(vis(Rc::new(set.clone())), "A".into(), Rc::new(set.clone())),
                theirs.unwrap_or_else(|| "(no signature line found)".into()),
                ty = b;
                u.clone()
                units.insert(u);
                v,
                value: f.clone(),
                value: f.clone(),
                value: f.clone(),
                vec![hid(Rc::new(Term::Unknown)), vis(x.clone())],
                visibility: Visibility::Hidden,
                visibility: Visibility::Visible,
                visibility: Visibility::Visible,
                words.insert(t);
                x.clone(),
                zero.clone(),
                {
                {
                {
                {
                {
                {
                {
                {
                {
                || l.starts_with(&format!("data {local} "))
                || l.starts_with(&format!("{local} {{"))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if !last.ends_with('(') && !last.ends_with(".{")
                } else if cx.locals.iter().any(|l| {
                } else {
                } else {
                } else {
                })
                }) {
                }));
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
                }],
            !a.info.relevant || !a.info.omega || not_printed(&a.value) || not_printed(b)
            !name("Agda.Primitive.Cubical.I", 10880583612240331187).is("Agda.Primitive.Cubical.I")
            "(cubical-0.9, Agda 2.8.0). Do not edit by hand: regenerate (port/cubical/regen.sh). Only the declarations antt admits are kept here; the rest, and why, are the residue tables that regeneration writes into its work directory (tools/agda2antt/README.md).",
            "(sort (slit 0))",
            "-- OVERRIDE (hand-written: overrides/M.N/f.antt)\npub f : T\nf = a b"
            "A.B.N.one",
            "A.B.N.T",
            "abbrev mutual\n  pub f : (x : A) → B\n  f c = g c\n\n  pub g : (x : A) → B\n  g c = f c\n"
            "agda2antt: cycle kept as holes ({}): {why}",
            "f : (a : A) → B\nf = ?\n",
            "f : (a : A) → P (a , ?) → Q (? , a)\nf = ?\n",
            "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) x"
            "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) y"
            "f {ℓ} : (B : Type ℓ) → ◌≡◌ {ℓ} {A = ua e i} (g (h i) x) x"
            "f",
            "field"
            "g : isProp (◌≤?'◌ m n)"
            "g : isProp (◌≤?◌ m n)"
            "g : isProp (◌≤?◌ m n)",
            "g : isProp (◌≤?◌ m n)",
            "g-split'"
            "g-split'''"
            "M.N",
            "own'-"
            "own-split'"
            "P.T",
            "record-constructor"
            "self'-"
            "self'-"
            "self-"
            "self-"
            "stuck on a variable must not fall through"
            "U._.T",
            "use A.{a, b, c}
            "use A.{a}\nfrom B use b\n\npub f : T\nf = a b\n",
            "use M.{g}\n\nabbrev pub f : (x : A) → P (x, g x) → Q (h x, x)\nf = t\n"
            "{}{}{}",
            && !em.overrides.as_ref().is_some_and(|dir| {
            && !n.is_empty()
            && (i + 1 == bytes.len() || closes(bytes[i + 1]))
            && (i == 0 || opens(bytes[i - 1]))
            && em.names.stands_in(n, module)
            && let Some(e) = em.lib.entries.get(&u)
            && let Some(plan) = unlift::plan_infinitary(em, &members[0], &locals)
            && let Some(tags) = pass_tags.get(unit)
            && let Some(text) = override_text.get(&n.local)
            && members.iter().any(|q| {
            && n.local.contains(HOLE)
            &format!(
            &format!("(data 0 {} {})", q("U._.one", 5), q("P.T.two", 3)),
            &format!("(data 1 {} {})", q("P.T.one", 2), q("P.T.two", 3)),
            &format!("(data-cons {} w)", q("A.B.N.T", 4, 8)),
            &mut support2.iter().copied(),
            &thd,
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (&em.calls_passed_in, "calls-passed-in"),
            (&em.uncurried, "uncurried"),
            (&em.with_reordered, "with-reordered"),
            (clauses.iter()).any(|c| c.body.as_ref().is_some_and(|b| not_printed(b))) || any(args)
            (hash != q.module_hash).then_some((q, file))
            )
            )
            )
            )
            ) && !term::is_builtin(q)
            ))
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
            );
            );
            + &e("P.T.two", 3, &format!("(data-cons {} w)", q("P.T", 1)));
            .and_then(|q| em.names.get(q))
            .borrow_mut()
            .collect();
            .collect();
            .collect();
            .collect();
            .ctors
            .ctors
            .expect("the candidates do not run out");
            .expect("the candidates do not run out");
            .filter(|t| !t.is_empty())
            .filter(|x| bare_ctors.contains(*x) || PRIM_CONSTRUCTORS.contains(&x.as_str()))
            .find(|(_, (owner, _))| self.is_sigma(owner))
            .find(|c| !self.name_taken(c, taboo))
            .find(|q| q.is(c))
            .find(|w| {
            .find_map(|q| em.declined.get(q).cloned())
            .flat_map(|t| [t.hub(), t.spoke()])
            .fold(cur, |cod, (a, x)| Rc::new(Term::Pi(a, x, cod)));
            .get(&d.name)
            .get(*q)
            .get(c)
            .insert("g-split''".to_string());
            .into_iter()
            .is("Agda.Builtin.Cubical.HCompU.Helpers.fill")
            .is_some_and(|(owner, _)| em.records.contains_key(owner));
            .is_some_and(|(owner, _)| self.records.contains_key(owner)))
            .is_some_and(|rest| rest.starts_with('.'))
            .iter()
            .iter()
            .iter()
            .iter()
            .lib
            .map(|(c, _)| c.clone())
            .map(|(name, pars, ty, con, _)| {
            .map(|n| n.local.clone())
            .map(|x| x.as_str())
            .names
            .order
            .pattern_vars
            .rev()
            .split(|c: char| c.is_whitespace() || "(){}[],;@".contains(c))
            .then(|| format!("use {path}")),
            .unwrap_or_else(|| "these functions call each other, and the converter writes no mutual block of functions".into());
            .unwrap_or_else(|| d.name.text.to_string());
            // 'ordered_units' leaves these out)
            // (@0 m : N) (n : N), c : Erased m (s n) → Erased m n: an erased parameter
            // (a constructor of a type that is written qualified is itself written bare — refer
            // (a pattern λ's clauses are left as they are: their bodies live under their own
            // (a truncation's squash constructor is written under a '-- @generated' line of its
            // (an override replaces the whole declaration's text, that block with it)
            // (antt's records have no constructor: the row has no identifier)
            // (anything else for which no declaration was made: an override's '-- drops:' line
            // (f : .(x : N) → N) (n : N), c : Inside f (s n) → Inside f n: a mark inside a parameter's type
            // (m n : N), c : First (s m) n → First m n: the one after it goes with it
            // (m n : N), c : Second m (s n) → Second m n
            // (n : N) (ℓ : Level), c : After (s n) ℓ → After n ℓ: the level would go after the colon
            // (n : N) : .N → Set, c : (x : N) → DotIndex (s n) x → DotIndex n x: an irrelevant index, and
            // (n : N) : Level → Set, c : (ℓ : Level) → Index (s n) ℓ → Index n ℓ: a level as an index
            // (n : N), @0 c : ErasedCon (s n) → ErasedCon n: an erased constructor (marked below)
            // (n : N), c : (ℓ : Level) → Field (s n) → Field n: a level as a constructor's field
            // (n : N), c : .(x : N) → Dot (s n) → Dot n: an irrelevant field
            // (n : N), c : Same n → Same n
            // (refer already qualified it when it clashes with one of the module's own names)
            // (the constructor's type quantifies the parameters first)
            // (the other way round: an imported OPERATOR with a name part spelled like one of
            // (written where it is used, so that nothing is left out: Agda's name for a
            // (ℓ : Level) (n : N), c : Both (lsuc ℓ) (s n) → Both ℓ n: what stands at the level's place
            // (ℓ : Level) (n : N), c : Lev (lsuc ℓ) n → Lev ℓ n: a level alone makes no index
            // (ℓ : Level) (n : N), c : Quiet ℓ (s n) → Quiet ℓ n: a level that is the same is no bar
            // a named implicit argument's label '{A = …}' and a λ binder 'x.' are not uses
            // a projection from a binder is one term, written '(x).f' or 'x.f'
            // a token may carry leading '(' / '{' and trailing ')' / '}' / ',' punctuation
            // and fields)
            // below, and its type is not)
            // constructors are exported with their type; fields are used by projection syntax
            // interval-valued helper or a Level-valued function, of which antt has none:
            // keyed "Module.local" — the antt name antt's report and the residue use — not by
            // names it, or it is one of Agda's own generalization records, their constructors
            // nothing marked in the constructor's own binders
            // or drops for it)
            // own inside its data declaration's text, decl.rs: that block is what 'prune' keeps
            // pattern-matching λ, which may also be folded into a helper; a face function, an
            // qualified, so that antt reads the bare 'and' as the module's own name)
            // qualifies a name only for its own clash, or when one of this module's own names
            // shadows it, which the using-list printer filters — so it is imported by name
            // submodules ('Aux.u' is 'Aux-u') and for collision-suffixed locals ('sect₁')
            // telescopes; an own-redex there stays for the printer, as before this pass)
            // the Agda qualified name, whose last segment differs for names out of named
            // this module's own names, '◌and◌' beside a constructor 'and', is itself written
            // would be left out
            1,
            4,
            4,
            5,
            8,
            8,
            [
            ]
            ],
            _ => M::Stuck,
            _ => M::Stuck,
            _ => None,
            _ => None,
            _ => {
            a.extend(rest);
            a: &Rc<Term>,
            agda: q.text.to_string(),
            all(args, uniform);
            all(args, uniform);
            alpha_normal("f : (a : A) (b : B) → P (a, b) → Q {x = a}"),
            alpha_normal("f : (a : A) (b : B) → P (a, b)"),
            alpha_normal("f : (a : A) (b : B) → P (b, a)")
            alpha_normal("f : (x : A) (y : B) → P (x, y) → Q {x = x}")
            Arg {
            Arg {
            Arg {
            args.iter()
            args.iter().for_each(|a| term_refs(&a.value, out))
            args.iter().for_each(|a| term_refs(&a.value, out));
            args.iter().for_each(|a| term_refs(&a.value, out));
            assert_eq!(em.uniform_pars(q), *stay, "{name}");
            assert_eq!(owner("P.T.one"), ("P.T".to_string(), 1));
            assert_eq!(owner("P.T.two"), ("P.T".to_string(), 1), "{dump}");
            assert_eq!(owner("U._.one"), ("U._.T".to_string(), 0));
            at += len;
            axiom("M.g.split", 1),
            axiom("M.h.λ₀", 2),
            axiom("M.self.a", 3)
            bare_ctors.extend(
            bind(self, &p.value, &a.value, &mut sigma)?;
            block,
            body.push('\n');
            body.push_str(line);
            body: Some(Rc::new(Term::Def(h.clone(), vec![vis(v(0)), vis(v(1))]))),
            body: Some(v(0)),
            bool_.clone(),
            calls_passed_in: HashSet::new(),
            Clause {
            Clause {
            Clause {
            Clause {
            Clause {
            Clause {
            Clause {
            clause_refused: HashMap::new(),
            clauses_refs(cs, out);
            collect_refs(&em.lib.entries[q], em, &mut refs);
            collect_refs(&em.lib.entries[q], em, &mut refs);
            collect_refs(e, em, &mut refs);
            comp.sort();
            comps.iter().map(|(ms, _)| ms.len()).sum::<usize>()
            comps.push((comp.iter().map(|w| names[*w].clone()).collect(), cyclic));
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            ctors,
            cur = reduced;
            current_data: RefCell::new(None),
            current_def: RefCell::new(None),
            current_locals: RefCell::new(HashSet::new()),
            cycle_reason: RefCell::new(HashMap::new()),
            d("Agda.Primitive.Level", &[]),
            d("N", &[]),
            d.holes.push(format!(
            d.paths.insert("hole");
            debug_assert!(
            declared_in: n.module.clone(),
            declined: HashMap::new(),
            defn,
            dropped: HashSet::new(),
            elim_on: RefCell::new(HashSet::new()),
            em.ctors
            em.cycle_reason.borrow_mut().insert(q.clone(), why.clone());
            em.invent(Emitter::primed("g-split"), &taboo, true),
            em.invent(Emitter::primed("g-split"), &taboo, true),
            em.invent(Emitter::primed("own-split"), &taboo, true),
            em.invent_family(Emitter::primed("own"), &last, &taboo),
            em.invent_family(Emitter::primed("self"), &[], &taboo),
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            em.invent_family(Emitter::primed("self"), &fields, &taboo),
            em.match_clauses(&clauses, &[vis(x.clone())]),
            em.plans.borrow_mut().insert(plan.parent.clone(), plan);
            em.reduce_own_redexes(&g, &clauses, cl, 1, &fst_g_x, 0),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &fst_g_x, 1),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &inside, 0),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &snd_g_x, 0),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &snd_g_x_y, 0),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t1, 1),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t2, 1),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t3, 1),
            em.reduce_own_redexes(&g, &clauses, cl, 1, &t4, 1),
            em.reduce_own_redexes(&g, &clauses, cl2, 1, &t7, 0),
            em.stale_overrides.set(em.stale_overrides.get() + 1);
            em: &Emitter<'_>,
            emitted: HashSet::new(),
            entries,
            entries,
            entries,
            entry(
            entry(
            entry(
            entry(
            entry(
            entry(
            entry(
            entry(g.clone(), set.clone(), Defn::Function(clauses.clone())),
            entry(g.clone(), set.clone(), Defn::Function(clauses.clone())),
            eprintln!(
            eprintln!(
            eprintln!(
            expected: RefCell::new(None),
            f.record.clone()
            fields,
            fixity: Fixity {
            fold: RefCell::new(fold::State::default()),
            for (f, sub) in rec.fields.iter().zip(ps) {
            for (i, p) in cl.pats.iter().enumerate() {
            for (k, (_, q)) in homes.iter().enumerate() {
            for (p, a) in cl.pats.iter().zip(args) {
            for _ in 0..*pars {
            for b in s.binders.iter_mut().skip(self.uniform_pars(q)) {
            for c in clauses {
            for c in cons {
            for c in cons {
            for e in &spine[cl.pats.len()..] {
            for f in fields {
            for h in &d.holes {
            for q in members {
            for w in comp {
            force_explicit,
            format!(
            format!(
            format!("(def {}{args})", q(name))
            format!("(entry [\"{name}\" {idx} 9] (type {set}) {defn} (fixity non unrelated))\n")
            format!("[\"{name}\" {index} {file}]")
            format!("Prim.{name}")
            format!("{lead}{head}{fields}{trail}")
            fst.clone(),
            fst_g_x
            g.clone(),
            g.clone(),
            g_x.clone(),
            head = None;
            header.extend(lines_of(m, &mut names.iter().map(String::as_str)));
            hole_notes.push((format!("{module}.{local}"), d.holes.clone()));
            holes: RefCell::new(Vec::new()),
            identifier: if record_constructor {
            idx,
            idx: 1,
            if !em.emitted.contains(r) {
            if !entries.contains_key(&e.name) {
            if !line.starts_with("(elsewhere ") {
            if !line.starts_with("(entry ") {
            if !matches!(&**t, Term::Con(..))
            if !std::mem::replace(&mut seen[v], true) {
            if !taboo.contains(last(m)) && !parts.contains(last(m)) {
            if args.len() < cl.pats.len() {
            if at_own_lhs && earlier_field {
            if d == q {
            if em.fields.contains_key(r) && !em.ctors.contains_key(r) {
            if em.never_bare(r) || (u_qualified && !em.ctors.contains_key(r)) {
            if fuel > 0
            if idx[w] == usize::MAX {
            if j == i || adj[i].contains(&j) || !cites(&words, other) {
            if len > 1 {
            if let Some(&j) = index.get(&u) {
            if let Some((path, local)) = imported(&target) {
            if let Some(q) = items.get(1) {
            if line.starts_with("pub data ") {
            if matches {
            if p.extension().is_some_and(|x| x == "antt")
            if reaches(adj, j, i) {
            if seen_lines.insert(line.clone()) {
            if set.contains(*q) {
            if toks.get(ti + 1) == Some(&"=") || t.ends_with('.') {
            if ts.get(k + 1) != Some(&"=") {
            if unit {
            if v == to {
            Import::All(_) => ("unfoldable ", Import::All(&path)),
            Import::Module(_, alias) => ("", Import::Module(&path, *alias)),
            Import::Names(_, names) => ("", Import::Names(&path, names.clone())),
            imports.push(line.to_string());
            info: ArgInfo {
            info: ArgInfo {
            info: ArgInfo {
            invented.insert(format!("{word}-{m}"), false);
            invented: RefCell::new(BTreeMap::new()),
            kind,
            l.split_whitespace()
            l.starts_with(&format!("{local} :"))
            left_out |= !a.info.relevant || !a.info.omega || (!is_level && not_printed(&a.value));
            left_out |= not_printed(ty) || matches!(ce.defn, Defn::DataCons { erased: true, .. });
            let (file, hash) = known_file(&q.text)?;
            let (lead, head, fields) = match (core.split_once(")."), lead.strip_suffix('(')) {
            let _ = writeln!(text, "-- SKIPPED {}: {}\n", d.name.text, why);
            let args: String = args.iter().map(|a| format!(" (arg vrw {a})")).collect();
            let at_own_lhs = spine.len() >= p0
            let body = cl.body.as_ref()?;
            let body = cl.body.as_ref()?;
            let core = &rest[..rest.len() - trail.len()];
            let cyclic = comp.len() > 1 || adj[v].contains(&v);
            let e = &em.lib.entries[q];
            let e = &lib.entries[q];
            let e = &lib.entries[q];
            let e = &other.entries[&q];
            let e = syntax::entry(&s).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            let earlier_field = match (spine.get(p0), &own_field) {
            let em = Emitter::new(&lib, &names, false);
            let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
            let file = super::known_file(name).map_or(9, |(_, hash)| hash);
            let head = lookup(head).unwrap_or_else(|| head.to_string());
            let imported = |q: &QName| {
            let index = name
            let is_level = sig::is_def(&a.value, sig::LEVEL);
            let lead: String = t.chars().take_while(|c| *c == '(' || *c == '{').collect();
            let len = members.len();
            let lib = Library::parse(&dump).unwrap();
            let matches = override_still_applies(theirs.as_deref(), ours.as_deref());
            let mut a = vec![hid(Rc::new(Term::Unknown)), vis(recv)];
            let mut comp = Vec::new();
            let mut names = Names::new(Vec::new());
            let mut out = db::subst(body, 0, &sigma);
            let mut refs = Vec::new();
            let mut refs = Vec::new();
            let mut seen: HashSet<QName> = HashSet::new();
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; cl.tel.len()];
            let mut sigma: Vec<Option<Rc<Term>>> = vec![None; cl.tel.len()];
            let mut ty = &ce.ty;
            let mut units: HashSet<QName> = HashSet::new();
            let mut visited: HashSet<QName> = HashSet::new();
            let ours = sig_line(&generated.text, &n.local);
            let own_part_clash = local.contains(HOLE)
            let owner = |c: &str| {
            let p = f.path();
            let part_clash = parts.contains(local);
            let q = lib.order.iter().find(|q| &*q.text == *name).unwrap();
            let reduced = db::subst(body, 0, &sigma);
            let rest = &t[lead.len()..];
            let s = sexp::parse(line).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            let s = sexp::parse(line).map_err(|e| format!("dump line {}: {e}", lineno + 1))?;
            let sexp::Sexp::List(items) = &s else {
            let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
            let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
            let Some(ce) = self.entry(c) else { continue };
            let Some(other) = other else { continue };
            let Some(reduced) = self.match_clauses_spine(clauses, &spine) else {
            let Some(spine) = self.own_spine(g, &cur) else {
            let support_clash = taboo.contains(local) && !own.contains(local);
            let target = if em.ctors.contains_key(r) {
            let theirs = sig_line(text, &n.local);
            let trail: String = rest
            let trail: String = trail.chars().rev().collect();
            let u = unit_of(em, &r);
            let u = unit_of(em, r);
            let u_qualified = em.never_bare(&u);
            let unit = matches!(
            let why = "a member of this cycle has a hand-written override".to_string();
            level.push(is_level);
            lib,
            lib.entries.contains_key(member) || member.module_hash == lister.module_hash
            lines,
            listed
            loop {
            M::Yes
            match &*cur {
            match &e.defn {
            match &e.defn {
            match &e.defn {
            match lib.entries.get(member).map(|e| &e.defn) {
            match p {
            match self.entries.get_mut(&q) {
            match_pat(em, p, &Rc::new(t2), sigma, fuel - 1)
            members
            module: n.found_in.clone(),
            module_hash,
            module_hash: 1,
            name(
            name("Agda.Builtin.Nat.Nat.suc", 13537827747504913145).is("Agda.Builtin.Nat.Nat.suc")
            name("Agda.Primitive.Cubical.I", 17266683046914518736).is("Agda.Primitive.Cubical.I")
            name,
            name.to_string()
            name.to_string()
            name: n.into(),
            names,
            names.assign(&entries);
            names.push(n.to_string());
            names.push(w[0].to_string());
            nat.clone(),
            nat.clone(),
            None
            None => "skipped",
            None => format!("{}.{local}", self.alias(module)),
            None => format!("‹{}›", q.text),
            None => M::Stuck,
            None => return false,
            None => s,
            None => Some(alias_of(m))
            None if !q.text.contains(".GeneralizeTel")
            omega: true,
            order: vec![r.clone(), bool_.clone(), nat.clone(), g.clone()],
            order: vec![r.clone(), g.clone()],
            order: vec![r.clone(), nat.clone(), zero.clone()],
            ours,
            ours,
            ours,
            out.extend(fields.iter().map(|f| f.value.clone()));
            out.len(),
            out.push(c.clone());
            out.push(c.clone());
            out.push(con.clone());
            out.push(std::mem::replace(&mut line, String::from("--")));
            override_still_applies(
            overrides: None,
            own.insert(n.local.clone());
            owner.clone()
            p: &Pattern,
            parts.extend(
            paths.extend(tags);
            paths: paths.into_iter().collect(),
            paths: RefCell::new(BTreeSet::new()),
            pats: vec![pat(pair)],
            pats: vec![pat(Pattern::Con(zero.clone(), vec![]))],
            pattern_vars: RefCell::new(BTreeSet::new()),
            pieces.push(&ours[start..i]);
            plans: RefCell::new(HashMap::new()),
            principal: crate::syntax::Principal::NotSaid,
            projection: em
            provenance: String::new(),
            ps.iter().for_each(|a| pat_refs(&a.value, out));
            q("Bool", 10),
            q("false", 12),
            q("fst", 3),
            q("g", 5),
            q("mk", 2),
            q("Nat", 13),
            q("R", 1),
            q("snd", 4),
            q("suc", 15),
            q("thd", 7),
            q("true", 11),
            q("zero", 14),
            q.clone()
            qualified_labels: false,
            qualify: RefCell::new(HashSet::new()),
            r.clone(),
            r.clone(),
            r.clone(),
            Rc::new(Term::Def(
            rec_hyps: RefCell::new(None),
            records,
            refs.push(q.clone());
            refs: RefCell::new(BTreeSet::new()),
            relevant: true,
            return *pars;
            return 0;
            return None;
            return None;
            return None;
            return None;
            return Some(db::apply(&reduced, &args[cl.pats.len()..]));
            return Some(declared);
            return Some(declared);
            return Some(out);
            return Some(s.clone());
            same_parameters(q, *pars, ty, 0, &mut uniform);
            same_parameters(q, pars, &a.value, depth, uniform);
            same_parameters(q, pars, &a.value, depth, uniform);
            same_parameters(q, pars, b, depth + 1, uniform);
            self.fired("filler");
            self.qualified(&self.support_module, name)
            self_record: RefCell::new(None),
            short_modules: RefCell::new(HashSet::new()),
            sigma: &mut Vec<Option<Rc<Term>>>,
            sigs: RefCell::new(HashMap::new()),
            skipped += 1;
            snd.clone(),
            snd.clone(),
            snd_g_x
            Some("Cubical.Foundations.HLevels")
            Some("g : (x : A) → P (h x).0 x.1"),
            Some("g : (y : A) → P (h y).0 (y).1")
            Some(("l.A.Shelf", vec![("Shelf", "Shelf"), ("item", "it")]))
            Some(_) => "whole",
            Some(_) => self.whole_path(module, local),
            Some(d) if !d.holes.is_empty() => "hole",
            Some(d) if d.overridden => "override",
            Some(d) if d.skipped.is_some() => "skipped",
            Some(i) => rest = &rest[i + p.len()..],
            Some(last) if goes_on && !code.starts_with("--") => {
            Some(m) if self.short_modules.borrow().contains(m) => format!("{}.{local}", last(m)),
            Some(n) => {
            Some(n) if !self.names.stands_in(n, from) => {
            Some(Named { module, local, .. }) => {
            Some(named) => (em.short_modules.borrow().contains(named)
            Some(Pattern::Proj(f)) => self.fields.get(f).map(|fi| (fi.record.clone(), fi.index)),
            Some(slot) => {
            Some(Term::Def(h.clone(), vec![vis(proj(&snd)), vis(proj(&fst))]))
            stale_overrides: std::cell::Cell::new(0),
            start = i + 1;
            state,
            strong(
            super::known_file("Cubical.Foundations.HLevels.Extend.x"),
            super::known_file("Cubical.Foundations.HLevels.isOfHLevel").map(|(file, _)| file),
            super::names_before_uses(n, &|i, j| edges.contains(&(i, j)))
            super::unbroken(broken),
            support2: RefCell::new(BTreeSet::new()),
            support: RefCell::new(BTreeSet::new()),
            support_module: "Cubical.Core.Everything".to_string(),
            t1,
            taboo.insert(local);
            taboo.insert(n.local.clone());
            tel: vec![
            tel: vec![],
            Term::Con(..) => M::No,
            Term::Con(c, args) => Term::Con(c.clone(), args_rec(args)),
            Term::Con(c2, cargs) if c2 == c => {
            Term::Con(suc.clone(), vec![vis(v(0))])
            Term::Def(f, args) => Term::Def(f.clone(), args_rec(args)),
            Term::Def(f, args) if let Some(fi) = self.fields.get(f) => {
            Term::Def(f.clone(), a)
            Term::Def(h, vec![vis(v(0))])
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), rec(b, d + 1)),
            Term::Lit(Literal::Nat(1))
            Term::Lit(Literal::Nat(2))
            Term::Lit(Literal::Nat(_)) => M::No,
            Term::Lit(Literal::Nat(m)) if m == n => M::Yes,
            Term::Meta(x, args) => Term::Meta(x.clone(), args_rec(args)),
            Term::Pi(a, x, b) => Term::Pi(
            Term::Sort(_) | Term::Lit(_) | Term::PatLam(..) | Term::Unknown => t.clone(),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(rec(l, d))),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(rec(l, d))),
            Term::Var(0, vec![])
            Term::Var(0, vec![])
            Term::Var(1, vec![])
            Term::Var(x, args) => Term::Var(*x, args_rec(args)),
            term_refs(&a.value, out);
            term_refs(b, out);
            term_refs(b, out);
            text: name.into(),
            text: text.into(),
            trunc::HUBSPOKE_MODULE,
            ty = b;
            ty: Rc::new(ty),
            ty: v(0),
            uncurried: HashSet::new(),
            unit: if em.ctors.get(*q).is_some_and(|(owner, _)| {
            units
            use_group("use l.A.Shelf.{Shelf, item as it}"),
            value: p,
            value: t,
            value: t,
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone()), vis(v(0))],
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone())],
            vec![hid(Rc::new(Term::Unknown)), vis(g_x.clone())],
            vec![vis(con(&suc, vec![vis(con(&suc, vec![vis(v(0))]))]))],
            visibility,
            while let Some(r) = refs.pop() {
            while let Some(r) = refs.pop() {
            with_holes += 1;
            with_reordered: HashSet::new(),
            zero.clone(),
            {
            {
            |name: &str| cx.locals.iter().any(|l| l.name == name) || cx.reserved.contains(name);
            |x: &Rc<Term>, d: usize| Rc::new(self.reduce_own_redexes(g, clauses, cl, p0, x, d));
            || (past_levels.map_or(rest, |it| it.1).split(' ').next()) == Some(":")
            || (self.names.get(q)).is_some_and(|n| self.names.behind_its_module(n))
            || cx.locals.iter().any(|l| l.name == name)
            || cx.reserved.contains(name)
            || Import::read(without_marks(line)).is_some()
            || self
            || self.current_locals.borrow().contains(name)
            || self.names.any_spelled(name)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !line.starts_with(' ') && !line.trim().is_empty() {
            } else if em.is_face_function(&u) && visited.insert(u.clone()) {
            } else if in_data && let Some((name, _)) = line.trim().split_once(" : ") {
            } else if on[w] {
            } else {
            } else {
            } else {
            } else {
            })
            })
            })
            })
            }) {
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
        "-- OVERRIDE (hand-written: overrides/{module}/{local}.antt)\n{}",
        "-- {module}: generated by tools/agda2antt from {source}"
        "conn",
        "conn'",
        "conn'P",
        "conn_p",
        "join",
        "join_n",
        "join_nn",
        "join_nnp",
        "join_nns",
        "join_np",
        "join_ns",
        "join_p",
        "join_u",
        "JoinNf",
        "JoinNnf",
        "JoinT",
        "kjoin",
        "kmeet",
        "meet",
        "meet_n",
        "meet_nn",
        "meet_nnp",
        "meet_nns",
        "meet_np",
        "meet_ns",
        "meet_p",
        "meet_s",
        "MeetNf",
        "MeetNnf",
        "MeetT",
        "Path",
        "PathP",
        "rev",
        "rev_f",
        "rev_p",
        "rev_pf",
        "RevT",
        "tt",
        "Unit",
        "Σ",
        "◌≡◌",
        && let Ok(rd) = std::fs::read_dir(dir.join(folder))
        &*self.text == text && self.genuine()
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        'clauses: for cl in clauses {
        'clauses: for cl in clauses {
        (0..).map(move |k| format!("{stem}{}", "'".repeat(k)))
        (Some(t), Some(o)) => fills_holes(&o, &t),
        (vec![usize::MAX; n], vec![0; n], vec![false; n], Vec::new());
        ) + &e(
        ) + &e("P.T.one", 2, &format!("(data-cons {} w)", q("P.T", 1)))
        ) + &e("U._.one", 5, &format!("(data-cons {} w)", q("U._.T", 4)));
        ) -> Option<()> {
        ))
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        );
        *counter += 1;
        *em.short_modules.borrow_mut() = short.values().map(|m| m.to_string()).collect();
        .all()
        .any(|other| other.len() > file.len() && under(other));
        .chain(&trunc::GENERATED_CONSTRUCTORS)
        .cloned()
        .cloned()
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
        .collect::<Vec<_>>()
        .collect::<Vec<_>>()
        .enumerate()
        .enumerate()
        .filter(|(_, (owner, _))| !em.records.contains_key(owner))
        .filter(|(file, _)| under(file))
        .filter(|(q, n)| n.module == module && em.entry(q).is_some())
        .filter(|l| !l.trim_start().starts_with("--") && Import::read(l).is_none())
        .filter(|n| em.names.stands_in(n, module))
        .filter(|q| !em.is_face_function(q))
        .filter(|q| !em.is_interval_function(q))
        .filter(|q| !em.is_level_function(q))
        .filter(|q| !matches!(em.lib.entries[*q].defn, Defn::Prim | Defn::Error))
        .filter(|q| !q.text.contains(".GeneralizeTel"))
        .filter(|q| !term::is_builtin(q))
        .filter(|q| em.names.get(q).is_some_and(|n| n.module == module))
        .filter(|q| names.get(q).is_some_and(|n| names.stands_in(n, module)))
        .filter(|q| unit_of(em, q) == **q)
        .filter(|t| t.contains(HOLE))
        .filter_map(|(c, _)| em.names.get(c))
        .filter_map(|n| {
        .filter_map(|q| em.names.get(q).map(|n| n.local.clone()))
        .filter_map(|q| {
        .find(|l| {
        .flat_map(|t| t.split(HOLE).filter(|p| !p.is_empty()))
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
        .join(" ")
        .join("\n");
        .lines()
        .lines()
        .map(str::to_string)
        .map(without_marks)
        .map(|(i, q)| (q, i))
        .map(|(q, n)| (q, n, unit_of_name(q)))
        .map(|(ti, t)| {
        .map(|_| arg(Visibility::Hidden, Rc::new(Term::Unknown)))
        .map(|l| {
        .map(|q| em.names.get(q).map(|n| n.local.clone()))
        .map(|text| unbroken(&text))
        .max_by_key(|(file, _)| file.len())?;
        .names
        .ok()
        .order
        .position(|&i| left.iter().all(|&j| j == i || !needs(i, j)))
        .skip_while(|l| l.trim().is_empty() || l.starts_with("-- Modified by "))
        .unwrap();
        //   g x .fst = x
        //   g x .snd y = y        (a field of function type, taking one more argument)
        // 'fst (g x)' — an EARLIER field at the clause's own arguments — stays (it is 'self-fst')
        // 'g v .fst' (another argument) from inside clause 2 ('g x .snd b', tel [x,b], p0 = 1, d = 0:
        // 'g x .snd false' — definite mismatch with 'true', then clause 'b': K2
        // 'g x .snd true' — K1
        // 'g x .snd v' — clause 'true' cannot be decided on a variable: stuck, NOT clause 'b'
        // 'g x .thd (suc (suc v))' — suc v
        // 'g x .thd 1' (a literal where the clauses have constructors) — left alone
        // 'g x .thd' unapplied — not yet a redex
        // 'snd (g x) y' — the clause's own field — is y
        // 'snd (g x)' alone is not yet a redex (its clause takes one more argument): unchanged
        // ('out' is the components one after another: 'strong' pushes both together)
        // ('ty' is now what stands after the parameters: the indices and the sort)
        // (1 and 2 name each other: 0 and 3 are placed, the two keep their order; 4, which
        // (2 names 3: 3 moves before 2, the rest stands)
        // (a chain against the order: 0 names 1 names 2)
        // (A level that varies is itself at or after the first parameter that does.)
        // (a name is told from another by its index, so each gets one of its own; one of Agda's is
        // (a quoted name: the Agda side's walk follows it too, Agda2Antt.agda namesT)
        // (an imported name spelled like a name part of an operator that the module declares or
        // (an override may replace a data declaration whole — a path constructor's boundary written
        // (another clause's where block of the same declaration takes the same names: neither
        // (name, how many parameters Agda counts, the type's type, the constructor's type, how many stay)
        // (the type formers aside, the support module's names are the fillers that stand for
        // (Under --erasure Agda itself marks a constructor's parameters erased, which are skipped
        // (which of the parameters are levels; 'left_out': see below)
        // a '?' inside a name is not a hole
        // a binder may be called otherwise, also right before a bracket that is projected from
        // a bound name before a tight comma is renamed like any other
        // a change outside the holes is still stale
        // A constructor or a field belongs to ONE type, and two types can list it: a
        // a constructor term and the splitting of clauses drop from a constructor's arguments: a
        // a data constructor pattern against a variable: no reduction
        // a definition that could be imported
        // a family whose LAST member alone clashes, with an own name and with an earlier
        // a field spelled like a definition of a module called 'self' (the whole family moves)
        // a file of the library under a known file's path is not that file
        // a file's own name is not under it, and a text under no known file is decided by itself
        // a forced pattern binds nothing and constrains nothing the match must check
        // a function on its own that recurses through an infinitary field at a match by index
        // a hand-written override on any member keeps the per-member emission, which the override
        // a hand-written override replaces the generated declaration wholesale — provided the
        // a helper of an earlier declaration
        // a name declared in a nested module of a known file, and a constructor under its type
        // a named module goes by its last name where nothing of this module, and no other named module, is spelled so
        // a primed candidate that is itself taken
        // a RECORD constructor pattern is irrefutable: against anything but a literal
        // a reduct may itself be headed by such a redex (a clause whose right-hand side is
        // a tight comma in the override, a spaced one generated; holes beside the comma
        // a where block's names and a helper of the definition, whichever comes first: a
        // above; a mark on an ARGUMENT, 'Ir n' with 'Ir : .ℕ → Set', is not looked at.)
        // Agda's De Morgan interval terms)
        // an abandoned rendering's invention is taken back with it (fold.rs Snapshot)
        // an argument that is itself a definition applied may compute to a constructor:
        // an earlier invention for the same declaration, which is noted
        // an entry (always, in a whole set of dumps); failing that, and for a field, the type of
        // an original data type's constructors; a record's named constructor and a copied one are
        // and 'g x .fst' there stays (self-fst)
        // and a rewritten truncation's are what Trunc names
        // and Level-valued ones are read as level expressions where used (no Level-valued
        // another projection of g); a handful of rounds is all the library needs, and the
        // Another where block of the same declaration may use the same names, so of the
        // antt's text has no place for some things. Levels are printed only in front of the binders, and
        // as Prim's 'Unit', which is one too: a 'tt' pattern reduces here as Agda reduces it.)
        // b = 0, x = 1): fst is EARLIER than snd but the argument is b, not x — reduces to b
        // block is in scope in the other)
        // bound keeps a cyclic set of clauses (which Agda would have rejected) from looping
        // by the visible ι/β-step
        // clause telescope [a, b]: a = 1, b = 0; body h b a; the enclosing context has x at index 0
        // constructor it binds its sub-patterns to the argument's projections — Agda's
        // constructor's arguments, nor what stands at a level's place where the type occurs. Nor the
        // copy's number there gives a wrong value in clean text, and a copy as owner makes every
        // DATA constructor pattern against a variable stays stuck
        // declaration's helper; and an empty family
        // definition unfold_once can open
        // definitional η (docs/surface-syntax.md "record", "Σ by ×"), so there the reduct
        // definitions in antt either)
        // definitions of another module M: 'split' in its submodule g, 'λ₀' in its submodule
        // equations (unlift::plan_infinitary); not where it has a hand-written override
        // every constructor of antt's built-in module is refl or in PRIM_CONSTRUCTORS
        // every declaration block opens with a marker line naming it: 'agda2antt prune' keeps
        // Every index is written explicit, in the declaration and, since every use is printed by
        // extra binder v (d = 1): v = 0, x = 1
        // few no-η records it is not, but antt's records, nominal and structural, all have
        // file 7: a data type whose own constructor has no entry either: kept, it is of its file
        // file 8 (A/B.agda): the copy, which lists file 9's 'two'; nothing of file 9 is dumped
        // fuel 0: no δ-steps on the arguments — what is printed is Agda's term, reduced only
        // function called 'self' (or an operator 'self_', whose helpers are named by its parts)
        // g x .fst = x
        // g x .snd b    = K2          (overlaps: Agda splits on b; 'g x .snd v' is stuck)
        // g x .snd true = K1          (K1, K2: distinct closed markers: Lit 1, Lit 2)
        // g x .thd (suc n) = n
        // g x .thd zero = K3
        // h, 'a' in its submodule self: spelled 'g-split', 'h-λ₀' and 'self-a'
        // hole (README, "WHAT HAS NO PLACE IN ANTT'S TEXT IS A HOLE"), and a type that has one keeps all its
        // indices.
        // inside the body of 'g x .snd y = …' (telescope [x, y]: x = 1, y = 0; p0 = 1):
        // interval-valued helpers are inlined where used (antt has no 𝕀-valued functions)
        // inventions only a top-level one counts here. That rests on where blocks never
        // It is written qualified, a data constructor in a pattern too: 'pick PartName.else = …')
        // known only with its file's hash: QName::is)
        // look through it the same two ways (bounded)
        // mark of a binder, irrelevant or erased, or of an erased constructor. Each is printed as a
        // member with no entry (its file's dump is missing) only if it is of the lister's file:
        // mentions, 'then' beside 'if_then_else_', cannot stand bare: antt reads it as that part.
        // module-application copy left as Agda shows it can list the ORIGINAL's constructors. The
        // names 1, stays behind them too)
        // nesting: two of one declaration stand under different clauses, neither in scope in
        // no hole: only an exact line matches
        // no level argument inside the declaration: so not a level after the colon or among a
        // not the clause's x, so the same term there means 'fst (g y)', which is y
        // number of parameters, is what the emitter's own reduction of a pattern λ, the printing of
        // one of the module's own names
        // or drops whole blocks by antt's verdict on that name
        // otherwise it is unknown and a use of it prints as a hole. The map's second part, the
        // out by hand — and is then stale exactly when the generated parameters or sort change)
        // override is keyed by local name, and which declaration a name lands on can change
        // owner is, for a constructor, the type its own 'data-cons' entry names, when that type has
        // parameters: there is no use in an index form that antt refuses.
        // pattern ('(A , a) →∙ (B , b) = …' matches the pairs irrefutably) instantiates its
        // record R (A : Set) : Set { fst snd }, with one parameter; g : (x : A) → R A by
        // record R (A : Set) { fst snd thd }; data Bool { true false }; data Nat { zero suc }
        // record R (A : Set) { fst snd }; the pattern λ  λ { (mk a b) → h b a }  applied to a
        // record-pattern translation, by which 'λ { (q , α) → t } x' is 't[q := fst x,
        // redexes inside arguments reduce too: 'h (snd (g x) y)' is 'h y'
        // signature it states for the name is still the one the translator generates (an
        // slots are computed on the whole type; what follows the collected binders (the result
        // still denotes what the applied λ does. (Agda's ⊤, a record with no fields, is written
        // stops at 'want' binders, or at the first result that is neither a function type nor a
        // the clause's own field, by position in its record
        // the comma's spacing is all that is forgiven
        // the library's own, and a namesake of a file Cubical.agda
        // the longest known file decides: Agda.Primitive.Cubical's names are not Agda.Primitive's
        // the member's own file ('module_hash') under whose name the member is named (fields, and
        // the other (a field that projects again is written as a literal: decl.rs).
        // the override declares `f` inside a `mutual` block
        // the tables and the match of texts ask it too: a namesake of PathP is no built-in
        // this signature, at every use. This tool does not yet use antt's implicit
        // told by their entries alone). Where no lister owns a member the first one keeps it, but a
        // type may go on as a function type) is the result
        // use import the copy's module, which can close an import cycle.
        // VARIABLE x reduces to h (snd x) (fst x) — Agda's record-pattern translation — while a
        // variable-generalization telescopes are Agda-internal records in no universe
        // variables with the argument's projections, as Agda's clause compiler does
        // was written against
        // we sit in the body of clause 0 ('g x .fst = …', tel [x]: x = 0; p0 = 1), under one
        // what nothing keeps is emitted by nothing, so that a use of it is a hole
        // when the roots change); a stale override is not applied
        // which is nearly all of the library's, so the reduct is Agda's own normal form; for the
        // with a field 'λ₀'
        // α := snd x]' (printed '(x).0', '(x).1' for Σ). Agda takes that step for records with η,
        // σ[i] = the argument standing at the pattern whose variable has index i; an η-record
        // … but at other arguments it reduces: under one more binder (d = 1) index 1 is y,
        ] {
        ];
        ];
        ];
        _ => "the Agda module of the same name".to_string(),
        _ => false,
        _ => {}
        _ => {}
        _ => {}
        _ => {}
        a,
        adj: &[Vec<usize>],
        alias.into_iter().chain(group).collect()
        Arg {
        Arg {
        Arg {
        Arg, ArgInfo, Assoc, Binder, Clause, Defn, Entry, Fixity, Pattern, QName, Term, Visibility,
        args: &[crate::syntax::Arg<Rc<Term>>],
        args: &[crate::syntax::Arg<Rc<Term>>],
        args: &[crate::syntax::Arg<Rc<Term>>],
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!applies("f : P (a , b)", "f : P (b, a)"));
        assert!(!applies("f : P (a , b)", "g : P (a, b)"));
        assert!(!em.is_record_pattern(&zero_clause[0].pats[0].value));
        assert!(!emitted("A.B.N.T.two") && emitted("A.B.N.one") && emitted("M.D.c"));
        assert!(!fills_holes(
        assert!(!fills_holes(
        assert!(!fills_holes(
        assert!(!name("Agda.Builtin.Sigma.Σ", 5).genuine());
        assert!(!name("Agda.Primitive.lsuc", 1).is("Agda.Primitive.lsuc"));
        assert!(!name(ID_EQUIV, 905512288029696967).is(ID_EQUIV));
        assert!(!super::term::is_builtin(&name(pathp, 905512288029696967)));
        assert!(applies(
        assert!(applies(
        assert!(applies("f : (a : A) → P (a , b)", "f : (x : A) → P (x, b)"));
        assert!(constructors.contains(&"refl"), "{constructors:?}");
        assert!(em.is_record_pattern(&clauses[0].pats[0].value));
        assert!(fills_holes(
        assert!(fills_holes(
        assert!(fills_holes("a b", "a b") && !fills_holes("a b", "a c"));
        assert!(name("Agda.Primitive.lsuc", 10880583612240331187).is("Agda.Primitive.lsuc"));
        assert!(name("Cubical.Foundations.HLevels.Extend.x", 5).genuine());
        assert!(name("M.f", 7).is("M.f") && !name("M.f", 7).is("M.g"));
        assert!(name(ID_EQUIV, 10164359873053578920).is(ID_EQUIV));
        assert!(names.any_spelled("g-split") && names.any_spelled("h-λ₀"));
        assert!(super::comment_lines("").is_empty());
        assert!(super::override_still_applies(
        assert!(super::term::is_builtin(&name(pathp, 17266683046914518736)));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(again, "self-");
        assert_eq!(alias_of("Base.Sigma"), "Base⋅Sigma");
        assert_eq!(alias_of("Shelf"), "Shelf⋅");
        assert_eq!(constructors, listed);
        assert_eq!(em.invent(numbered("h"), &taboo, true), "h-λ₁");
        assert_eq!(em.invent(numbered("k"), &taboo, true), "k-λ₁");
        assert_eq!(em.invent(numbered("k"), &taboo, true), "k-λ₂");
        assert_eq!(em.invent(numbered("m"), &taboo, true), "m-λ₀");
        assert_eq!(em.invent(numbered("m"), &taboo, true), "m-λ₀");
        assert_eq!(em.invent(numbered("self"), &taboo, true), "self-λ₀");
        assert_eq!(em.invent(numbered("self"), &taboo, true), "self-λ₁");
        assert_eq!(em.invent_family(Emitter::primed("k"), &last, &taboo), "k'-");
        assert_eq!(em.invented.borrow().get("g-split'"), Some(&true));
        assert_eq!(em.invented.borrow().get("self'-b"), Some(&false));
        assert_eq!(em.invented.borrow().get("self-λ₀"), Some(&false));
        assert_eq!(em.match_clauses(&zero_clause, &[vis(x)]), None);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl, 1, &t5, 1), t5);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl, 1, &t6, 1), t6);
        assert_eq!(em.reduce_own_redexes(&g, &clauses, cl2, 1, &t8, 0), t8);
        assert_eq!(found, ["A⋅B⋅C", "Base⋅Sigma", "R", "Shelf⋅", "x"]);
        assert_eq!(generated, listed);
        assert_eq!(imports, ["use A.{a}", "from B use b"]);
        assert_eq!(order(3, &[(0, 1), (1, 2)]), vec![2, 1, 0]);
        assert_eq!(order(4, &[(2, 3)]), vec![0, 1, 3, 2]);
        assert_eq!(order(4, &[]), vec![0, 1, 2, 3]);
        assert_eq!(order(5, &[(1, 2), (2, 1), (4, 1)]), vec![0, 3, 1, 2, 4]);
        assert_eq!(owner("A.B.N.one"), Some(("A.B.N.T".to_string(), 0)));
        assert_eq!(owner("A.B.N.T.two"), None);
        assert_eq!(owner("M.D.c"), Some(("M.D".to_string(), 2)));
        assert_eq!(pathp, "Agda.Primitive.Cubical.PathP");
        assert_eq!(super::known_file("Agda.Primitive"), None);
        assert_eq!(super::known_file("Agda.Primitives.x"), None);
        assert_eq!(use_group("from l.Shelf use Shelf, item"), plain);
        assert_eq!(use_group("keep : ℕ"), None);
        assert_eq!(use_group("use l.Shelf as Shelf⋅"), None);
        assert_eq!(use_group("use l.Shelf.{Shelf, item} -- a comment"), plain);
        assert_eq!(use_group("use l.Shelf.{Shelf, item}"), plain);
        assert_ne!(
        b,
        bare_ctors.extend(constructors_in_use_group(em, library, line));
        before_a_dot(&d.text, &mut qualified);
        before_a_dot(text, &mut found);
        body.trim_end()
        c.pats.iter().for_each(|p| pat_refs(&p.value, out));
        c.tel.iter().for_each(|b| term_refs(&b.ty, out));
        cl: &crate::syntax::Clause,
        clauses: &[crate::syntax::Clause],
        clauses: &[crate::syntax::Clause],
        clauses: &[crate::syntax::Clause],
        clauses: &[crate::syntax::Clause],
        collect_refs(&em.lib.entries[q], em, &mut refs);
        comps: &mut Vec<(Vec<QName>, bool)>,
        const ID_EQUIV: &str = "Cubical.Foundations.Equiv.Base.idEquiv";
        const ROUNDS: usize = 8;
        constructors.retain(|c| *c != "refl");
        constructors.sort();
        counter: &mut usize,
        crate::antt::Ex::Hole(why)
        crate::antt::Ex::name(if self.shadowed(name, cx) {
        crate::antt::Ex::name(if self.shadowed(name, cx) {
        cur
        cur = b;
        d: usize,
        debug_assert_eq!(
        decls.push(d);
        decls: decls.len(),
        Defn::Data { cons, .. } => out.extend(cons.iter().cloned()),
        Defn::Data { cons, .. } => {
        Defn::DataCons { data, .. } => out.push(data.clone()),
        Defn::Function(cs) => clauses_refs(cs, out),
        Defn::Function(cs) => clauses_refs(cs, out),
        Defn::Record { con, fields } => {
        Defn::Record { fields, .. } => {
        em
        em.current_locals
        em.current_locals.borrow_mut().insert("k-λ₀".to_string());
        em.elim_on.borrow_mut().clear();
        em.emitted = emitted;
        em.holes.borrow_mut().clear();
        em.invented.borrow_mut().clear();
        em.invented.borrow_mut().clear();
        em.invented.borrow_mut().clear();
        em.invented.borrow_mut().clear();
        em.invented.borrow_mut().clear();
        em.paths.borrow_mut().clear();
        em.pattern_vars.borrow_mut().clear();
        em.refs.borrow_mut().clear();
        em.restore(&snap);
        em.support.borrow_mut().clear();
        em.support2.borrow_mut().clear();
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        entries.insert(
        Entry {
        eprintln!(
        f = x;
        f: &QName,
        false
        false => format!("{module}{ALIAS_DOT}"),
        fn bind(
        fn vis_q(f: &QName) -> Arg<QName> {
        fn vis_q(f: &QName) -> Arg<QName> {
        fn vis_q(f: &QName) -> Arg<QName> {
        for &w in &adj[v] {
        for (j, other) in locals.iter().enumerate() {
        for (k, t) in ts.iter().enumerate() {
        for (lineno, line) in dump.lines().enumerate() {
        for (lineno, line) in dump.lines().enumerate() {
        for (local, homes) in &by_local {
        for (members, _) in &comps {
        for (name, _, _, _, stay) in &types {
        for (p, a) in cl.pats.iter().zip(args) {
        for (q, _) in &units {
        for (set, tag) in [
        for _ in 0..ROUNDS {
        for a in args {
        for c in cons {
        for dump in [format!("{original}{copy}"), format!("{copy}{original}")] {
        for f in rd.flatten() {
        for line in alias_line_of(line).iter().chain([line]) {
        for line in prim.lines() {
        for m in members {
        for m in named_modules {
        for q in &lib.order {
        for q in &lib.order {
        for q in members {
        for q in other.order {
        for r in em.refs.borrow().iter() {
        format!("package.{}.{module}.{local}", self.names.library)
        format!("{word}-")
        fuel: usize,
        fuel: usize,
        g: &QName,
        generated.dedup();
        generated.sort();
        header.contains(&alias).then_some(alias)
        header.extend(lines_of(
        header.extend(lines_of(support_module, &mut support.iter().copied()));
        hole_notes,
        idx: &mut [usize],
        idx[v] = *counter;
        if !*cyclic || members.len() < 2 {
        if !collisions.is_empty() && d.skipped.is_none() {
        if !d.holes.is_empty() {
        if !em.qualify.borrow().contains(&q) {
        if !matches!(name, "◌≡◌" | "PathP" | "Path" | "Σ") {
        if !seen.insert(r.clone()) {
        if (em.is_face_function(&u) || em.is_interval_function(&u) || em.is_level_function(&u))
        if *m != support_module {
        if args.len() < cl.pats.len() {
        if c == b'?'
        if decl.is_some()
        if doms.len() <= declared.binders.len() {
        if em.dropped.contains(q) {
        if idx[v] == usize::MAX {
        if Import::read(line).is_some() {
        if left_out || level[uniform..].contains(&true) {
        if let Defn::Data { .. } = &e.defn {
        if let Some((owner, _)) = em.ctors.get(q) {
        if let Some(b) = &c.body {
        if let Some(Defn::Data { cons, .. }) = em.entry(q).map(|e| &e.defn) {
        if let Some(Defn::Data { cons, .. }) = em.entry(q).map(|e| &e.defn) {
        if let Some(dir) = &em.overrides
        if let Some(n) = em
        if let Some(n) = em.names.get(&r)
        if let Some(n) = em.names.get(q)
        if let Some(n) = em.names.get(q)
        if let Some(n) = em.names.get(q) {
        if let Some(n) = w[0].strip_prefix('(').or_else(|| w[0].strip_prefix('{'))
        if let Some(s) = self.sigs.borrow().get(q) {
        if let Some(why) = &d.skipped {
        if line.ends_with(" where") || line.contains(" --") {
        if line.len() > 2 && line.chars().count() + 1 + word.chars().count() > 100 {
        if low[v] == idx[v] {
        if members.len() == 1
        if w[1] != ":" {
        if want <= declared.binders.len() {
        info: ArgInfo {
        known_file(&self.text).is_none_or(|(_, hash)| hash == self.module_hash)
        left_out |= not_printed(ty);
        let (block, imports) = super::spliced_override(
        let (bool_, tt, ff, nat, zero, suc) = (
        let (indent, closes) = (line.len() - code.len(), code.starts_with([')', '}', ']']));
        let (nat, zero) = (q("Nat", 13), q("zero", 14));
        let (path, _) = use_group(line)?;
        let (r, mk, fst, snd, g) = (q("R", 1), q("mk", 2), q("fst", 3), q("snd", 4), q("g", 5));
        let (r, mk, fst, snd, h) = (q("R", 1), q("mk", 2), q("fst", 3), q("snd", 4), q("h", 6));
        let (r, mk, fst, snd, thd, g) = (
        let (set, nat, level) = (
        let (unfoldable, line) = match passed {
        let (word, rest) = without_marks(line).split_once(' ').unwrap_or_default();
        let [cl] = clauses.as_slice() else {
        let _ = std::fs::remove_dir_all(&root);
        let _ = writeln!(text, "{line}");
        let _ = writeln!(text, "{MARKER}{local}");
        let _ = writeln!(text, "{unfoldable}pub {line}");
        let again = em.invent_family(Emitter::primed("self"), &fields, &taboo);
        let alias = format!("use {path} as {}", alias_of(library.module_at(path)?));
        let alias = match em.names.named_module(m) {
        let applies = |generated: &str, written: &str| {
        let args_rec = |args: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
        let axiom = |name: &str, idx: usize| {
        let b1 = |n: &str| Binder {
        let body = cl.body.as_ref()?;
        let broken = "use A.{
        let cl = &clauses[0];
        let cl = &clauses[1];
        let cl2 = &clauses[2];
        let clauses = vec![
        let clauses = vec![
        let clauses = vec![Clause {
        let code = line.trim_start();
        let collisions: Vec<&str> = d
        let con = |c: &QName, args: Vec<Arg<Rc<Term>>>| Rc::new(Term::Con(c.clone(), args));
        let copy = e(
        let copy = e(
        let crate::syntax::Defn::Function(clauses) = &e.defn else {
        let d = generated;
        let d = |name: &str, args: &[&str]| {
        let decl = by_unit.get(unit);
        let declared = self.sig(q)?;
        let Defn::Data { pars, cons } = &e.defn else {
        let Defn::Function(clauses) = &e.defn else {
        let dump: String = (types.iter())
        let e = em.entry(q).expect("filtered above");
        let e = self.entry(q)?;
        let e = self.entry(q)?;
        let e = self.lib.entries.get(f)?;
        let e = self.lib.entries.get(f)?;
        let e = |name: &str, idx: usize, defn: &str| {
        let e = |name: &str, idx: usize, file: usize, defn: &str| {
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let emitted = |c: &str| em.emitted.iter().any(|k| &*k.text == c);
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        let fields = ["a".to_string(), "b".to_string()];
        let fields = ["λ₀".to_string(), "other".to_string()];
        let found: Vec<&str> = found.into_iter().collect();
        let fst_g_x = Term::Def(
        let g_x = Rc::new(Term::Def(g.clone(), vec![vis(v(1))]));
        let g_x = Rc::new(Term::Def(g.clone(), vec![vis(v(1))]));
        let generated = decl::emit(em, q, module, *cyclic, &taboo);
        let goes_on = head.is_some_and(|head| indent > head || indent == head && closes);
        let group = (!list.is_empty()).then(|| Import::Names(&path, list).to_string());
        let h = q("h", 6);
        let hidden =
        let inside = Term::Def(h.clone(), vec![vis(Rc::new(snd_g_x_y.clone()))]);
        let k = |n: u64| Rc::new(Term::Lit(Literal::Nat(n)));
        let kind = if em.fields.contains_key(*q) {
        let last = ["x".to_string(), "split".to_string()];
        let last = ["x".to_string(), "λ₀".to_string()];
        let lib = Library {
        let lib = Library {
        let lib = Library {
        let lib = Library::parse(&dump).unwrap();
        let lib = Library::parse(&format!(
        let lib = Library::parse(&format!("{copy}{own}")).unwrap();
        let line = line.to_string();
        let lines = super::comment_lines(
        let list: Vec<&str> = names.filter(|n| !own.contains(*n)).collect();
        let local = em
        let lsuc = |t: &str| d("Agda.Primitive.lsuc", &[t]);
        let marked = |info: &str, dom: &str, cod: &str| format!("(pi {info} \"x\" {dom} {cod})");
        let may_keep = |lister: &QName, member: &QName| -> bool {
        let mut at = 0;
        let mut by_local: BTreeMap<String, BTreeSet<(String, QName)>> = BTreeMap::new();
        let mut constructors: Vec<&str> = Vec::new();
        let mut ctors: HashMap<QName, (QName, usize)> = HashMap::new();
        let mut cur = t;
        let mut cur: Rc<Term> = e.ty.clone();
        let mut doms: Vec<(crate::syntax::Arg<Rc<Term>>, String)> = Vec::new();
        let mut em = Emitter {
        let mut emitted = HashSet::new();
        let mut entries = HashMap::new();
        let mut entries = HashMap::new();
        let mut entries = HashMap::new();
        let mut entries = HashMap::new();
        let mut fields: HashMap<QName, FieldInfo> = HashMap::new();
        let mut found = std::collections::BTreeSet::new();
        let mut fuel = 8;
        let mut generated: Vec<&str> = [Trunc::Set, Trunc::Groupoid]
        let mut in_data = false;
        let mut invented = self.invented.borrow_mut();
        let mut left_out = false;
        let mut level = Vec::new();
        let mut listed = super::PRIM_CONSTRUCTORS.to_vec();
        let mut listed = super::trunc::GENERATED_CONSTRUCTORS.to_vec();
        let mut named_modules: BTreeSet<&str> = BTreeSet::new();
        let mut names = Names::new(vec![root.clone()]);
        let mut names = Names::new(Vec::new());
        let mut names = Names::new(Vec::new());
        let mut order = Vec::new();
        let mut out = Vec::new();
        let mut paths: BTreeSet<&'static str> = decl.map(|d| d.paths.clone()).unwrap_or_default();
        let mut qualify = em.qualify.borrow_mut();
        let mut records = HashMap::new();
        let mut refs = Vec::new();
        let mut s = sig::compute(&e.ty, &self.lib.entries, self.force_explicit);
        let mut s = sig::compute(&ty, &self.lib.entries, self.force_explicit);
        let mut seen = HashSet::new();
        let mut seen = vec![false; adj.len()];
        let mut short: BTreeMap<&str, &str> = parts_seen.iter().map(|m| (last(m), *m)).collect();
        let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
        let mut stack = vec![from];
        let mut ty = &e.ty;
        let mut uniform = *pars;
        let mut visited: HashSet<QName> = HashSet::new();
        let n = cl.tel.len();
        let n = doms.len();
        let name = candidates
        let name = |text: &str, module_hash: u64| QName {
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let numbered = |base: &'static str| (0..).map(move |k| format!("{base}-λ{}", subscript(k)));
        let order = |n: usize, edges: &[(usize, usize)]| {
        let original = e(
        let ours = "f {ℓ} : (A : Type ℓ) → ◌≡◌ {ℓ} {A = ?} (g ? x) x";
        let own = e("M.D", 1, 7, &format!("(data 2 {})", q("M.D.c", 2, 7)));
        let own_field = match cl.pats.get(p0).map(|p| &p.value) {
        let owner = |c: &str| {
        let owns = |owner: &QName, member: &QName| -> bool {
        let pair = Pattern::Con(mk.clone(), vec![pat(Pattern::Var(1)), pat(Pattern::Var(0))]);
        let past_levels = rest.strip_prefix('{').and_then(|it| it.split_once("} "));
        let path = library.path_of(m);
        let path = library.path_of(passed.path());
        let pathp = super::term::PATHP;
        let pcon = |c: &QName, ps: Vec<Arg<Pattern>>| Pattern::Con(c.clone(), ps);
        let pi = |dom: &str, cod: &str| format!("(pi vrw \"x\" {dom} {cod})");
        let plain = Some(("l.Shelf", vec![("Shelf", "Shelf"), ("item", "item")]));
        let prim = include_str!("../../../../crates/antt-elab/prelude/Prim.antt");
        let printed_refs = |q: &QName| {
        let proj = |f: &QName, recv: Rc<Term>, rest: Vec<Arg<Rc<Term>>>| {
        let proj = |f: &QName| {
        let q = |name: &str, idx: usize, file: usize| format!("[\"{name}\" {idx} {file}]");
        let q = |name: &str, idx: usize| format!("[\"{name}\" {idx} 9]");
        let q = |name: &str| {
        let rec =
        let record_constructor = em
        let reduced = db::subst(body, 0, &sigma);
        let root = std::env::temp_dir().join(format!("agda2antt-invent-{}", std::process::id()));
        let s = Rc::new(s);
        let s = self.refer(q, from);
        let set = "(sort (slit 0))";
        let set = "(sort (slit 0))";
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        let set = Term::Sort(crate::syntax::Sort::Set(Rc::new(Term::Unknown)));
        let sigma: Vec<Rc<Term>> = sigma.into_iter().collect::<Option<_>>()?;
        let snap = em.snapshot();
        let snd_g_x = Term::Def(
        let snd_g_x_y = Term::Def(
        let Some(e) = self.entry(q) else { return 0 };
        let Some(local) = local else { continue };
        let Some(text) = read_override(&dir.join(module).join(format!("{local}.antt"))) else {
        let state = match decl {
        let suc = |t: &str| format!("(con {} (arg vrw {t}))", q("N.s"));
        let t = match t {
        let t1 = proj(&snd, g_x.clone(), vec![vis(v(0))]);
        let t2 = proj(&snd, g_x.clone(), vec![vis(con(&ff, vec![]))]);
        let t3 = proj(&snd, g_x.clone(), vec![vis(con(&tt, vec![]))]);
        let t4 = proj(
        let t5 = proj(&thd, g_x.clone(), vec![vis(k(1))]);
        let t6 = proj(&thd, g_x.clone(), vec![]);
        let t7 = proj(&fst, Rc::new(Term::Def(g.clone(), vec![vis(v(0))])), vec![]);
        let t8 = proj(&fst, Rc::new(Term::Def(g.clone(), vec![vis(v(1))])), vec![]);
        let taboo: HashSet<String> = ["own-split".to_string()].into();
        let tail = cur.clone();
        let text = "f : Base⋅Sigma.Σ A (Shelf⋅.item x)\nf = {a = A⋅B⋅C._+_} Sub-T R.fst x.snd\n";
        let ts: Vec<&str> = line
        let ty = doms
        let types: Vec<(&str, usize, String, String, usize)> = vec![
        let u = unit_of(em, &r);
        let why = (members.iter())
        let why = why.into();
        let word = words
        let words = words_cited(&text);
        let x = v(0);
        let zero_clause = vec![Clause {
        level.resize(*pars, false);
        line.push(' ');
        line.push_str(word);
        listed.sort();
        listed.sort();
        low: &mut [usize],
        low[v] = *counter;
        match lines.last_mut() {
        match rest.find(p) {
        match self.names.get(q) {
        match self.names.get(q) {
        match self.names.named_module(module) {
        match t {
        matches!(p, crate::syntax::Pattern::Con(c, _) if self
        members: &[String],
        module: module.to_string(),
        mut candidates: impl Iterator<Item = String>,
        mut words: impl Iterator<Item = String>,
        n += 1;
        name
        names,
        names.assign(&entries);
        names.assign(&entries);
        names.assign(&entries);
        names: &[QName],
        None
        None
        None => (item, item),
        Ok(Library { entries, order })
        Ok(out)
        on: &mut [bool],
        on[v] = true;
        out.push(line);
        out: &mut Vec<(QName, bool)>,
        override_edges(em, module, dir, &in_module, &mut adj);
        p0: usize,
        passes_on: !passes.is_empty(),
        Pattern::Con(..) | Pattern::Lit(_)
        Pattern::Con(c, ps)
        Pattern::Con(c, ps) => match &**t {
        Pattern::Dot(_) => M::Yes,
        Pattern::Lit(_) | Pattern::Proj(_) | Pattern::Absurd(_) => M::Stuck,
        Pattern::Lit(Literal::Nat(n)) => match &**t {
        Pattern::Var(x) => match sigma.get_mut(*x) {
        placed.push(left.remove(pos));
        QName {
        qualify.clear();
        Rc::new(Term::Var(i, vec![]))
        record.is(SIGMA)
        return d.clone();
        return f.record.clone();
        return false;
        return None;
        return ours == theirs;
        return Vec::new();
        return Vec::new();
        rows.push(NameRow {
        s.binders.truncate(n);
        s.result = tail;
        seen_lines.insert(line);
        self.ctors
        self.current_locals.borrow().contains(name)
        self.holes.borrow_mut().push(why.clone());
        self.invented.borrow_mut().insert(name.clone(), top_level);
        self.lib.entries.get(q)
        self.match_clauses_fuel(clauses, args, 0)
        self.match_clauses_fuel(clauses, args, fuel)
        self.names.spellings.alias(self.names.found_in(module))
        self.paths.borrow_mut().insert(tag);
        self.qualify.borrow().contains(q)
        self.refs.borrow_mut().insert(q.clone());
        self.sigs.borrow_mut().insert(q.clone(), s.clone());
        self.support.borrow_mut().insert(name);
        self.taken(name, taboo, false)
        self.unfold_match_fuel(f, args, 8)
        skipped,
        Some((name, given)) => (name.trim(), given.trim()),
        Some(db::apply(&reduced, &args[cl.pats.len()..]))
        Some(n) if n.file != module => format!("a part of the Agda module {}", n.file),
        Some(Rc::new(s))
        Some(s)
        spine: &[Elim],
        stack.push(v);
        stack: &mut Vec<usize>,
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("M.agda"), "").unwrap();
        support.extend(em.support.borrow().iter());
        support2.extend(em.support2.borrow().iter());
        syntax::Pattern::Con(c, ps) => {
        syntax::Pattern::Dot(t) => term_refs(t, out),
        syntax::Pattern::Proj(f) => out.push(f.clone()),
        t: &Term,
        taboo.contains(name)
        taboo.extend(short.keys().map(|s| s.to_string()));
        taboo.insert(s.to_string());
        taboo.insert(s.to_string());
        taboo.insert(s.to_string());
        taboo.insert(s.to_string());
        taboo: &HashSet<String>,
        taboo: &HashSet<String>,
        Term::Con(c, args) | Term::Def(c, args) => {
        Term::Def(d, args) => d.is(sig::LEVEL) || any(args),
        Term::Def(d, args) => {
        Term::Lam(_, _, b) => not_printed(b),
        Term::Lam(_, _, b) => same_parameters(q, pars, b, depth + 1, uniform),
        Term::Lam(_, _, b) => term_refs(b, out),
        Term::Lit(syntax::Literal::Name(q)) => out.push(q.clone()),
        Term::PatLam(clauses, args) => {
        Term::PatLam(clauses, args) => {
        Term::PatLam(cs, args) => {
        Term::Pi(a, _, b) => {
        Term::Pi(a, _, b) => {
        Term::Pi(a, _, b) => {
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
        Term::Sort(syntax::Sort::Set(t) | syntax::Sort::Prop(t)) => term_refs(t, out),
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => all(args, uniform),
        Term::Var(_, args) | Term::Con(_, args) | Term::Meta(_, args) => any(args),
        Term::Var(_, args) | Term::Meta(_, args) => {
        text,
        text,
        text.push_str("\n\n");
        text.push_str(&d.text);
        text.strip_prefix(file)
        top_level: bool,
        true => module.replace('.', ALIAS_DOT),
        uniform
        use crate::names::Names;
        use crate::names::Names;
        use crate::names::Names;
        use crate::names::{Names, subscript};
        use crate::syntax::db;
        use crate::syntax::Literal;
        use crate::syntax::QName;
        use crate::syntax::Term;
        use crate::syntax::{Arg, Pattern, Sort};
        use crate::syntax::{Defn, Pattern, db};
        use crate::syntax::{Pattern, db};
        use std::collections::HashSet;
        use super::alpha_normal;
        use super::trunc::Trunc;
        use super::use_group;
        use super::{alias_of, before_a_dot};
        use super::{Emitter, Library};
        use super::{Emitter, Library};
        use super::{Emitter, Library};
        use super::{Emitter, Library};
        use super::{override_still_applies, sig_line};
        v: usize,
        value,
        while doms.len() < want {
        while let (true, Term::Pi(a, _, b)) = (level.len() < *pars, &**ty) {
        while let Some(r) = refs.pop() {
        while let Some(v) = stack.pop() {
        with_holes,
        word == "data"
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
        {
        || !theirs.ends_with(last)
        || theirs.len() < first.len() + last.len()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if k > 0 && toks[k - 1] == "{" && w[0].starts_with('-') {
        } else if let Some(f) = em.fields.get(q) {
        } else if record_constructor {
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        }];
        }];
      )
      D a
      | i = 0 ↦ (
      | i = 1 ↦ record {
      }
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (!other).then_some((*file, *hash))
    ("Agda.Builtin.Bool", 4305008439024043551),
    ("Agda.Builtin.Cubical.Glue", 7945666106491407111),
    ("Agda.Builtin.Cubical.HCompU", 1341489570009264285),
    ("Agda.Builtin.Cubical.Path", 15786302266282204606),
    ("Agda.Builtin.Cubical.Sub", 5263312265425160269),
    ("Agda.Builtin.Nat", 13537827747504913145),
    ("Agda.Builtin.Sigma", 15581396396021577314),
    ("Agda.Builtin.Unit", 13559399870857524843),
    ("Agda.Primitive", 10880583612240331187),
    ("Agda.Primitive.Cubical", 17266683046914518736),
    ("Cubical.Core.Glue", 18028724283362331725),
    ("Cubical.Core.Primitives", 13768523453856539829),
    ("Cubical.Foundations.Equiv.Base", 10164359873053578920),
    ("Cubical.Foundations.HLevels", 13958750333498793918),
    ("Cubical.Foundations.Prelude", 15283807859016429579),
    (block, imports)
    (x : A)
    ) -> Option<Term> {
    ) -> Option<Term> {
    ) -> Option<Term> {
    ) -> Option<Term> {
    ) -> String {
    ) -> String {
    ) -> Term {
    ) {
    );
    );
    *em.current_locals.borrow_mut() = own.clone();
    // '?' inside a name such as '_≤?_'
    // (an override may bring a module's alias further down than another's group of that module)
    // (and so are the declarations that it passes on from below, and the modules made for those)
    // (and the hub-and-spoke support module's, which a rewritten truncation writes as text: under
    // (binders also keep off the name parts of the operators the module declares or mentions, and
    // (imported names other than data constructors are NOT made taboo: a reference to one that
    // (several names of one module can share their Agda text, where-bound names of different
    // (src/passed.rs). What is left is a group that pass declined, whose holes give its reason, or
    // (the folder of the module's overrides)
    // (the indentation of the head that is being gathered)
    // a binder in scope shadows is qualified instead — Emitter::refer_in. For constructors that
    // A citation is a whole token of the override's non-comment, non-import text naming another
    // A collision is a hole of that declaration.
    // a data parameter spelled 'Sp' the 'Sp' of the generated 'hub : (f : Sp → T Sp) → T Sp' would
    // A function and its lifted helpers are no cycle once the helpers' calls of it are passed in
    // A hand override may cite declarations of this module that Agda's own definition did
    // a hole is a '?' standing alone as a token (possibly against brackets: '{A = ?}'), not a
    // and make each such citation an edge too, so the cited declaration is emitted first —
    // and Prim's constructors, in scope in every module, with those emission can bring in
    // another module, written unqualified, and the other constructors of its type. antt reads a
    // below, which reads the taboo: an import so spelled is then written qualified)
    // binder introductions look like "(name :" and "{name :", and "{ -name :" for a hidden
    // binder that begins with a hyphen, where a space follows the brace (antt.rs 'braced')
    // Binders also avoid every data constructor that this module's declarations mention from
    // binders must avoid the module's own names, the support modules' (which are referred to
    // cannot work, see below, at this cost: a binder's name can then depend on which other
    // constructor. (Prim's Id, refl, J, J', tr and the constructors in scope join the set
    // DECLARATION of the module (constructors and fields are not mapped to their data type); a
    // declarations of the module are in the closure)
    // field that the clause leaves unbound after that field's binder. This is a forecast of what
    // first (by module name) are referred to qualified and left out of the using lists
    // for a function its type only (a system that the type inlines counted in), for a data or
    // from the top: 'typed : mid ≡ mid' (fixtures/cycle-order: a where-helper whose type names
    // functions that call each other.
    // further down, after the import qualification has read it, so that binders avoid them
    // has two characters or more (so '◌∙◌' counts only spelled whole); a token followed by '='
    // holds; a dump made by need has the order in which the walk met the definitions. So the
    // holes, each function of it is printed as its signature and '= ?', and antt reads a file
    // imported names two different modules would bring in under one spelling: all but the
    // Inside a cycle the members stand in the dump's order. Where such a cycle stays a group of
    // is a label or a definition site ('{A = …}', 'record { fun = … }'), never a citation.
    // its sibling) must come after 'mid'. A whole dump has the source's order, where that
    // library name spelled so is imported where used, shadowing Prim's, and must stay
    // line of its own above its first group. No line is written twice
    // M's alias: Emitter::qualified) and stay out of the group, the rest are listed; a module some
    // mean the parameter. Like the list above this one stands BEFORE the import qualification
    // members are put in an order in which what each one PRINTS names only members before it:
    // mixfix name is also cited by its longest part when that part
    // name of which is written qualified in what follows is brought in under its alias, by a
    // name spelled like one of them is used qualified
    // names spelled like this module's own are written qualified where they are used (through
    // not (a support lemma emitted later, a sibling's private helper): read the override files
    // of the taboo names, '◌r◌' giving 'r': antt refuses a variable spelled like one)
    // order stands among those that are free to come next, and where the printed texts
    // own, those its 'use' groups bring in bare, those of the overrides' 'use' lines, Prim's.
    // parents: the identifier tells them apart, and the order must not be the map's)
    // pattern variable spelled like a constructor in scope as that constructor, and there is no
    // Prim's other built-ins are for binders to avoid only (past the qualification above: a
    // record type, which is printed whole, its constructors' and fields' types too. The dump's
    // record) are compared with the data constructors now known to be in scope: the module's
    // reference to qualify there. Agda makes such names: it calls the variable for a hidden
    // reported and left to fail in scope rather than turn both declarations into cycle holes.
    // Tarjan's SCC, then emit SCCs in dependency order (a DFS post-order is already that)
    // that holds it
    // the data constructors those lists bring into scope under their bare names
    // the declaration that holds a name
    // The forecast can miss a constructor that only emission brings in (a definition unfolded on
    // the module will import; a check after emission (below) reports what it can of the rest.
    // the reference instead
    // the way), and it does not see the import lines of a hand-written override. So the pattern
    // themselves go round, for all that is left (antt then says which name is not in scope).
    // this module's own top-level names (declarations and their constructors): an imported
    // truncation gets
    // unless it would close a cycle with the edges so far (Agda's and earlier overrides'),
    // unmentioned: the naturals' (a literal is printed through them) and the two a rewritten
    // unqualified)
    // unqualified) and, of Prim's built-ins (open in every module), the two the translator itself
    // uses unqualified, Unit and tt — 'tt' as a pattern variable would be read as Unit's
    // variables that were recorded as printed (Emitter::pattern_vars: most, not all printers
    // what the passes before emission did to a definition is said on every row of the declaration
    // which keeps the strongly connected components exactly Agda's; a refused citation is
    // without any import being qualified.) Capture of the other imported names is prevented at
    /// 'cl' (whose own projection stands at 'p0'), are reduced here first, by its own clauses, and
    /// 'local' of 'module' written qualified: through the module's alias ([`alias_of`]). A
    /// 'name_taken'; with 'top_level_only', a name invented for a where block does not count
    /// 't' as the definition 'g' eliminated — 'g ā .f b̄ .h …' — when it is one, with at least
    /// 'top_level': it names a definition printed at the module's top level. The names of the
    /// (A file's private module has the file's alias: no module names both.)
    /// (Emitter::support_ex records them as it writes them)
    /// (fold.rs) the function declaration being rendered and the pattern λs folded into
    /// (main.rs sets them from the passes' reports)
    /// (Names::any_spelled), or a name invented so far for this declaration (a helper's or a
    /// (projection or absurd patterns). A small first-order evaluator over dump terms with two
    /// (src/passed.rs) a function whose helpers call it and could not be rewritten, and why
    /// (src/passed.rs) the helpers whose calls of their parent are passed to them
    /// (unlift.rs) plan_infinitary's plans, by function
    /// (what 'invent_family' asks).
    /// --qualified-labels: a field's label is written with its record's module and name before
    /// .fst' standing for the 'a' that clause defines it as), in a later field using an earlier
    /// `Bool→Type* false` or `⊎Path.Cover (inl a) (inr b)` to decide what an absurd pattern
    /// `stem`, `stem'`, `stem''`, …: the candidates for a name that is primed when taken.
    /// A constructor pattern of a record type (irrefutable; match_pat reads it through the
    /// a constructor's arguments, antt nowhere, so that parameter and all after it are printed as
    /// a hand-written override stands in its place
    /// A listed constructor that has NO entry (its file's dump is not among those emitted) is kept
    /// a local that is a term binder) is written by its whole path. For a name that is being declared antt reads no such
    /// A module's alias, and the words through which a text may mention one.
    /// A name for something the emitter makes itself: the first of 'candidates' that is not
    /// A name of antt's built-in module Prim ('Unit', 'tt'), which is open in every module:
    /// A name of the support module (an interval filler, a path type, Σ) as it is written here,
    /// accumulators for the declaration being emitted
    /// again — so such redexes OF THE DEFINITION BEING EMITTED, met in the body of its clause
    /// Agda reduces a copattern definition eliminated as on one of its clauses' left-hand
    /// Agda variable's name can be spelled like one (names.rs sanitize_binder). (The
    /// allows it; the projection reduces) is spelled 'self-f' instead of a reference to the
    /// allows one name for a module in a file. A named module of an Agda file goes by its last name, where that is free.
    /// already has as many; fewer than 'want' where the result type cannot be unfolded that far.
    /// and a projection of a constructor term ι-reduces regardless), and enough arguments are
    /// and how to regenerate it
    /// antt's copy computes to, and antt's records all have η;
    /// applied to constructor-headed arguments ι-reduces — Agda's own reduction, which antt
    /// are passed on to the hypothesis
    /// argument's projections — for an η-record exactly Agda's record-pattern translation; for a
    /// arguments its left-hand side binds — so that 'R.f (g x̄)' inside a later field (Agda
    /// As 'refer', from inside a term: an imported name that a binder in scope shadows is
    /// at each rendering of a function (decl::emit; nothing is invented for another kind of
    /// before its use; where the needs go round, what is left keeps its order.
    /// belong to other files (re-exports), which 'goOwn' does not render.
    /// by a type of its own file alone: not by a copy of another file, even one that prints under
    /// Callers may rely on its binder types, its binder count and its Level and Dropped slots;
    /// cannot perform on an applied un-annotated λ). A pattern λ's clause telescope binds only
    /// capture it. One of the module's OWN
    /// chosen), when no clause matches, or for clause shapes this matcher does not read
    /// clause whose patterns are variables or record-constructor patterns (read through the
    /// clause whose whole left-hand side matches a prefix of the spine gives its right-hand
    /// clause's own — that is the where-bound 'self-f' by name (decl.rs copattern_fields), and
    /// conservatively so: Agda splits copattern clauses on the projection before any argument,
    /// constructors hub and spoke of a rewritten truncation are fixed spellings, not
    /// copattern definition's 'self-f'). All are noted in 'invented' (not as top-level
    /// Could antt read the bare 'name', where 'cx' stands, as something nearer than an import?
    /// could mean? One of the module's own names ('taboo': emit_module's set, or a context's
    /// could not even be stated (its type did not translate): emitted as a comment only
    /// data constructor → (data type, number of parameters)
    /// decl.rs copattern_fields sets it
    /// declaration) and rolled back with an abandoned rendering (fold.rs Snapshot); the
    /// declarations emitted so far), a definition in the dumps given to the run, which is all
    /// definition being defined
    /// definition's name is checked against all of them; a where block's names only against
    /// definition's where block come from here. Each holds a '-', so no binder made from an
    /// definitions (decl.rs copattern_fields): g's name and the printed patterns of the explicit
    /// definitions). Returns the prefix 'word-'.
    /// different names.
    /// dumps), whose constructor and literal patterns the arguments match syntactically, with
    /// eliminates, and Emitter::level, reading `ℓ-maxList (ℓ₁ ∷ … ∷ [])`; a term that needs
    /// emitter unfolds nothing it cannot see through syntactically.
    /// emitter writes itself; checked against the constructors the module ends up with in
    /// Emitter::invent and invent_family against adversarial spellings: whatever is spelled
    /// Emitter::new's owner of a constructor that two data types list: the one its own entry
    /// Emitter::uniform_pars, on hand-made entries: 'c : D … → D p̄' for each type D.
    /// every name that gets an antt declaration (units, their constructors and fields)
    /// filler with the real type ('rev {A = Pushout f g} …') instead of the constructor's own
    /// folds inside the two definitions a fold would make self-referential)
    /// for a field, how antt projects it ('.fun')
    /// for members of cycles that stay holes, why
    /// function, data, constructor, record, record-constructor, field, postulate or primitive
    /// generated constructors hub/spoke must be imported with them
    /// given, its body at those arguments (further arguments re-applied). None otherwise — the
    /// hand-written replacements: overrides/<Module>/<local>.antt
    /// helper definitions (a folded λ's, a split's, a pointwise function's) and of a copattern
    /// helper definitions, a where block's names), with whether each is a definition of the
    /// helper the emitter made counts; antt reads it from where it is declared on, and this
    /// How many of the data type q's leading Agda parameters stay parameters. One stays if, wherever q
    /// hub/spoke-rewritten data types the declaration being emitted pattern-matches on: their
    /// Implicit/Explicit can differ from sig(), which q is printed with.
    /// imported modules (or an import and the support module) spell them alike
    /// imported names that must be written qualified in the module being emitted because two
    /// in the implicit arguments it infers for a sibling clause ('fiber-map-× f a c .fun z .fst
    /// indices (README, "Translation rules"). All stay if antt's text has no place for something of
    /// induction hypothesis — a recursive call through that field becomes the hypothesis
    /// inventions: trunc.rs.)
    /// Is 'name' already the spelling of something that the text of the declaration at hand
    /// Is the imported name 'q' written qualified all through the module being emitted?
    /// Is this name of the file its text says: false for a name that reads like a name of one
    /// Is this record constructor/type the builtin Σ (emitted structurally)?
    /// Is this the definition that Agda's built-in modules or the cubical library call 'text'?
    /// it (an hcomp's/hfill's type argument, for its tubes and cap), with the context depth it
    /// it, so that a label alone says which record it belongs to (term.rs field_local)
    /// its pattern variables instantiated from the arguments. None when an argument a clause
    /// its patterns' variables; indices past it are the enclosing context's, which 'subst'
    /// its record's declaration) and where a local is so spelled. Binders step aside from the
    /// library (shim) names used, e.g. "rev", "PathP": imported from the support module
    /// like the next candidate, and whichever of two inventions comes first, the two get
    /// lowers by the telescope's length, so the reduct lives where the application did.
    /// match_clauses over an elimination spine with projections (see reduce_own_redexes).
    /// Merge another dump. A later dump does not overwrite, except that its word on a function's
    /// module's top level. Every invention is written into them and checked against them, so
    /// must be of that very file.
    /// must inspect is not constructor-headed (the application is stuck, so no clause may be
    /// name in that block's '-- @generated' line, which is what 'prune' keeps or drops
    /// names its clauses' pattern variables were printed under (those the printers recorded)
    /// names pattern variables were printed under, as far as the printers record them (decl.rs
    /// names that a nearer name of the output's term scope shadows (a name in Cx::reserved, or
    /// names this is asked about (emit_module's taboo), so such a local is one that cannot be
    /// names used from the hub-and-spoke support module (trunc.rs)
    /// names, in either order of the entries (a module-application copy that is left as Agda
    /// names_before_uses: the given order stands where nothing asks otherwise; a name comes
    /// never where Agda would not: the spine is matched against each clause's patterns in source
    /// no-eta record harmless: a caller either asks where Agda had already reduced, or asks what
    /// Note a reference to a named definition (for the import lists) and return its antt
    /// Notes that the declaration at hand went through the rewriting 'tag' (one of the tags
    /// occurs in a constructor's type, its argument there is that parameter's own variable, and the
    /// of 'Cmp (List A)', which q's clauses may match too; the declared signature where that
    /// of 'KNOWN_FILES' and carries another file's hash. Every place that knows a definition by
    /// of the N that A.agda's module B declares: both types print as A.B.N.T).
    /// one at other arguments (a 'leftInv' by J over 'inv (e x') (fun (e x') …)'). The
    /// one projection in the spine (a plain application of g is not this function's business).
    /// one row of emit-names.tsv for each Agda name that has its antt name in this module
    /// One δ-step of a definition applied to arguments: when f is a function with exactly one
    /// One δ-step of a definition BY PATTERN MATCHING: the first clause, in Agda's source
    /// only as far as needed to show 'want' binders: 'Cmp A → Cmp (List A)' gains the two binders
    /// order (first match wins, as Agda's own clause compilation guarantees for the clauses it
    /// order (variables and forced patterns bind; a projection pattern wants that same
    /// overrides found but not applied because their signature went stale (emit fails then)
    /// path: the result is then "?", antt's hole, and a
    /// pattern, the cases of an inline pattern-matching λ in term.rs, the left-hand sides the
    /// principal argument stands where an older agda2antt's dump, read first, has none.
    /// private definitions for it so far
    /// projection; a constructor or literal pattern wants that constructor or literal and is
    /// projections).
    /// q's signature with its declared result type unfolded (unfold_once, at most eight steps)
    /// qualified name inside a hand-written override's text is the author's to write so too: antt
    /// qualified where something nearer is spelled so ('shadowed').
    /// real computation is simply not unfolded.
    /// reason is pushed onto 'holes'. Callers that only want the reference noted use 'refer'.
    /// Record a hole and return the placeholder expression.
    /// recorded for the module's import line. The using list brings it in bare; where
    /// reference to 'self-fun' is recursion, and `e x'` for another x' is the whole definition
    /// renamed: a hidden argument's label.
    /// rewrite, with the reason: printed as holes
    /// same holds of all before it. 'all : Fm (σ ∷ Γ) → Fm Γ' has something else. Agda allows that in
    /// says yes for the whole module), where the emitter has reserved the name (a field inside
    /// scope, emit_module)
    /// shows it can list the original's constructor, with another number of parameters).
    /// side under the rest of the spine (redexes inside that right-hand side are not revisited:
    /// sides — 'Iso.inv (e x) y' by the clause 'Iso.inv (e x) y = t' — wherever it meets one:
    /// something nearer is spelled so ('shadowed') it is written qualified, as 'refer_in'
    /// spelled qualified (through the module's alias) so the binder cannot
    /// spelling from module 'from'.
    /// stuck on anything else, which stops the search, since Agda would not look past it —
    /// taken ('name_taken'), noted in 'invented' so that the next invention sees it.
    /// term under 'd' binders past the clause telescope), repeated while it applies (bounded).
    /// that an import can bring
    /// that generated modules import from (main.rs sets it from --support)
    /// that it does not matter which of two inventions happens first ('invent'). A
    /// that tools/agda2antt/README.md lists for emit-names.tsv).
    /// the Agda qualified name, as the dump has it
    /// The builtin Σ's constructor (Agda's _,_), if the library dumped it.
    /// the clause's own left-hand-side arguments projected at a field that comes before the
    /// the declarations that overrides leave out (modules.rs)
    /// the definition decl::emit is printing (term.rs fold_refl_composite unfolds rather than
    /// the definitions whose argument lists the uncurry pass and the with pass changed
    /// the dotted name of the hand-written support module (PathP, ◌≡◌, the interval fillers)
    /// the function, and for each recursive field of the case's constructor the name of its
    /// the functions whose clause does not line up with their type and that dropped.rs could not
    /// the local names the module being emitted declares
    /// the motive takes the arguments after position k too: a call's are not checked there and
    /// the named modules (modules.rs) that the module being emitted writes by their last names, 'S.x'
    /// The names 'word-m' for every 'm' of 'members', where 'word' is the first of 'words' for
    /// The names of a bounded dump's '(elsewhere ["Q.name" I H])' records: seeds of the root that
    /// the names the emitter has invented so far while rendering the declaration at hand (its
    /// The qualified name must read so, and where 'text' lies in one of 'KNOWN_FILES' the name
    /// the rewritings the declaration at hand went through so far, by short tags ('fired'):
    /// the rewritings the declaration went through ('Emitter::fired'), in alphabetical order
    /// The signature of a defined name (cached).
    /// the spelling of the declaration that holds it (itself, its data type or its record): the
    /// the text of its name asks this too ('is', or 'genuine' beside a table or a match of texts).
    /// the top-level ones, since two where blocks of one declaration may share names. Emptied
    /// the type (see the comment before the return). 0 for what is no data type.
    /// the type the term being rendered is checked against, when an enclosing construct states
    /// the very name the original has ('module N = Z.B.N a using (one)' inside a file A/B.agda,
    /// The whole path, which no nearer name hides and which needs no 'use' line.
    /// they print as before). One kind of redex is LEFT: the definition at
    /// this matcher reads left to right and then leaves the term as written), and the first
    /// top-level ones join 'current_locals' when the function is done.
    /// unfold_match on a clause list directly (an inline pattern λ
    /// unfolding it would only copy that field's body into every use. Bottom-up over 't' (a
    /// unknown parameters ('Pushout _ _', which antt cannot always solve)
    /// users: absurd_scrutinee (decl.rs), looking through TYPE-level definitions such as
    /// was captured at — so a constructor applied at an interval expression can annotate its
    /// what emit-names.tsv's sixth column says of it. Rolled back with an abandoned rendering.
    /// what every generated module says of itself under its first line: what it was made from
    /// what the where block's names begin with: `self-` or a primed `self'-`; empty until
    /// where block's).
    /// where other files find it
    /// where-bound fields antt gets instead do not reduce that way — inside 'self-fun' a
    /// which none of them is taken: for a where block that names its members by one word (a
    /// which of the converter's rewritings its rendering went through ('Emitter::fired')
    /// while printing a data declaration: its own sort takes no level arguments inside it
    /// while translating the cases of a function rewritten to one 'elim' (decl.rs trunc_elim):
    /// while translating the fields of a copattern definition g as where-bound 'self-f'
    /// whole, hole, inline, skipped or override ('prune' turns a row to pruned later)
    /// widening of it; 'current_locals': the same names and the helpers made for the
    /// writes an import.
    /// Yes where the module has a declaration of its own so spelled (a where-helper or a
    : Type 0 where
    ]
    ] {
    a
    a
    adj
    adj: &mut [Vec<usize>],
    App(crate::syntax::Arg<Rc<Term>>),
    args.push(arg(Visibility::Visible, t));
    d,
    dir: &std::path::Path,
    e
    em.ctors
    em.lib
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    fn a_bound_name_before_a_tuples_comma_is_renamed_like_any_other() {
    fn a_constructor_two_types_list_belongs_to_the_one_its_entry_names() {
    fn a_constructor_without_an_entry_is_kept_by_a_type_of_its_own_file_alone() {
    fn a_copattern_definitions_own_redexes_reduce_by_its_clauses() {
    fn a_cycle_s_members_are_placed_names_before_uses() {
    fn a_formatted_override_still_matches_the_spaced_line_the_translator_generates() {
    fn a_formatted_overrides_body_follows_its_marker_directly() {
    fn a_header_note_wraps_at_the_width_of_a_line() {
    fn a_known_name_is_told_by_its_file_as_well_as_its_text() {
    fn a_qualified_name_goes_through_its_modules_alias() {
    fn a_record_pattern_matches_any_argument_through_the_projections() {
    fn alias(&self, module: &str) -> String {
    fn an_invented_name_is_never_the_spelling_of_anything_else() {
    fn an_override_may_fill_a_generated_signatures_holes_and_nothing_else() {
    fn an_override_s_use_line_is_read_in_every_shape() {
    fn entry(name: QName, ty: Term, defn: Defn) -> Entry {
    fn hid(t: Rc<Term>) -> Arg<Rc<Term>> {
    fn match_clauses_fuel(
    fn match_clauses_spine(
    fn never_bare(&self, q: &QName) -> bool {
    fn own_spine(&self, g: &QName, t: &Term) -> Option<Vec<Elim>> {
    fn pat(p: Pattern) -> Arg<Pattern> {
    fn q(name: &str, idx: u64) -> QName {
    fn reaches(adj: &[Vec<usize>], from: usize, to: usize) -> bool {
    fn shadowed(&self, name: &str, cx: &cx::Cx) -> bool {
    fn strong(
    fn taken(&self, name: &str, taboo: &HashSet<String>, top_level_only: bool) -> bool {
    fn the_constructor_lists_match_their_sources() {
    fn the_first_matching_clause_wins_and_a_stuck_one_stops_the_search() {
    fn the_parameters_that_stay_parameters() {
    fn unfold_match_fuel(
    fn v(i: usize) -> Rc<Term> {
    fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
    fn what_the_formatter_broke_in_an_override_is_read_as_one_line() {
    fn whole_path(&self, module: &str, local: &str) -> String {
    for (i, &c) in bytes.iter().enumerate() {
    for (i, local) in locals.iter().enumerate() {
    for (i, q) in in_module.iter().enumerate() {
    for (k, w) in toks.windows(2).enumerate() {
    for (local, q) in imported_ctors {
    for (m, names) in &imports {
    for (members, cyclic) in &comps {
    for (q, _, unit) in &mine {
    for (q, cyclic) in &units {
    for (q, n, unit) in &mine {
    for c in ["Agda.Builtin.Nat.Nat.zero", "Agda.Builtin.Nat.Nat.suc"] {
    for c in cs {
    for d in &decls {
    for d in &mut decls {
    for d in decls.iter().filter(|d| d.skipped.is_none()) {
    for line in &extra_imports {
    for line in &header {
    for line in comment_lines(&em.provenance) {
    for line in text
    for line in text.lines() {
    for line in text.lines() {
    for p in &pieces[1..pieces.len() - 1] {
    for passed in &passes {
    for q in &em.lib.order {
    for q in declared() {
    for q in declared() {
    for s in [
    for s in ["Id", "refl", "J", "J'", "tr"] {
    for s in PRIM_CONSTRUCTORS
    for s in trunc::SUPPORT_NAMES {
    for v in 0..n {
    for word in text.split_whitespace() {
    fuel: usize,
    header.extend(extra_imports.iter().cloned());
    if !support.is_empty() {
    if !support2.is_empty() {
    if !theirs.starts_with(first)
    if let Some((d, _)) = em.ctors.get(q) {
    if let Some(dir) = &em.overrides
    if let Some(dir) = &em.overrides {
    if let Some(f) = em.fields.get(q) {
    if line.len() > 2 {
    if pieces.len() == 1 {
    in_module: &[QName],
    let (file, hash) = KNOWN_FILES
    let (first, last) = (pieces[0], pieces[pieces.len() - 1]);
    let (mut idx, mut low, mut on, mut stack) =
    let (mut lines, mut head) = (Vec::<String>::new(), None);
    let _ = writeln!(
    let alias_line_of = |line: &str| -> Option<String> {
    let alias_of = |m: &str| em.alias(m);
    let all = |args: &[syntax::Arg<Rc<Term>>], uniform: &mut usize| {
    let any = |args: &[syntax::Arg<Rc<Term>>]| args.iter().any(|a| not_printed(&a.value));
    let arg = |visibility, value| Arg {
    let block = format!(
    let body: String = body
    let by_unit: HashMap<&QName, &Decl> = decls.iter().map(|d| (&d.name, d)).collect();
    let bytes = ours.as_bytes();
    let closes = |c: u8| c.is_ascii_whitespace() || b")}],".contains(&c);
    let declared = || units.iter().map(|(q, _)| q).chain(&passed_on);
    let folder = names.found_in(module);
    let Import::Names(module, names) = Import::read(line)? else {
    let in_module = module_units(em, module);
    let index: HashMap<QName, usize> = in_module
    let is_a_head = |line: &str| {
    let line = line.strip_prefix("abbrev ").unwrap_or(line);
    let line = line.trim_start();
    let lines_of = |m: &str, names: &mut dyn Iterator<Item = &str>| -> Vec<String> {
    let listed = names.into_iter().map(|item| match item.split_once(" as ") {
    let locals: HashSet<String> = in_module
    let locals: Vec<Option<String>> = in_module
    let longest = name.split(HOLE).max_by_key(|s| s.chars().count());
    let lookup = |t: &str| names.iter().position(|n| n == t).map(|k| format!("#{k}"));
    let mine: Vec<(&QName, &crate::names::Named, QName)> = em
    let module = em.names.found_in(module);
    let mut adj = needs(em, &in_module);
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); in_module.len()];
    let mut args: Vec<Arg<Rc<Term>>> = (0..npars)
    let mut bare_ctors: BTreeSet<String> = BTreeSet::new();
    let mut body = String::new();
    let mut comps: Vec<(Vec<QName>, bool)> = Vec::new();
    let mut counter = 0;
    let mut cur = ty;
    let mut decls: Vec<Decl> = Vec::new();
    let mut extra_imports: Vec<String> = Vec::new();
    let mut header: Vec<String> = Vec::new();
    let mut hole_notes = Vec::new();
    let mut imported_ctors: Vec<(String, QName)> = Vec::new();
    let mut imports = Vec::new();
    let mut imports: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut left: Vec<usize> = (0..n).collect();
    let mut line = String::from("--");
    let mut n = 0;
    let mut names: Vec<String> = Vec::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut out: Vec<(&QName, &'static str)> = names
    let mut out: Vec<(QName, bool)> = Vec::new();
    let mut override_text: HashMap<String, String> = HashMap::new();
    let mut own: HashSet<String> = parts_seen.iter().map(|m| last(m).to_string()).collect();
    let mut parts: HashSet<String> = HashSet::new();
    let mut pass_tags: HashMap<&QName, BTreeSet<&'static str>> = HashMap::new();
    let mut pieces: Vec<&str> = Vec::new();
    let mut placed: Vec<usize> = Vec::new();
    let mut qualified = BTreeSet::new();
    let mut refs: Vec<QName> = Vec::new();
    let mut rest = &theirs[first.len()..theirs.len() - last.len()];
    let mut rows = Vec::new();
    let mut seen: HashSet<QName> = HashSet::new();
    let mut seen_lines = HashSet::new();
    let mut skipped = 0;
    let mut start = 0;
    let mut support2: BTreeSet<&'static str> = BTreeSet::new();
    let mut support: BTreeSet<&'static str> = BTreeSet::new();
    let mut taboo: HashSet<String> = own.clone();
    let mut text = String::new();
    let mut with_holes = 0;
    let mut words: HashSet<&str> = HashSet::new();
    let n = in_module.len();
    let names = em.names;
    let names = name_rows(em, module, &decls);
    let opens = |c: u8| c.is_ascii_whitespace() || b"({[".contains(&c);
    let other = OTHER_FILES
    let parts = operator_parts_in_scope(em, module);
    let parts_of_taboo: Vec<String> = taboo
    let parts_seen: Vec<&str> = names.parts_seen_in(module).collect();
    let passed_on: Vec<QName> = (parts_seen.iter().flat_map(|part| module_units(em, part)))
    let passes = names.passed_on(module);
    let Some((path, listed)) = use_group(line) else {
    let Some(module) = library.module_at(path) else {
    let source = match units.first().and_then(|(q, _)| names.get(q)) {
    let support_module = em.support_module.as_str();
    let toks: Vec<&str> = line.split(' ').collect();
    let under = |file: &str| {
    let unit_of_name = |q: &QName| -> QName {
    let units = ordered_units(em, module);
    let words = text.split(|c: char| c.is_whitespace() || "(){}[],;@".contains(c));
    line.strip_prefix("pub ").unwrap_or(line)
    lines.join("\n") + "\n"
    match &e.defn {
    match &e.defn {
    match (theirs.map(alpha_normal), ours.map(alpha_normal)) {
    match module.contains('.') {
    match p {
    match p {
    match t {
    match t {
    match t {
    module: &str,
    ModuleOut {
    n
    No,
    out
    out
    out
    out.extend(words.filter_map(|word| Some(word.split_once('.')?.0)));
    out.iter().any(|r| r == q)
    out.sort_by(|a, b| a.0.text.cmp(&b.0.text));
    p: &crate::syntax::Pattern,
    parts
    pieces.push(&ours[start..]);
    placed
    placed.extend(left);
    Proj(QName),
    pub agda: String,
    pub args: Vec<Option<String>>,
    pub calls_passed_in: HashSet<QName>,
    pub clause_refused: HashMap<QName, String>,
    pub ctors: HashMap<QName, (QName, usize)>,
    pub current_data: RefCell<Option<QName>>,
    pub current_def: RefCell<Option<QName>>,
    pub current_locals: RefCell<HashSet<String>>,
    pub cycle_reason: RefCell<HashMap<QName, String>>,
    pub declared_in: String,
    pub declined: HashMap<QName, String>,
    pub decls: usize,
    pub dropped: HashSet<QName>,
    pub elim_on: RefCell<HashSet<QName>>,
    pub emitted: HashSet<QName>,
    pub entries: HashMap<QName, Entry>,
    pub expect: Vec<Option<String>>,
    pub expected: RefCell<Option<(Rc<Term>, usize)>>,
    pub f: QName,
    pub fields: HashMap<QName, FieldInfo>,
    pub fields: Vec<QName>,
    pub fn elsewhere(dump: &str) -> R<Vec<QName>> {
    pub fn entry(&self, q: &QName) -> Option<&Entry> {
    pub fn fired(&self, tag: &'static str) {
    pub fn genuine(&self) -> bool {
    pub fn hole(&self, why: impl Into<String>) -> crate::antt::Ex {
    pub fn invent(
    pub fn invent_family(
    pub fn is(&self, text: &str) -> bool {
    pub fn is_record_pattern(&self, p: &crate::syntax::Pattern) -> bool {
    pub fn is_sigma(&self, record: &QName) -> bool {
    pub fn match_clauses(
    pub fn merge(&mut self, other: Library) {
    pub fn name_taken(&self, name: &str, taboo: &HashSet<String>) -> bool {
    pub fn new(lib: &'a Library, names: &'a Names, force_explicit: bool) -> Emitter<'a> {
    pub fn parse(dump: &str) -> R<Library> {
    pub fn prim_ex(&self, name: &'static str, cx: &cx::Cx) -> crate::antt::Ex {
    pub fn primed(stem: &str) -> impl Iterator<Item = String> + '_ {
    pub fn qualified(&self, module: &str, local: &str) -> String {
    pub fn reduce_own_redexes(
    pub fn refer(&self, q: &QName, from: &str) -> String {
    pub fn refer_in(&self, q: &QName, from: &str, cx: &cx::Cx) -> String {
    pub fn sig(&self, q: &QName) -> Option<Rc<Sig>> {
    pub fn sig_unfolded(&self, q: &QName, want: usize) -> Option<Rc<Sig>> {
    pub fn sigma_con(&self) -> Option<QName> {
    pub fn support_ex(&self, name: &'static str, cx: &cx::Cx) -> crate::antt::Ex {
    pub fn unfold_match(&self, f: &QName, args: &[crate::syntax::Arg<Rc<Term>>]) -> Option<Term> {
    pub fn unfold_once(&self, f: &QName, args: &[crate::syntax::Arg<Rc<Term>>]) -> Option<Term> {
    pub fn uniform_pars(&self, q: &QName) -> usize {
    pub fold: RefCell<fold::State>,
    pub force_explicit: bool,
    pub g: QName,
    pub hole_notes: Vec<(String, Vec<String>)>,
    pub holes: RefCell<Vec<String>>,
    pub holes: Vec<String>,
    pub hyps: std::collections::HashMap<String, String>,
    pub identifier: String,
    pub index: usize,
    pub invented: RefCell<BTreeMap<String, bool>>,
    pub k: usize,
    pub kind: &'static str,
    pub later: bool,
    pub lib: &'a Library,
    pub module: String,
    pub module: String,
    pub name: QName,
    pub names: &'a Names,
    pub names: Vec<NameRow>,
    pub npars: usize,
    pub order: Vec<QName>,
    pub overridden: bool,
    pub overrides: Option<std::path::PathBuf>,
    pub passes_on: bool,
    pub paths: BTreeSet<&'static str>,
    pub paths: RefCell<BTreeSet<&'static str>>,
    pub paths: Vec<&'static str>,
    pub pattern_vars: BTreeSet<String>,
    pub pattern_vars: RefCell<BTreeSet<String>>,
    pub plans: RefCell<HashMap<QName, unlift::Plan>>,
    pub prefix: String,
    pub projection: Option<String>,
    pub provenance: String,
    pub qualified_labels: bool,
    pub qualify: RefCell<HashSet<QName>>,
    pub rec_hyps: RefCell<Option<RecHyps>>,
    pub record: QName,
    pub records: HashMap<QName, RecordInfo>,
    pub refs: RefCell<BTreeSet<QName>>,
    pub self_record: RefCell<Option<SelfRecord>>,
    pub skipped: Option<String>,
    pub skipped: usize,
    pub stale_overrides: std::cell::Cell<usize>,
    pub state: &'static str,
    pub support2: RefCell<BTreeSet<&'static str>>,
    pub support: RefCell<BTreeSet<&'static str>>,
    pub support_module: String,
    pub text: String,
    pub text: String,
    pub uncurried: HashSet<QName>,
    pub unit: String,
    pub used: HashSet<String>,
    pub with_holes: usize,
    pub with_reordered: HashSet<QName>,
    q.clone()
    rows
    rows.sort_by(|a, b| (&a.agda, &a.identifier, &a.unit).cmp(&(&b.agda, &b.identifier, &b.unit)));
    short_modules: RefCell<HashSet<String>>,
    sigma: &mut [Option<Rc<Term>>],
    sigs: RefCell<HashMap<QName, Rc<Sig>>>,
    Some((module, listed.collect()))
    std::fs::read_to_string(file)
    Stuck,
    t: &Rc<Term>,
    taboo.extend(parts);
    taboo.extend(parts_of_taboo);
    Term::Def(f.clone(), args)
    term_refs(&e.ty, out);
    term_refs(&e.ty, out);
    term_refs(t, &mut out);
    text.lines()
    text.push('\n');
    text.push('\n');
    toks.iter()
    true
    use crate::names::Names;
    use crate::syntax::{
    use crate::syntax::{Arg, ArgInfo, Visibility};
    use crate::syntax::{Literal, Pattern};
    use std::collections::HashMap;
    use std::rc::Rc;
    use super::fills_holes;
    use super::{Emitter, Library};
    while let Some(pos) = left
    while let Some(r) = refs.pop() {
    while let Term::Pi(_, _, b) = cur {
    words
    words.contains(name) || longest.is_some_and(|s| s.chars().count() >= 2 && words.contains(s))
    Yes,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
    };
    };
    → B [
  a, b,
  c :
  c : D a
  c,
"
";
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
) -> M {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The emitter: from the dumped definition table to antt modules.
/// 'ours' with each '?' standing for any text: does 'theirs' match it? (The pieces between the
/// 'text' as comment lines broken at spaces, of at most 100 columns unless one word is longer.
/// 'use L.A.B.C as A⋅B⋅C', then 'A⋅B⋅C.x'. antt's 'use L.A.B.C' brings the last part alone, 'C', and a
/// (main.rs puts it into emit-summary.txt), since the holes that follow give other reasons.
/// 0..n in an order in which 'needs(i, j)' (i's printed text names j) holds only for a j placed
/// `antt fmt` breaks the long ones, and the translator reads them by the line.
/// `text` with each `use` or `from` line, signature and head of a data type on one line, as it is written where it fits on one:
/// A declaration's first line without the marks in front of it, nor the indentation that it has in a `mutual` block.
/// A line of emit-names.tsv (tools/agda2antt/README.md says what it is for): an Agda name, the
/// A module's emission units in dependency order; members of a reference cycle are flagged.
/// A module's emission units, in the dump's order.
/// A signature line with its explicit and implicit binder names replaced by their positions, so
/// An override file's text as it is spliced into its module: the marker line, then everything
/// and tr, and a pattern variable printed as refl cannot come from any printer.
/// another file (or were dumped by an Agda that hashes module names otherwise), with the file
/// antt name the emitter gave it, and what became of the declaration that holds it.
/// anything but that parameter's variable. 't' stands under the parameters and 'depth' more binders.
/// applied to plain variables takes their names for its own telescope (term.rs pat_lam) — the
/// applied where a constructor or literal is wanted.
/// as for a name of the development being converted).
/// before i, keeping 0..n's own order among those that are free to come next. Where the needs
/// body still follows the marker directly.
/// built-in modules' operators, and the import lines of a hand override.
/// but its `use` and `from` lines (returned apart). `antt fmt` leaves a blank line after them; the
/// call in ordered_units).
/// carry to be that file's own: the longest of 'KNOWN_FILES' that the text lies under. None
/// clause telescope); 'fuel' bounds the δ-steps tried on an argument that is a definition
/// comma tight, the translator spaced, so the two compare equal).
/// compares a name with lies in one of them), each with the module hash that Agda 2.8.0 gives every name declared in it:
/// Comparing locals by NAME is sound because every term-level local of one Cx comes from
/// cubical library: every text the emitter, or the sampler's list of plain data types,
/// Cx::fresh (distinct from all live names and the taboo set, which holds the forced prefix
/// data or record type.
/// definitions and among every definition its entries mention (what a definition inlined at its
/// Do 'words' hold 'name', or the longest part of a mixfix name, if that is two characters or more?
/// Does the term mention definition (or constructor) q?
/// Does the type 't' hold the type of universe levels, or a binder that is irrelevant or erased?
/// each reads like: the emitter takes none of them for the known name, and says so once
/// eliminated argument (arguments and clause patterns both follow the type's telescope, hidden
/// else the file brings in, which is not known yet where a mention is written. A module of one
/// Emit one module of 'library'.
/// every dump. A qualified name's TEXT can be had by a definition of another file: Cubical.agda
/// Every name that an entry's type and definition mention (its constructors and fields by name
/// Files of those libraries that lie under a known file's module path and of which the emitter
/// for a level argument, which is not compared.
/// for a text under none of them, or under one of 'OTHER_FILES' (then the text alone decides,
/// for each explicit argument its left-hand side binds, that argument's printed pattern — None
/// For each of the units, the others among them that Agda's definition mentions.
/// For Emitter::rec_hyps (see there): the function being rewritten, the position of the
/// go round, all that is left keeps its order.
/// holes must occur in order, the first as a prefix and the last as a suffix.)
/// holes, which the override fills in — a signature with a hole is never admitted, so the override
/// hypothesis (None = not checked: a dot pattern there), and field-variable name ↦ hypothesis
/// in, each with the name it is given.
/// is the only way it gets one, and the rest of the line still guards against staleness.
/// it gives them.
/// its record's).
/// knows nothing by name: a name under one of them is not a name of the known file above it.
/// line), with its whitespace collapsed and no space before a comma (`antt fmt` writes a tuple's
/// Lowers 'uniform' to the first of q's 'pars' parameters at which an occurrence of q in 't' has
/// mark (U+22C5) is not antt's dot.
/// Match pattern 'p' against term 't', binding pattern variables into 'sigma' (indexed by the
/// module has one thing under one name: two modules '….Base' would clash with each other, and 'C'
/// name; 'used' collects the hypotheses a case body actually reached, so only those are bound.
/// names and the hypothesis names), and the one place a binder REUSES a name — a pattern-λ
/// of 'Cubical' or of 'Agda'. 'QName::is' asks for both, and so does every table or match of
/// Of a line that lists names: the module's path as the line writes it, and what the list brings
/// One step of an elimination spine: an argument, or a record projection.
/// ones included), the variable names its other arguments must be for a call to be the
/// open in every module. refl is not listed: it joins the binders' taboo with Prim's Id, J, J'
/// own, Agda.agda with a nested Primitive ones that read like Agda's; but those carry the hash
/// part gets the mark at its end: it may declare something of its own name ('use L.Shelf.{Shelf}').
/// texts ('QName::genuine'). Under an Agda whose hashes differed, no name would be known and
/// that collides with a top-level name of the module) compare equal.
/// The antt text of one module, plus accounting.
/// The constructors of antt's built-in module Prim (crates/antt-elab/prelude/Prim.antt), which is
/// The copattern definition being emitted with a where block (see 'self_record'): its name and,
/// The data constructors that a line of an override's header brings into scope, under the names
/// The dump, decoded: every entry by name, in dump order.
/// The files whose names the emitter knows by name (Agda's built-in modules and a few of the
/// The known file that a name of the text 'text' lies in, with the module hash the name must
/// The line of `text` that states `local`'s type (`f : T`, `f {ℓ} : T`, or a data type's head
/// The line that opens each generated declaration block (followed by the declaration's name).
/// The name parts ('if', 'then', 'else' of 'if_then_else_') of the operators among 'module''s own
/// The name under which a module is brought in wherever one of its names is written qualified:
/// The names in 'names' that read like a name of one of 'KNOWN_FILES' and are declared in
/// The ordering edges a module's hand overrides add by citing its other declarations (see the
/// The outcome of matching one pattern against one term syntactically.
/// the output would be full of holes and refusals: loud.
/// the parameters are hidden arguments the emitter never reads, so they stay Unknown.
/// The projection 'f' (of a record with 'npars' parameters) applied to 't', as a dump term:
/// The rows of emit-names.tsv for 'module': every Agda name whose antt name is in it, with
/// the third item of a name in a dump, made from the top-level module's name, so the same in
/// The unit of emission a name belongs to: constructors and fields are emitted with their
/// The words of an override's text that may name a declaration (see the call of override_edges in ordered_units).
/// too): what 'dump --own --closure' follows from one file's dump to the files it needs.
/// two denote the same value.
/// two lines that differ only in the choice of binder names (the translator renames a binder
/// uses mentions counts; so does a name used only qualified). Not covered: the support and the
/// What 'text' writes before a word's first dot: the aliases that it goes through are among these.
/// what became of the declaration that holds it (a constructor's is its data type's, a field's
/// What one emitted declaration produced.
/// What stands for a dot in a module's alias: an alias is one undotted name for antt, and this
/// Whether an override's signature line `theirs` is still the generated one `ours`: equal up to
/// with nested modules Foundations, Equiv and Base declares names that read like the library's
/// with whatever else is spelled so. The whole name is unique, and it does not depend on what
/// α; or, where the generated line has translator holes (`?`), equal everywhere except at the
];
abbrev pub f {ℓ} :
abbrev pub f {ℓ} : (x : A) → B [ i = 0 ↦ (a, b) | i = 1 ↦ record { f = x } ]
const KNOWN_FILES: [(&str, u64); 15] = [
const OTHER_FILES: [&str; 1] = ["Cubical.Foundations.HLevels.Extend"];
const PRIM_CONSTRUCTORS: [&str; 4] = ["yes", "no", "∣◌∣₁", "squash₁"];
data D (a : A)
data D (a : A) : Type 0 where
enum Elim {
enum M {
f {x = x} =
f {x = x} =
fn alpha_normal(line: &str) -> String {
fn before_a_dot<'t>(text: &'t str, out: &mut BTreeSet<&'t str>) {
fn cites(words: &HashSet<&str>, name: &str) -> bool {
fn collect_refs(e: &Entry, em: &Emitter<'_>, out: &mut Vec<QName>) {
fn comment_lines(text: &str) -> Vec<String> {
fn constructors_in_use_group(em: &Emitter<'_>, library: &AnttLibrary, line: &str) -> Vec<String> {
fn fills_holes(ours: &str, theirs: &str) -> bool {
fn known_file(text: &str) -> Option<(&'static str, u64)> {
fn match_pat(
fn module_units(em: &Emitter<'_>, module: &str) -> Vec<QName> {
fn name_rows(em: &Emitter<'_>, module: &str, decls: &[Decl]) -> Vec<NameRow> {
fn names_before_uses(n: usize, needs: &dyn Fn(usize, usize) -> bool) -> Vec<usize> {
fn needs(em: &Emitter<'_>, in_module: &[QName]) -> Vec<Vec<usize>> {
fn not_printed(t: &Term) -> bool {
fn operator_parts_in_scope(em: &Emitter<'_>, module: &str) -> HashSet<String> {
fn override_edges(
fn override_still_applies(theirs: Option<&str>, ours: Option<&str>) -> bool {
fn pat_refs(p: &syntax::Pattern, out: &mut Vec<QName>) {
fn projected(f: &QName, npars: usize, t: Rc<Term>) -> Term {
fn read_override(file: &std::path::Path) -> Option<String> {
fn same_parameters(q: &QName, pars: usize, t: &Term, depth: usize, uniform: &mut usize) {
fn sig_line(text: &str, local: &str) -> Option<String> {
fn spliced_override(module: &str, local: &str, text: &str) -> (String, Vec<String>) {
fn unbroken(text: &str) -> String {
fn unit_of(em: &Emitter<'_>, q: &QName) -> QName {
fn use_group(line: &str) -> Option<(&str, Vec<(&str, &str)>)> {
fn words_cited(text: &str) -> HashSet<&str> {
from B use
from B use d, e
impl Emitter<'_> {
impl Library {
impl QName {
impl<'a> Emitter<'a> {
mod tests {
pub const ALIAS_DOT: &str = "⋅";
pub const MARKER: &str = "-- @generated ";
pub const SIGMA: &str = "Agda.Builtin.Sigma.Σ";
pub fn alias_of(module: &str) -> String {
pub fn emit_module(em: &Emitter<'_>, library: &AnttLibrary, module: &str) -> ModuleOut {
pub fn entry_mentions(e: &Entry, out: &mut Vec<QName>) {
pub fn namesakes<'a>(names: impl Iterator<Item = &'a QName>) -> Vec<(&'a QName, &'static str)> {
pub fn ordered_units(em: &Emitter<'_>, module: &str) -> Vec<(QName, bool)> {
pub fn pi_arity(ty: &Term) -> usize {
pub fn term_mentions(t: &Term, q: &QName) -> bool {
pub fn without_marks(line: &str) -> &str {
pub mod cover;
pub mod cubical;
pub mod cx;
pub mod decl;
pub mod fold;
pub mod modules;
pub mod share;
pub mod sig;
pub mod term;
pub mod trunc;
pub mod unlift;
pub struct Decl {
pub struct Emitter<'a> {
pub struct FieldInfo {
pub struct Library {
pub struct ModuleOut {
pub struct NameRow {
pub struct RecHyps {
pub struct RecordInfo {
pub struct SelfRecord {
pub(crate) fn clauses_refs(cs: &[syntax::Clause], out: &mut Vec<QName>) {
pub(crate) fn term_refs(t: &Term, out: &mut Vec<QName>) {
type R<T> = Result<T, Box<dyn std::error::Error>>;
use crate::antt_library::{AnttLibrary, Import};
use crate::names::{HOLE, Named, Names, last};
use crate::sexp;
use crate::syntax::{self, Defn, Entry, QName, Term};
use sig::Sig;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
