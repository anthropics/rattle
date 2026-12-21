




















































































































                                            "({} : {}) → ",
                                            &format!(" {}", p.term(t, &level_names, &mut ext_env));
                                            [r.index(tables.strings.len(), "string")?];
                                            p.term(t, &level_names, &mut ext_env)
                                            quote(y),
                                        "{doms}{}{}{idx}",
                                        );
                                        doms += &format!(
                                        ext_env.push(Bound::Name(y.to_string()));
                                        format!("({} : ({inner})) → ", quote(x))
                                        format!("({} : {inner}) → ", quote(x))
                                        idx +=
                                        let t = r.index(n, "node")?;
                                        let t = r.index(n, "node")?;
                                        let y = tables.strings
                                        pnames(penv.bound.len(), &ext_env.bound)
                                        sort_under(sname, &ext_env.bound),
                                        tables.strings[r.index(tables.strings.len(), "string")?];
                                        tables.strings[r.index(tables.strings.len(), "string")?];
                                    );
                                    all_env.push(Bound::Name(x.to_string()));
                                    all_env.push(Bound::Name(x.to_string()));
                                    ext_env.push(Bound::Name(x.to_string()));
                                    ext_env.truncate(outside);
                                    fields += &format!("({} : {ty}) → ", quote(x));
                                    fields += &if nd == 0 {
                                    for _ in 0..nd.min(bytes.len()) {
                                    for _ in 0..ni.min(bytes.len()) {
                                    let di = e.string(dn);
                                    let inner = format!(
                                    let mut doms = String::new();
                                    let mut idx = String::new();
                                    let nd = r.uint()? as usize;
                                    let ni = r.uint()? as usize;
                                    let outside = ext_env.bound.len();
                                    let sname = &sname.unwrap_or_else(|| stand_in(&marks, "?"));
                                    let sname = sorts.get(sort).cloned();
                                    let sort = r.u32()? as usize;
                                    let t = r.index(n, "node")?;
                                    let ty = p.term(t, &level_names, &mut ext_env);
                                    let x =
                                    let x =
                                    node(&mut body, *dt);
                                    node(&mut body, *it);
                                    put_uint(&mut body, u64::from(di));
                                    }
                                    }
                                    } else {
                                    };
                                "({} : {}) → ",
                                "`{name}` is a definition with no body, and is not reported as an axiom or as having holes"
                                "`{name}` is a definition with no body, and nothing reports it as an axiom or as having holes"
                                "{} ↦ {}",
                                && let Some(at) = its[from..].iter().position(|it| *it == face)
                                && let Tm::PrfType(_) = rx.terms().get(face)
                                (rest, from) = (past, from + at + 1);
                                .collect::<Vec<_>>()
                                .collect::<Vec<_>>()
                                .filter(|id| rx.g.def(*id).is_some_and(|d| d.body.is_assumed())),
                                .iter()
                                .iter()
                                .join(" ")
                                .join(" ")
                                .map(|s| quote(s))
                                .map(|s| quote(s))
                                _ => None,
                                body.push(itag::FIELD_EXT);
                                body.push(itag::FIELD_REC);
                                doms,
                                for (dn, dt) in doms {
                                for it in indices {
                                indices,
                                itag::FIELD_EXT => {
                                itag::FIELD_REC => {
                                let fi = e.string(name);
                                let fi = e.string(name);
                                name,
                                node(&mut body, *ty);
                                other => return Err(r.err(format!("unknown field tag {other}"))),
                                p.term(m, &level_names, &mut all_env)
                                p.term(phi, &level_names, &mut all_env),
                                p.term(t, &level_names, &mut env)
                                put_uint(&mut body, doms.len() as u64);
                                put_uint(&mut body, indices.len() as u64);
                                put_uint(&mut body, u64::from(*sort));
                                put_uint(&mut body, u64::from(fi));
                                put_uint(&mut body, u64::from(fi));
                                quote(x),
                                Some(Some(ItemRef::Def(id))) => Some(*id),
                                sort,
                                }
                                }
                                }
                                }
                            "  {} : {fields}{dims}{}{}{idx}{bdry}\n",
                            " {{{}}}",
                            " {{{}}}",
                            "the type of `{name}` is not where it is said to end"
                            "{} : {tele}Type {}",
                            &format!(" ({} : {})", quote(x), p.term(t, &level_names, &mut env));
                            &format!(" ({} : {})", quote(x), p.term(t, &level_names, &mut penv));
                            )));
                            )));
                            ));
                            );
                            .collect::<Vec<_>>()
                            .iter()
                            .join(" ")
                            .map(|s| quote(s))
                            all_env.push(Bound::Name(d.to_string()));
                            below.push(p.reference(r.uint()?));
                            break;
                            DefBody::Withheld
                            dims += &format!("({} : 𝕀) → ", quote(d));
                            doms,
                            e.message += &format!(" (the constructor takes {f} field(s))");
                            env.push(Bound::Name(x.to_string()));
                            Err(name) => (rx.g.lookup(name))
                            faces.push(format!(
                            FieldSig::Ext { name, ty } => {
                            FieldSig::Rec {
                            format!(" [{}]", faces.join(" | "))
                            idx += &format!(" {}", p.term(t, &level_names, &mut ext_env));
                            if !reported.contains(&name) =>
                            indices,
                            let (mut rest, mut from) = (ty, 0);
                            let d = tables.strings[r.index(tables.strings.len(), "string")?];
                            let its = &ids[..of_the_type.min(ids.len())];
                            let m = r.index(n, "node")?;
                            let marked = its.iter().copied().zip(runs.marks.iter().copied());
                            let phi = r.index(n, "node")?;
                            let rests_on = (0..d.r.uint()?).map(|_| d.def_id(rx));
                            let rests_on = rests_on.collect::<Result<_, _>>()?;
                            let t = r.index(n, "node")?;
                            let t = r.index(n, "node")?;
                            let why = format!("item {k} rests on an axiom that has not come in");
                            let x = tables.strings[r.index(tables.strings.len(), "string")?];
                            level_names
                            level_names
                            level_text(level, &level_names)
                            match r.u8()? {
                            name,
                            name,
                            Ok(at) => match d.local.get(*at) {
                            pnames(penv.bound.len(), &ext_env.bound)
                            quote(cname),
                            quote(sname),
                            read = Err(d.r.err(why));
                            return Err(d.r.err(format!(
                            return Err(d.r.err(format!(
                            runs.stated.extend(marked.skip(from));
                            rx.rests_on(rests_on).map_err(|m| d.r.err(m))?;
                            self.r.err(format!("item {k} has no constructor {con}"))
                            sort,
                            sort_under(sname, &ext_env.bound),
                            String::new()
                            tele += &format!(
                            ty: self.node_ix(ids)?,
                            while let Tm::Pi(_, face, past) = rx.terms().get(rest)
                            {
                            }
                            }
                            }
                            }
                            } => {
                            },
                        " {{{}}}",
                        "-- {head}: assumed — admitted by its type alone, no body (an axiom, or holes under antt check --allow-holes)\n\n"
                        "it is nested too deep to be listed on the {} MiB of stack that the listing runs with",
                        "node {i}: a literal of the native extension `{name}`, which this session has not enabled"
                        "record {}{lv}{params} : Type {} where\n",
                        "{head} = {}\n\n",
                        )
                        )
                        )));
                        ));
                        );
                        .and_then(|v| v.get(*sort as usize))
                        .err(format!("item {k} is not there, or has come in already")));
                        .filter(|it| it.1 && !self.above_new)
                        .filter(|it| same_node(rx.terms(), tm, rx.terms().get(it.0)));
                        .map_or_else(unknown, |n| quote(n)),
                        .r
                        // (one of this call's is not in the kernel's table yet)
                        // the external scope (parameters + external fields) and the full one
                        _ => DefBody::Sealed,
                        _ => has_no_body = true,
                        Bodyless::Exactly(reported) | Bodyless::OfAPart(reported)
                        Bodyless::Refused => {
                        bytes: bytes.into(),
                        doms: rd,
                        doms: wd,
                        e
                        env.push(Bound::Label(label.to_string()));
                        env.push(Bound::Name(f.to_string()));
                        env.push(Bound::Name(x.to_string()));
                        ext,
                        FieldSig::Ext {
                        FieldSig::Rec {
                        for _ in 0..nb.min(bytes.len()) {
                        for _ in 0..nd.min(bytes.len()) {
                        for _ in 0..nf.min(bytes.len()) {
                        for _ in 0..ni.min(bytes.len()) {
                        for _ in 0..ni.min(bytes.len()) {
                        for _ in 0..r.uint()? {
                        format!(
                        format!(
                        format!("-- {head}: its body was left out; it rests on [{below}]\n\n")
                        if let Some(f) = nfields {
                        if name.ends_with(".@unfolding") {
                        indices: ri,
                        indices: wi,
                        itag::ASSUMED => DefBody::Assumed,
                        itag::DEF => DefBody::Checked(d.node_ix(&ids)?),
                        itag::STATED => {
                        itag::SYMBOL => DefBody::Symbol(d.node_ix(&ids)?),
                        let at = e.def_ref(*below);
                        let bdry = if faces.is_empty() {
                        let below = below.join(", ");
                        let cname = tables.strings[r.index(tables.strings.len(), "string")?];
                        let di = e.string(dn);
                        let doms = self.telescope(ids)?;
                        let f = tables.strings[r.index(tables.strings.len(), "string")?];
                        let ii = e.string(iname);
                        let indices = self.node_list(ids)?;
                        let mut all_env = penv.clone();
                        let mut below = Vec::new();
                        let mut dims = String::new();
                        let mut env = penv.clone();
                        let mut ext_env = penv.clone();
                        let mut faces: Vec<String> = Vec::new();
                        let mut fields = String::new();
                        let mut idx = String::new();
                        let mut tele = String::new();
                        let name = self.string()?.to_string();
                        let name = self.string()?.to_string();
                        let nb = r.uint()? as usize;
                        let nd = r.uint()? as usize;
                        let nf = r.uint()? as usize;
                        let ni = r.uint()? as usize;
                        let ni = r.uint()? as usize;
                        let of_this_file = |name: &Result<usize, String>| match name {
                        let run = ts.draft_fields(&mut runs.draft, &fs);
                        let sname = &sname.unwrap_or_else(|| stand_in(&marks, "?"));
                        let sname = sorts.get(sort).cloned();
                        let sname = tables.strings[r.index(tables.strings.len(), "string")?];
                        let Some(ids) = rests_on.iter().map(of_this_file).collect() else {
                        let sort = r.u32()? as usize;
                        let sort = self.r.u32()?;
                        let t = r.index(n, "node")?;
                        let t = r.index(n, "node")?;
                        let t = r.index(n, "node")?;
                        let x = tables.strings[r.index(tables.strings.len(), "string")?];
                        let x = tables.strings[r.index(tables.strings.len(), "string")?];
                        level_names
                        level_names.push(tables.strings[r.index(tables.strings.len(), "string")?]);
                        level_names.push(tables.strings[r.index(tables.strings.len(), "string")?]);
                        level_text(level, &level_names)
                        match f {
                        name: rn,
                        name: wn,
                        new.extend((!marked).then_some((i, nth)));
                        nfields.is_none_or(|f| f as usize == n)
                        node(&mut body, *it);
                        node(&mut body, *it);
                        node(&mut body, *m);
                        node(&mut body, *phi);
                        None => None,
                        out += &format!(
                        out += &format!("  {} : {}\n", quote(f), p.term(t, &level_names, &mut env));
                        out.push(' ');
                        out.push(' ');
                        out.push(')');
                        own_cons.borrow_mut().push((sort as u32, cname.to_string()));
                        p.term(body, &level_names, &mut InScope::default())
                        params +=
                        params +=
                        penv.push(Bound::Name(x.to_string()));
                        put_uint(&mut body, u64::from(at));
                        put_uint(&mut body, u64::from(di));
                        put_uint(&mut body, u64::from(ii));
                        quote(name),
                        return Err(d.r.err(format!(
                        run
                        runs.new_fields.push(run);
                        runs.stated.clear();
                        rx.rests_on = ids;
                        rx.terms().draft(&mut runs.draft, tm)
                        self.above_new = true;
                        Some(cons) => Some(*cons.get(con as usize).ok_or_else(|| {
                        sort: rs,
                        sort: ws,
                        sort_heads.push(format!(
                        sorts.push(sname.to_string());
                        stack.bytes() >> 20
                        String::new()
                        String::new()
                        true
                        ts.fields(fs)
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
                        } else {
                        })?),
                        };
                        };
                        };
                    "(lit {} [{}])",
                    "(rec "
                    "(Sg "
                    "`{name}` reads as a proposition symbol with level parameters, or of another sort than 𝔽: the file is malformed"
                    "a data declaration was read under a different id from the one the kernel gave it"
                    "a reference to item {k}, which is not an earlier item of this file"
                    "constructor {k}'s boundary names constructor {}, which is not earlier",
                    "symbol {head} ≤ {}\n\n",
                    "the file is malformed".to_string()
                    "{what} {at} (`{}`) reads with another name or type",
                    "{}.{}",
                    "{}{head}{lv} : {}\n",
                    (ty, body)
                    (ty, DefBody::Withheld)
                    )
                    )
                    )));
                    ),
                    ),
                    );
                    .0,
                    .data(s.data)
                    .definition(k, name, level_names, ty, body)
                    .err(format!("the type of item {k} is not the one that came in")));
                    .expect("an admitted declaration")
                    .expect("an admitted definition")
                    .expect("an admitted literal's extension is enabled");
                    .expect("an admitted record")
                    .find(|&c| *decl.cons[c as usize].name == **cn)
                    .g
                    .get(p.0 as usize)
                    .items
                    .map_err(|mut e| {
                    .map_err(|m| d.r.err(m))?;
                    .map_or_else(|| self.mark(&format!("α{}", p.0)), |s| quote(s))
                    .name
                    .name
                    .name)
                    .ok_or_else(|| format!("data type `{sn}` has no constructor `{cn}`"))?;
                    .ok_or_else(|| format!("item {k} has no signature to compare"))?,
                    .r
                    .run(ts, i, ids, "field", |n| {
                    .sorts[s.sort as usize]
                    .then(|| r.index(n, "node"))
                    .to_string(),
                    .to_string(),
                    .to_string(),
                    .transpose()?;
                    // a record type's label binds in the fields after it; a literal's binds nothing
                    // the item's names must be known to print its own boundary's references
                    _ => tag::EXTLAM,
                    _ if stated.is_some() => itag::STATED,
                    after,
                    break;
                    break;
                    bytes.join(" ")
                    ch(out, a);
                    child!($from + 1 + k);
                    child!(1 + k);
                    child!(2 + 2 * k);
                    child!(2 + k);
                    child!(k);
                    con.name.to_string(),
                    d.record_sig(&ids)?
                    decl.sorts[con.sort as usize].name.to_string(),
                    DefBody::Assumed => itag::ASSUMED,
                    DefBody::Checked(_) => itag::DEF,
                    DefBody::Sealed => itag::SEALED,
                    DefBody::Symbol(_) => itag::SYMBOL,
                    DefBody::Withheld => unreachable!("{:?}: it unwinds", def.body.term()),
                    done_names = sorts.clone();
                    done_names.push(name.to_string());
                    FieldSig::Rec {
                    FieldSig::Rec {
                    first: number,
                    for (iname, it) in &s.indices {
                    for (phi, m) in &c.boundary {
                    for _ in 0..nc.min(bytes.len()) {
                    for _ in 0..nf.min(bytes.len()) {
                    for _ in 0..nl.min(bytes.len()) {
                    for _ in 0..nl.min(bytes.len()) {
                    for _ in 0..np.min(bytes.len()) {
                    for _ in 0..np.min(bytes.len()) {
                    for _ in 0..ns.min(bytes.len()) {
                    for below in rests_on {
                    for dn in &c.dims {
                    for f in &c.fields {
                    for it in &c.target_indices {
                    format!(
                    format!(
                    format!("written out as a tree it has more than {PRINT_NODE_BUDGET} nodes")
                    fs.push((f, self.child(i, ids)?));
                    got, id,
                    had.unwrap_or(Err(None)).unwrap_or_else(|nth| {
                    if k % 2 == 1 || k + 1 == n {
                    if k > 0 {
                    if k > 0 {
                    if kind == itag::SEALED { "sealed " } else { "" },
                    if let Some(runs) = d.runs.as_mut() {
                    if node.tag == tag::RECTY {
                    if of_the_type.checked_sub(1).and_then(|at| ids.get(at)) != Some(&ty) {
                    itag::FIELD_EXT => {
                    itag::FIELD_REC => {
                    k as u32,
                    last: number,
                    let (f, a) = ts.field(fs, k);
                    let body = match kind {
                    let ci = e.string(&c.name);
                    let f = self.name(ts)?;
                    let fi = self.name(f);
                    let had = (!marked && !self.above_new).then(|| rx.shared(k, tm));
                    let had = stated.map(|it| Ok(it.0)).or(had);
                    let ids = d.first_nodes(rx, k, of_the_type, &[])?;
                    let ids = d.nodes(rx, k)?;
                    let ids = d.nodes(rx, k)?;
                    let ids = d.nodes(rx, k)?;
                    let label = self.s(o[1 + 2 * k]);
                    let level = &tables.levels[r.index(tables.levels.len(), "level")?];
                    let level = &tables.levels[r.index(tables.levels.len(), "level")?];
                    let li = e.string(ln);
                    let li = e.string(ln);
                    let li = e.string(ln);
                    let lv = if level_names.is_empty() {
                    let lv = if level_names.is_empty() {
                    let mut env = InScope::default();
                    let mut params = String::new();
                    let mut params = String::new();
                    let mut penv = InScope::default();
                    let mut sort_heads: Vec<String> = Vec::new();
                    let mut sorts: Vec<String> = Vec::new();
                    let name = tables.strings[r.index(tables.strings.len(), "string")?];
                    let nc = r.uint()? as usize;
                    let nf = r.uint()? as usize;
                    let nl = r.uint()? as usize;
                    let nl = r.uint()? as usize;
                    let np = r.uint()? as usize;
                    let np = r.uint()? as usize;
                    let ns = r.uint()? as usize;
                    let si = e.name(*fname);
                    let si = e.name(*pn);
                    let si = e.string(&s.name);
                    let si = e.string(pn);
                    let sig = d.data_sig(&ids)?;
                    let stated = (runs.stated.get(i))
                    let ty = *ty.ok_or_else(|| d.r.err(format!("`{name}` has no type")))?;
                    let ty = d.node_ix(&ids)?;
                    let ty = ids.last().filter(|_| ids.len() == of_the_type);
                    match bodyless {
                    match self.local_cons.get(&k) {
                    names(*k)
                    node(&mut body, *pt);
                    None => child!(0),
                    None => format!(
                    None => out.push_str(&self.mark(&format!("‹unbound {ix}›"))),
                    None if kind == itag::SEALED => "\n".into(),
                    None if kind == itag::STATED => {
                    other => return Err(self.r.err(format!("unknown field tag {other}"))),
                    out += &format!(
                    out += &format!("data{lv}{params} {} where\n", sort_heads.join(" | "));
                    out.push(' ');
                    out.push(' ');
                    out.push(' ');
                    out.push('(');
                    out.push(')');
                    out.push('\n');
                    out.push('\n');
                    out.push_str(&label_name(label));
                    out.push_str(&self.level(o.get(2 + k).copied().unwrap_or(0), lv));
                    out.push_str(if k % 2 == 0 { " (" } else { " " });
                    out.push_str(if k > 1 { " " } else { "" });
                    out.push_str(if k > 1 { ")" } else { "" });
                    outside.extend(doms.iter().map(|(_, t)| *t));
                    outside.extend(indices.iter().copied());
                    own_references_ok(rx.terms(), &sig, id).map_err(|m| d.r.err(m))?;
                    own_sorts.borrow_mut().extend(sorts.iter().cloned());
                    p.term(bound, &level_names, &mut InScope::default())
                    p.term(ty, &level_names, &mut InScope::default())
                    Part::Statement { rests_on } => {
                    Part::Whole => false,
                    put_uint(&mut body, c.boundary.len() as u64);
                    put_uint(&mut body, c.dims.len() as u64);
                    put_uint(&mut body, c.fields.len() as u64);
                    put_uint(&mut body, c.target_indices.len() as u64);
                    put_uint(&mut body, rests_on.len() as u64);
                    put_uint(&mut body, s.indices.len() as u64);
                    put_uint(&mut body, u64::from(c.sort));
                    put_uint(&mut body, u64::from(ci));
                    put_uint(&mut body, u64::from(index[&root]));
                    put_uint(&mut body, u64::from(index[ft]));
                    put_uint(&mut body, u64::from(index[pt]));
                    put_uint(&mut body, u64::from(li));
                    put_uint(&mut body, u64::from(li));
                    put_uint(&mut body, u64::from(li));
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, u64::from(si));
                    put_uint(&mut body, u64::from(si));
                    put_uint(out, u64::from(fi));
                    quote(cn)
                    quote(self.s(o[0])),
                    r.con
                    read = Err(d
                    read = Err(e);
                    return Err(d.r.err(format!("the body of `{name}` was left out")));
                    return Err(self.r.err(format!(
                    return Err(self.r.err(format!("node {i} is not the one that came in")));
                    return Err(self.r.err(format!("node {i}: {n} fields")));
                    rn == wn && rt == wt
                    roots.extend(doms.iter().map(|(_, t)| *t));
                    roots.extend(indices.iter().copied());
                    runs => once(runs.as_mut().map(|it| &mut it.fields), fs, |fs| {
                    runs.marks.push(marked);
                    self.child(i, ids)?,
                    self.child(i, ids)?,
                    self.child(i, ids)?,
                    sig
                    sig.cons.iter().map(|c| c.fields.len() as u32).collect(),
                    Some(body) => format!(
                    Some(l) => out.push_str(&env.variable(l, false)),
                    Some(l) => out.push_str(&env.variable(l, true)),
                    Some(runs) if !fs.is_empty() && !runs.fields.contains_key(&fs[..]) => {
                    String::new()
                    tag::REC
                    tag::RECTY
                    Tm::Bind(..) => tag::BIND,
                    Tm::CLam(..) => tag::CLAM,
                    Tm::Ext(..) => tag::EXT,
                    Tm::ILam(..) => tag::ILAM,
                    Tm::Rec(fs)
                    Tm::RecTy(fs)
                    ts.lit(antt_terms::syntax::Lit {
                    wn.as_ref()
                    x,
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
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
                    })
                    })
                    })
                    }),
                    })?;
                    },
                    },
                    };
                    };
                    };
                    };
                "?"
                "`{}` has no listing: {}",
                "a boundary names sort {} of a declaration with {nsorts}",
                "a declaration's universe `{l}` names a level parameter it does not have (it has {nparams})"
                "it names one of the file's own items, which are referred to by position".into(),
                "item {k} (`{}`) reads as `{name}` or with other level parameters",
                "item {k} reads as a data declaration, another kind was encoded"
                "item {k} reads as a definition, another kind was encoded"
                "item {k} reads as a record, another kind was encoded"
                "item {k} reads with more than the {} node(s) encoded",
                "item {k} reads with {read} node(s), {encoded} encoded"
                "its name (`{name}`), sort or dimension names differ"
                "record `{}` reads with another name, level parameters or universe",
                "reference {i} of the file's table names an item that the session does not hold"
                "the body holds {n} items from byte {}, and its directory lists {} from byte {:?}",
                "the item `{name}` is not named under the module these bytes belong to"
                "{n} nodes in a body of {} bytes",
                "{} field(s), {} encoded",
                $( ch(out, $c); )*
                $(out.push(' '); child!($before);)*
                $(out.push(' '); child!($k);)*
                &(self.data_sig)(x)
                (
                (done_names.first()).map_or("an item".into(), |n| crate::names::stated(n)),
                (env.bound.len()).checked_sub((*ops.first()? as usize).checked_add(1)?)
                (FieldSig::Ext { name: rn, ty: rt }, FieldSig::Ext { name: wn, ty: wt }) => {
                (None, None) => rx.node(k, i, tm).map_err(|m| self.r.err(m))?,
                (None, Some(runs)) => {
                (None, Some(runs)) if runs.shares_nothing => rx.terms().draft(&mut runs.draft, tm),
                (self
                (self.g).prepare_withheld_definition(&name, &lrefs, ty, &self.rests_on)
                (self.g.items.def(d))
                (self.g.items.record(r))
                (Some(&held), _) if same_node(rx.terms(), tm, rx.terms().get(held)) => held,
                (Some(_), _) => {
                )
                )
                )
                ) => rn == wn && rs == ws && rd == wd && ri == wi,
                ))
                ))
                ));
                ));
                ));
                ),
                );
                );
                );
                );
                *more += 1;
                ..no_listing
                ..Runs::default()
                .and_then(|v| v.first())
                .and_then(|v| v.get(*s as usize))
                .clamp(1 << 6, 1 << 16)
                .collect::<Result<_, _>>()?;
                .downcast_ref::<&str>()
                .err(format!("{} where a constructor is expected", kind_of(t)))),
                .err(format!("{} where a definition is expected", kind_of(t)))),
                .err(format!("{} where a record is expected", kind_of(t)))),
                .err(format!("{} where a sort is expected", kind_of(t)))),
                .flatten()
                .get(p.0 as usize)
                .into_iter()
                .map(|_| self.string().map(str::to_string))
                .map(|s| (*s).to_string())
                .map_err(|m| format!("sort `{}`: {m}", w.name))?;
                .map_or_else(unknown, |n| quote(n)),
                .map_or_else(unknown, |n| quote(n)),
                .map_or_else(|| stand_in(&marks, &format!("α{}", p.0)), |s| quote(s))
                .next_power_of_two()
                .ok_or_else(|| format!("no definition `{n}` is installed"))?,
                .or_else(|| panic.downcast_ref::<String>().cloned())
                .r
                .r
                .r
                .r
                .unwrap_or_default();
                // (an index no scope reaches, in a malformed file as large as it likes)
                // (noted first: an item that is refused half-way may have left something)
                // a point constructor carries exactly its fields (the text front end's arity
                // by the extension's NAME, among those this session has enabled; whether the
                // payload is one of its literals is the kernel's scope pass to say, as for any term
                // re-read the signature by hand (there is no arena here, so not through Decoder)
                // rule; nothing in the kernel's scope pass re-checks it)
                // the signature
                [def.ty].into_iter().chain(body).collect()
                _ => Err(self.r.err(format!("item {k} is not a definition"))),
                _ => Err(self.r.err(format!("item {k} is not a record"))),
                _ => false,
                _ => usize::MAX,
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                args_run(out, a);
                assert_eq!(
                at..text.len()
                at_a_limit,
                begins.first()
                begins.len(),
                body.push(itag::DATA);
                body.push(itag::RECORD);
                body.push(match def.body {
                boundary,
                boundary.push((self.node_ix(ids)?, self.node_ix(ids)?));
                bytes: &self.bytes,
                ch(out, a);
                ch(out, a);
                ch(out, a);
                ch(out, b);
                ch(out, b);
                ch(out, d);
                ch(out, ts.arg(a, k));
                ch(out, u);
                ch(out, u);
                child!($k);
                child!(0);
                child!(0);
                child!(0);
                child!(1);
                child!(1);
                child!(1);
                cons.push(con);
                continue;
                d if d >= 1 && d <= i => i - d,
                d.current_data = None;
                d.current_data = Some((k as u32, id));
                d.local[k] = Some(ItemRef::Data(got));
                d.local[k] = Some(ItemRef::Def(id));
                d.local[k] = Some(ItemRef::Record(id));
                d.local_cons.insert(
                d.r.pos = at;
                data: self.local_data(k)?,
                data_sigs: Vec::new(),
                dims,
                e.string(n);
                e.string(n);
                e.string(s);
                encoded.len()
                env.next.insert(o[0], was.unwrap_or(0));
                env.push(Bound::Name("*".to_string()));
                env.push(Bound::Name(x));
                env.truncate(depth);
                env.truncate(env.bound.len() - 1);
                env.truncate(env.bound.len() - 1);
                Err(format!(
                fields,
                fields.len(),
                fields.push(match self.r.u8()? {
                FieldSig::Ext { ty, .. } => outside.push(*ty),
                FieldSig::Ext { ty, .. } => roots.push(*ty),
                FieldSig::Rec { doms, indices, .. } => {
                FieldSig::Rec { doms, indices, .. } => {
                for (fname, ft) in &fields {
                for (pn, pt) in &params {
                for (pn, pt) in &sig.params {
                for _ in 0..n {
                for c in &sig.cons {
                for k in 0..fs.len() {
                for k in 0..n {
                for k in 0..o.get($from).copied().unwrap_or(0) as usize {
                for k in 0..o.get(1).copied().unwrap_or(0) as usize {
                for k in 0..o.get(1).copied().unwrap_or(0) as usize {
                for k in 0..o[0] as usize {
                for k in 1..o.len() {
                for ln in &sig.level_names {
                for ln in decl.level_names.iter() {
                for ln in def.level_names.iter() {
                for root in roots {
                for s in &sig.sorts {
                if kind == itag::ASSUMED {
                if kind == itag::RECORD {
                if kind == itag::STATED && !matches!(bodyless, Bodyless::OfAPart(_) | Bodyless::Any)
                if let Err(e) = d.item(rx, k, bodyless, alone) {
                if let Some(rests_on) = stated {
                if n > self.r.left() {
                if t == tag::RECTY {
                if too_deep.get() {
                ItemRef::Def(d) => Ok(d),
                ItemRef::Record(r) => Ok(r),
                items.push(sort);
                items: Vec::new(),
                latest.push(k);
                let (c, _) = self.con_ref(rx)?;
                let (c, nfields) = self.con_ref(rx)?;
                let (first, .., more) = self.made[row].as_mut().expect("a full row");
                let (params, fields) = record_telescopes(self.g.terms, decl);
                let (params, fields) = record_telescopes(ts, decl);
                let (ty, body) = if statement_alone && kind == itag::DEF {
                let (x, number) = self.fresh(o[0], env);
                let _cof = r.index(n, "node")?;
                let alone = match part {
                let at = text.len();
                let bd = def.body.held().filter(|_| stated.is_none());
                let body = (def.body.held()).filter(|_| !self.lists.1.contains_key(&d));
                let body = (kind == itag::DEF)
                let bound = r.index(n, "node")?;
                let bytes = self.r.take(n)?;
                let bytes: Vec<String> = o[2..].iter().map(|b| format!("{b:02x}")).collect();
                let c = ConRef { data: s.data, con };
                let con = &decl.cons[c.con as usize];
                let con = (decl.sorts[s.sort as usize].cons.iter().copied())
                let d = self.def_id(rx)?;
                let data = self.local_data(k)?;
                let decl = g.items.data(s.data).expect("an installed declaration");
                let decl = g.items.data(x).expect("an admitted declaration");
                let decl = g.items.record(r).expect("an admitted record");
                let decl = self.g.items.data(c.data).expect("an admitted declaration");
                let decl = self.g.items.record(r).expect("an admitted record");
                let def = g.items.def(d).expect("an admitted definition");
                let def = self.g.items.def(d).expect("an admitted definition");
                let depth = env.bound.len();
                let ei = self.string(ext);
                let ext = (self.g.items.natives.name(lit.ext))
                let fi = self.name(f);
                let fields = self
                let fs = match &mut self.runs {
                let got = rx.data(k, sig).map_err(|m| d.r.err(m))?;
                let id = rx
                let id = rx.data_id(k).map_err(|m| d.r.err(m))?;
                let id = rx.record(k, sig).map_err(|m| d.r.err(m))?;
                let index = e.nodes(&mut body, (&data_roots(&sig), 0), &name)?;
                let index = e.nodes(&mut body, (&roots, 0), &decl.name)?;
                let index = e.nodes(&mut body, (&roots, 1), &def.name)?;
                let ix = o[0] as usize;
                let level_names = d.level_names()?;
                let li = self.level(l);
                let lit = ts.get_lit(l);
                let lv = e.level_value(decl.level.clone());
                let lv = e.level_value(sig.level.clone());
                let lv = if level_names.is_empty() {
                let mut fs = Vec::with_capacity(n);
                let n = o.first().copied().unwrap_or(0) as usize;
                let n = self.r.uint()? as usize;
                let n = self.r.uint()? as usize;
                let name = d.kernel_name()?;
                let name = decl.sorts[0].name.to_string();
                let name = self.string()?;
                let nfields =
                let ni = e.string(&decl.name);
                let ni = e.string(&def.name);
                let node = |body: &mut Vec<u8>, t: TmId| put_uint(body, u64::from(index[&t]));
                let of_the_type = d.r.uint()? as usize;
                let r = self.con_ref(c);
                let r = self.con_ref(c);
                let r = self.def_ref(d);
                let r = self.def_ref(d);
                let r = self.record_id(rx)?;
                let r = self.sort_ref(s);
                let r = self.sort_ref(s);
                let ri = self.record_ref(r);
                let roots: Vec<TmId> = [def.ty].into_iter().chain(bd).collect();
                let roots: Vec<TmId> = params.iter().chain(&fields).map(|(_, t)| *t).collect();
                let row = self.row(None, it.1).expect_err("nothing is sought");
                let s = self.sort_ref(rx)?;
                let s = self.sort_ref(rx)?;
                let sig = data_sig(x).ok_or_else(|| NotEncodable::NoSignature(name.clone()))?;
                let sig = {
                let sig = {
                let Some(&(_, ext)) = self.natives.iter().find(|(n, _)| *n == name) else {
                let Some(&at) = begins.get(k).filter(|_| d.local[k].is_none()) else {
                let stated = lists.1.get(&d);
                let ty = r.index(n, "node")?;
                let u = self.child(i, ids)?;
                let was = env.next.insert(o[0], number + 1);
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let x = self.name(ts)?;
                let xi = self.name(x);
                let xi = self.name(x);
                let xi = self.name(x);
                let xi = self.name(x);
                level_names
                level_names.push(tables.strings[r.index(tables.strings.len(), "string")?]);
                match (ix.checked_add(1)).and_then(|n| env.bound.len().checked_sub(n)) {
                match self.variable_at(ch(0), env) {
                name,
                names: Vec::new(),
                None
                None => unknown(),
                Ok((ConRef { data, con }, nfields))
                out += &format!(
                out += &format!(
                out += &match body {
                out.extend_from_slice(&lit.bytes);
                out.push($tag);
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push(' ');
                out.push('(');
                out.push('(');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(')');
                out.push(if matches!(ts.get(t), Tm::RecTy(_)) {
                out.push(match ts.get(t) {
                out.push(tag::BOX);
                out.push(tag::CAP);
                out.push(tag::COFSYM);
                out.push(tag::CON);
                out.push(tag::DATATY);
                out.push(tag::DEF);
                out.push(tag::ELIM);
                out.push(tag::EXTAPP);
                out.push(tag::HCOM);
                out.push(tag::LAM);
                out.push(tag::LET);
                out.push(tag::LIT);
                out.push(tag::PATHCON);
                out.push(tag::PI);
                out.push(tag::PROJ);
                out.push(tag::RECORDTY);
                out.push(tag::SPEC);
                out.push(tag::SYS);
                out.push(tag::TCOE);
                out.push(tag::TYPE);
                out.push(tag::VAR);
                out.push(tag::VIN);
                out.push(tag::VPROJ);
                out.push_str("(. ");
                out.push_str("(con ");
                out.push_str("(lam* ");
                out.push_str("(sys");
                out.push_str("(Type ");
                out.push_str($open);
                out.push_str(&"(".repeat((o.len() - 1).saturating_sub(1)));
                out.push_str(&format!(
                out.push_str(&label_name(self.s(o[1])));
                out.push_str(&quote(&x));
                out.push_str(&self.level(o[0], lv));
                out.push_str(&self.reference(o[0]));
                out.push_str(&self.reference(o[0]));
                out.push_str(concat!("(", $head));
                out.push_str(concat!("(", $head, " "));
                out.push_str(concat!("(", $head, " "));
                out.push_str(if node.tag == tag::RECTY {
                out[at] |= tag::OWN;
                params.iter().chain(&fields).map(|(_, t)| *t).collect()
                pos: 0,
                put_uint(&mut body, decl.level_names.len() as u64);
                put_uint(&mut body, def.level_names.len() as u64);
                put_uint(&mut body, fields.len() as u64);
                put_uint(&mut body, params.len() as u64);
                put_uint(&mut body, sig.cons.len() as u64);
                put_uint(&mut body, sig.level_names.len() as u64);
                put_uint(&mut body, sig.params.len() as u64);
                put_uint(&mut body, sig.sorts.len() as u64);
                put_uint(&mut body, u64::from(lv));
                put_uint(&mut body, u64::from(lv));
                put_uint(&mut body, u64::from(ni));
                put_uint(&mut body, u64::from(ni));
                put_uint(out, fs.len() as u64);
                put_uint(out, lit.bytes.len() as u64);
                put_uint(out, u64::from(ei));
                put_uint(out, u64::from(fi));
                put_uint(out, u64::from(i));
                put_uint(out, u64::from(li));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(r));
                put_uint(out, u64::from(ri));
                put_uint(out, u64::from(xi));
                put_uint(out, u64::from(xi));
                put_uint(out, u64::from(xi));
                put_uint(out, u64::from(xi));
                r.pos,
                Ref::Con(
                return Err(d
                return Err(d.r.err(format!("item {k} has no body")));
                return Err(d.r.err(format!("item {k} has not come in")));
                return Err(format!(
                return Err(format!(
                return Err(format!("field {at} reads as another field"));
                return Err(format!("sort `{}` is named `{name}`", w.name));
                return Err(no_listing);
                return Err(NotEncodable::Term(format!("{item}: a metavariable")));
                return Err(self.r.err("more dimensions than bytes"));
                return Err(self.r.err("more faces than bytes"));
                return Err(self.r.err("more fields than bytes"));
                return Ok(row);
                rx.numbering = Some(Numbering {
                s.sort
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.child(i, ids)?,
                self.item_cons.get(k as usize).map(Vec::as_slice)
                self.item_names.get(k as usize).map(Vec::as_slice)
                self.level_args(out, ls);
                self.level_args(out, ls);
                self.level_args(out, ls);
                self.level_args(out, ls);
                self.level_args(out, ls);
                self.made[row] = Some((node, sum, k as u32, 0));
                self.made[row] = Some(it);
                self.marks.set(self.marks.get() + 1);
                self.r.bytes.len()
                self.r.err(format!(
                self.widen();
                self.write(ch($k), lv, env, out)
                shares_nothing: true,
                Some(&own_cons[..])
                Some(&own_sorts[..])
                Some((*first, *more))
                Some((sort, cn)) => format!(
                sort,
                sort,
                Target::Con(c, decl.cons[con as usize].fields.len() as u32)
                target_indices,
                text.push_str(s);
                Tm::Bind(x, self.child(i, ids)?)
                Tm::CLam(x, self.child(i, ids)?)
                Tm::Con(c, fields)
                Tm::DataTy(s, self.level_args(ts)?)
                Tm::Def(d, self.level_args(ts)?)
                Tm::Elim(s, self.level_args(ts)?)
                Tm::Ext(x, self.child(i, ids)?)
                Tm::ExtLam(x, self.child(i, ids)?)
                Tm::ILam(x, self.child(i, ids)?)
                Tm::Lam(x, self.child(i, ids)?)
                Tm::Let(
                Tm::Lit(
                Tm::PathCon(c, self.level_args(ts)?)
                Tm::Pi(x, self.child(i, ids)?, self.child(i, ids)?)
                Tm::Proj(u, self.name(ts)?)
                Tm::RecordTy(r, self.level_args(ts)?)
                typed = (marks.get() == 0).then_some(out.len());
                was.fields.len()
                was.name
                was.name
                {
                || LISTING_ATOMS.contains(&name.as_str())
                || name == "sys"
                || self.labels.binary_search(&name.as_str()).is_ok())
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if visits.get() > PRINT_NODE_BUDGET {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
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
            !(env.has(name)
            "{} declaration(s) are reported as axioms or as having holes, and {bodyless_read} definition(s) have no body",
            && me == k
            ($head:literal $(, $k:expr)*) => {{
            ($head:literal) => {{
            ($head:literal, $from:expr) => {{
            ($k:expr) => {
            ($open:literal, [$($before:expr),*], $k:expr) => {{
            ($tag:expr $(, $c:expr)*) => {{
            (bytes.len() / 64)
            (new.into_iter()).for_each(|(i, nth)| rx.may_be_shared(k, ids[i], nth));
            (self.data_sig)(id).ok_or_else(|| format!("item {k} has no signature to compare"))?;
            (self.places.get_mut(it.name()).expect("pushed")).pop();
            ))
            )));
            )));
            )));
            )));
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
            ),
            );
            *more = 0;
            ..self.0
            .and_then(|()| Self::same_telescope("field", &read_fields, &named(fields)))
            .and_then(|t| rx.external(t).map(|()| t))
            .collect(),
            .collect();
            .collect();
            .collect::<Vec<_>>();
            .copied()
            .copied()
            .copied()
            .eq(was.level_names.iter().map(|l| &**l));
            .eq(was.level_names.iter().map(|l| &**l));
            .filter(|n| n.tag == tag::RECTY)
            .filter_map(|s| tables.strings.get(*s as usize).copied())
            .first()
            .flat_map(|n| n.ops.iter().skip(1).step_by(2))
            .flatten()
            .get(i as usize)
            .get(k as usize)
            .get(k)
            .iter()
            .iter()
            .iter()
            .map(String::as_str)
            .map(String::as_str)
            .map(|(ix, e)| (e.name(), ix))
            .map(|at| &self.text[at.clone()])
            .map(|s| s.name.clone())
            .map(|s| {
            .map_err(|m| format!("record `{}`: {m}", was.name))?;
            .map_err(|m| r.err(format!("reference {i} of the file's table: {m}")))?;
            .ok_or_else(|| format!("item {k}, of {} encoded", self.items.len()))
            .ok_or_else(|| {
            .sorts
            .strings
            .unwrap_or_default();
            .unwrap_or_else(|| {
            // (`(Sg ` and `(rec ` keep their space when there is no field)
            // (a call brings few items: sharing was measured to spare nothing)
            // (a constructor's kernel name carries its module like a sort's: mapped alike)
            // (a variable applied carries its mark, so that an unmarked word after `(` is a head)
            // (how many of the nodes are the type's)
            // (the payload's bytes in the order stored, each in hexadecimal: no extension is at hand
            // (the type's nodes are those that came with the statement, so the two share as they would have)
            // `((X p₁) p₂)`, as an application is listed
            // `λ*:φ. t` binds the proof of φ in t (written `*`, as the kernel's sexp reader has it)
            // No wildcard: a new form is sorted into one list or the other before this compiles.
            // the children two by two: `(sys (φ t) (ψ u))`
            // the forms above, read as another form
            // These hold handles, indices and interned names and levels only.
            // to print what they mean)
            0 => (base.to_string(), n),
            0 if !needed && !LISTING_ATOMS.contains(&self.name()) => self.written(),
            _ => (format!("{base}{n}"), n),
            _ => (self.nodes_of(k)?.len(), 0),
            _ => [None, None],
            _ => Err("what a body rests on reads as another list".into()),
            _ => Err(format!(
            _ => Err(self.r.err(format!("item {k} is not a data declaration"))),
            _ => None,
            _ => Ok(()),
            _ => return Err(format!("no data type `{n}` is installed")),
            _ => return Err(format!("no data type `{sn}` is installed")),
            _ => return Err(format!("no record `{n}` is installed")),
            _ => {}
            _ => {}
            _ if self.name() == "*" => "*".to_string(),
            above_new: false,
            again: Map::new(),
            begins,
            Bound::Label(name) => label_name(name),
            Bound::Name(name) => quote(name),
            boundary,
            bytes,
            bytes: &bytes,
            cons,
            cons,
            cons.push(ConSig {
            current_data: None,
            d.kernel_name()?;
            d.level_names()?;
            d.node_ix(&ids)
            d.node_ix(&ids)?;
            d.r.pos = begins[k];
            d.runs = Some(Runs {
            data_sigs: Vec::new(),
            debug_assert!(ci < me, "a child is written before its parent");
            debug_assert_eq!(Some(&i), self.level_ix.get(&self.g.terms.get_level(l)));
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.con_named(c)));
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.def_named(d)));
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.record_named(r)));
            debug_assert_eq!(Some(&i), self.ref_ix.get(&self.sort_named(s)));
            debug_assert_eq!(Some(&i), self.string_ix.get(&*self.g.terms.name_str(n)));
            DefBody::Assumed => self.g.prepare_assumed_definition(&name, &lrefs, ty),
            DefBody::Checked(body) => self.g.prepare_definition(&name, &lrefs, ty, body),
            DefBody::Sealed => self.g.prepare_sealed_definition(&name, &lrefs, ty),
            DefBody::Symbol(_) if !lrefs.is_empty() || self.g.terms().get(ty) != Tm::CofType => {
            DefBody::Symbol(bound) => self.g.prepare_symbol(&name, bound),
            DefBody::Withheld => {
            dims,
            done_names.push(name.to_string());
            Err("a data signature names its own declaration outside a boundary (a non-positive occurrence)".into())
            Err(NotReadBack(format!("the reader panicked: {why}")))
            Err(row) => {
            fields,
            fields,
            fields: read_fields,
            for &(k, number, ref part) in which {
            for _ in 0..nb {
            for _ in 0..nf {
            for _ in 0..nl.min(bytes.len()) {
            for it in std::mem::replace(&mut self.made, wider)
            for k in 0..a.len() {
            g,
            g.lookup(n)
            head = quote(name);
            ids.iter_mut().for_each(|t| *t = at.tm(*t));
            ids.push(match (held.get(i), &mut self.runs) {
            if !at_a_limit {
            if !same {
            if !seen.insert(t) {
            if *name != w.name {
            if d.r.u8()? != itag::DEF {
            if held.len() != of_the_type {
            if it.1 == sum && tm.is_some_and(|tm| self.g.terms().get(it.0) == tm) {
            if k == self.me {
            if k == self.me {
            if nb > self.r.left() {
            if nd > self.r.left() {
            if nf > self.r.left() {
            if own.as_ref().is_none_or(|own| own[i]) {
            if rn != wn.as_ref() || rt != wt {
            itag::DATA => {
            itag::DATA | itag::RECORD => {
            itag::DEF | itag::ASSUMED | itag::SEALED | itag::STATED => {
            itag::DEF | itag::ASSUMED | itag::SEALED | itag::SYMBOL | itag::STATED
            itag::DEF | itag::ASSUMED | itag::SEALED | itag::SYMBOL | itag::STATED => {
            itag::RECORD => {
            itag::SYMBOL => {
            item_cons: &item_cons,
            item_names: &item_names,
            ItemRef::Data(x) => data_roots(
            ItemRef::Data(x) => e.local_datas.insert(x, k as u32),
            ItemRef::Data(x) => Ok(x),
            ItemRef::Data(x) => Ok(x),
            ItemRef::Data(x) => {
            ItemRef::Def(d) => e.local_defs.insert(d, k as u32),
            ItemRef::Def(d) => {
            ItemRef::Def(d) => {
            ItemRef::Record(r) => e.local_records.insert(r, k as u32),
            ItemRef::Record(r) => {
            ItemRef::Record(r) => {
            items,
            items: Vec::new(),
            kind,
            labels: &labels,
            latest: Vec::new(),
            let at = out.len();
            let at = runs.write(rx.terms());
            let at_a_limit = too_deep.get() || visits.get() > PRINT_NODE_BUDGET;
            let children = work.len();
            let ci = index[&c];
            let dims: Vec<String> = (0..nd)
            let entries = (0..run.len()).map(|k| ts.arg(run, k)).collect();
            let entries = (0..run.len()).map(|k| ts.field(run, k)).collect();
            let held = as_written(rx.g.terms(), &[ty]).0;
            let id = self.g.terms.level_arg_id(ls, k);
            let ids = d.first_nodes(rx, k, usize::MAX, &held)?;
            let indices = self.telescope(ids)?;
            let its_type = out[begins..typed.unwrap_or(begins)].lines();
            let li = self.level(id);
            let marked = (self.r.bytes.get(self.r.pos)).is_some_and(|t| t & tag::OWN != 0);
            let mut boundary = Vec::with_capacity(nb);
            let mut fields = Vec::with_capacity(nf);
            let mut read = Ok(());
            let name = self.kernel_name()?;
            let name = self.kernel_name()?;
            let name = tables.strings[r.index(tables.strings.len(), "string")?];
            let nb = self.r.uint()? as usize;
            let nd = self.r.uint()? as usize;
            let nf = self.r.uint()? as usize;
            let nl = r.uint()? as usize;
            let no_listing = r.err(format!(
            let of_the_type = d.r.uint()? as usize;
            let said = no_listing.message.lines().chain(its_type);
            let said = String::from_iter(said.map(|it| format!("-- {it}\n")));
            let same = match (r, w) {
            let Some(ItemRef::Def(def)) = d.local[k] else {
            let sort = self.r.u32()?;
            let target_indices = self.node_list(ids)?;
            let tm = self.decode_node(rx, i, &ids)?;
            let ty = rx.g.def(def).expect("it has come in").ty;
            let why = panic
            let wider = vec![None; 2 * self.made.len()];
            let x = self.string()?.to_string();
            level,
            level,
            level,
            level,
            level_ids,
            level_ids: std::mem::take(&mut self.level_ids),
            level_ids: Vec::new(),
            level_names,
            level_names,
            level_names,
            level_names,
            levels,
            levels: std::mem::take(&mut self.levels),
            local: std::mem::take(&mut self.local),
            local: vec![None; n],
            local_cons: Map::new(),
            local_cons: std::mem::take(&mut self.local_cons),
            ls.push(self.level_id()?);
            made: Vec::new(),
            marks.set(0);
            marks: &marks,
            match f {
            match f {
            match o.get(k).copied().unwrap_or(0) as usize {
            me: k as u32,
            n.first = n.last.min(n.first.saturating_add(1));
            name,
            name,
            name,
            names
            names: g,
            names: std::mem::take(&mut self.names),
            names: vec![None; strings.len()],
            names: Vec::new(),
            natives: g.natives().iter().map(|(ix, e)| (e.name(), ix)).collect(),
            nodes.push(read_pnode(&mut r, i)?);
            nodes: &nodes,
            None => Ref::Def(
            None => Ref::Record(
            None => Ref::Sort(
            None => self.mark("?"),
            None => unknown(),
            None => {
            None;
            numbering: None,
            Ok(())
            Ok(row) => {
            ok(ts.get(t))?;
            other => out.push_str(&self.mark(&format!("‹tag {other}›"))),
            other => return Err(d.r.err(format!("unknown item tag {other}"))),
            other => return Err(r.err(format!("unknown item tag {other}"))),
            other => return Err(self.r.err(format!("node {i}: unknown term tag {other}"))),
            out += &(said + "\n");
            out.truncate(begins);
            out: Decoded {
            own_cons: &own_cons,
            own_sorts: &own_sorts,
            params,
            params,
            params,
            params: read_params,
            passed_over.push(DecodeError {
            places.insert(t, written.len() as u32);
            PNode { tag: tag::VAR, ops } => {
            pos: 0,
            put_uint(out, a.len() as u64);
            put_uint(out, u64::from(index[root]) + 1);
            put_uint(out, u64::from(li));
            put_uint(out, u64::from(me - ci));
            r.uint()?;
            r: Reader {
            read
            Ref::Con(s, n) => {
            Ref::Con(sort, con) => [Some(&**sort), Some(&**con)],
            Ref::Con(sort, con) => {
            Ref::Def(n) | Ref::Sort(n) | Ref::Record(n) => {
            Ref::Def(name) | Ref::Sort(name) | Ref::Record(name) => [Some(&**name), None],
            Ref::Def(name) | Ref::Sort(name) | Ref::Record(name) => items.push(name),
            refs,
            refs: &self.refs,
            reported.len()
            rests_on: Vec::new(),
            return (kept.clone(), kept.iter().copied().zip(0..).collect());
            return Err(
            return Err("it has another number of sorts or constructors".into());
            return Err("its level parameters or universe differ".into());
            return Err("its target indices or boundary read as other terms".into());
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!(
            return Err(format!("node {i} of item {k} reads as another node"));
            return Err(format!("the body of `{name}` reads as another term"));
            return Err(format!("the type of `{name}` reads as another term"));
            return Err(format!("{n} item(s), {} encoded", self.items.len()));
            return Err(format!("{} {what}(s), {} encoded", read.len(), was.len()));
            return Err(r.err("more nodes than bytes"));
            return Err(r.err(format!(
            return Err(self.r.err("a level-argument run longer than the body"));
            return Err(self.r.err("a telescope longer than the body"));
            return Err(self.r.err("a term list longer than the body"));
            return Err(self.r.err("more constructors than bytes"));
            return Err(self.r.err("more level parameters than bytes"));
            return Err(self.r.err("more sorts than bytes"));
            return Err(self.r.err(format!(
            return Err(self.r.err(format!(
            return Err(self.r.err(format!(
            return Err(self.r.err(format!("node {i}: a child at distance {d}")));
            return Err(self.r.err(format!("node {i}: a {what} run of length {n}")));
            return i;
            return i;
            return i;
            return i;
            return i;
            return i;
            return i;
            return i;
            return i;
            return Ok(*first);
            return Ok(*run);
            return Ok(antt_terms::syntax::Args::NONE);
            return Ok(id);
            return Ok(ts.args(&xs));
            return out.push_str(&self.mark("‹bad child›"));
            return out.push_str(&self.mark("‹…›"));
            roots.push(*m);
            roots.push(*phi);
            row = (row + 1) & last;
            rows: 0,
            run.into_iter().map(|(n, t)| (ts.name_str(n), t)).collect()
            runs.stated.clear();
            runs: None,
            rx.g.set_unfold_rank(after);
            s == t && levels(l, m)
            self.above_new = false;
            self.args.entry(entries).or_insert(run);
            self.current = Some((k, self.nodes_of(k)?, 0));
            self.encode_node(out, t, i as u32, &index, item)?;
            self.fields.entry(entries).or_insert(run);
            self.forget_the_latest();
            self.g.set_unfold_rank(n.first);
            self.local[k] = None;
            self.local_cons.remove(&(k as u32));
            self.new_args.clear();
            self.new_fields.clear();
            self.r.err(format!(
            self.targets[i] = (self.refs.get(i)).and_then(|it| resolve(rx.source(), it).ok());
            self.too_deep.set(true);
            Self::same_con(r, w).map_err(|m| format!("constructor `{}`: {m}", w.name))?;
            Self::same_telescope("index", indices, &w.indices)
            skip => format!("{}@{skip}", self.written()),
            Some(&k) => Ref::LocalCon(k, c.con),
            Some(&k) => Ref::LocalDef(k),
            Some(&k) => Ref::LocalRecord(k),
            Some(&k) => Ref::LocalSort(k, s.sort),
            Some((at, nodes, read)) if at == k => (nodes.len(), read),
            Some(DataName::Record(r)) => Target::Record(r),
            Some(DataName::Sort(s)) => Target::Sort(s),
            Some(DataName::Sort(s)) => {
            Some(ItemRef::Def(d)) if self.lists.1.get(&d) == Some(&these) => Ok(()),
            Some(l) => l.show_with(&|p: LevelParam| {
            Some(Ref::Con(s, c)) => format!("{}.{}", quote(s), quote(c)),
            Some(Ref::Def(n) | Ref::Sort(n) | Ref::Record(n)) => quote(n),
            Some(Ref::LocalCon(k, c)) => match cons(*k).and_then(|v| v.get(*c as usize)) {
            Some(Ref::LocalDef(k) | Ref::LocalRecord(k)) => names(*k)
            Some(Ref::LocalSort(k, s)) => names(*k)
            sort,
            sorts,
            sorts,
            sorts.push(SortSig { name, indices });
            stack,
            std::panic::resume_unwind(panic)
            strings,
            strings,
            t => Err(self
            t => Err(self
            t => Err(self
            t => Err(self
            tables: &tables,
            tag::APP => Tm::App(self.child(i, ids)?, self.child(i, ids)?),
            tag::APP => {
            tag::BIND => under!("(", [], 1),
            tag::BIND => {
            tag::BOX => run!("box", 0),
            tag::BOX => Tm::Box(self.run(ts, i, ids, "box", |n| n >= 4 && (n - 4) % 3 == 0)?),
            tag::CAP => run!("cap", 0),
            tag::CAP => Tm::Cap(self.run(ts, i, ids, "cap", |n| n >= 4 && n % 2 == 0)?),
            tag::CLAM => under!("(clam ", [], 1),
            tag::CLAM => {
            tag::COE => form!("coe", 0, 1, 2, 3),
            tag::COE => Tm::Coe(
            tag::COFAND => form!("and", 0, 1),
            tag::COFAND => Tm::CofAnd(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFBOT => out.push_str("bot"),
            tag::COFBOT => Tm::CofBot,
            tag::COFEQ => form!("=", 0, 1),
            tag::COFEQ => Tm::CofEq(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFOR => form!("or", 0, 1),
            tag::COFOR => Tm::CofOr(self.child(i, ids)?, self.child(i, ids)?),
            tag::COFSYM => out.push_str(&format!("(sym {})", self.reference(o[0]))),
            tag::COFSYM => Tm::CofSym(self.def_id(rx)?),
            tag::COFTOP => out.push_str("top"),
            tag::COFTOP => Tm::CofTop,
            tag::COFTYPE => out.push('F'),
            tag::COFTYPE => Tm::CofType,
            tag::CON => {
            tag::CON => {
            tag::DATATY => global!("data"),
            tag::DATATY => {
            tag::DEF => global!("def"),
            tag::DEF => {
            tag::ELIM => global!("elim"),
            tag::ELIM => {
            tag::EXT => under!("(Ext ", [], 1),
            tag::EXT => {
            tag::EXTAPP => run!("eapp", 0),
            tag::EXTAPP => Tm::ExtApp(self.run(ts, i, ids, "extension-application", |n| n >= 2)?),
            tag::EXTBODY => Tm::ExtBody(self.child(i, ids)?, self.child(i, ids)?),
            tag::EXTBODY => {
            tag::EXTLAM => under!("(elam ", [], 1),
            tag::EXTLAM => {
            tag::FCOE => form!("fcoe", 0, 1, 2, 3),
            tag::FCOE => Tm::FCoe(
            tag::HCOM => run!("hcom", 0),
            tag::HCOM => Tm::HCom(self.run(ts, i, ids, "hcom", |n| n >= 4 && n % 2 == 0)?),
            tag::I0 => out.push_str("i0"),
            tag::I0 => Tm::I0,
            tag::I1 => out.push_str("i1"),
            tag::I1 => Tm::I1,
            tag::ILAM => under!("(ilam ", [], 1),
            tag::ILAM => {
            tag::INS => form!("in_s", 0),
            tag::INS => Tm::InS(self.child(i, ids)?),
            tag::ITYPE => out.push('I'),
            tag::ITYPE => Tm::IType,
            tag::LAM => under!("(lam ", [], 1),
            tag::LAM => {
            tag::LAMP => Tm::LamP(self.child(i, ids)?, self.child(i, ids)?),
            tag::LAMP => {
            tag::LET => under!("(let ", [1, 2], 3),
            tag::LET => {
            tag::LIT => {
            tag::LIT => {
            tag::OUTS => form!("out_s", 0),
            tag::OUTS => Tm::OutS(self.child(i, ids)?),
            tag::PATHCON => global!("pcon"),
            tag::PATHCON => {
            tag::PI => under!("(Pi ", [1], 2),
            tag::PI => {
            tag::PRF => out.push('*'),
            tag::PRF => Tm::Prf,
            tag::PRFTYPE => form!("Prf", 0),
            tag::PRFTYPE => Tm::PrfType(self.child(i, ids)?),
            tag::PROJ => {
            tag::PROJ => {
            tag::RECORDTY => global!("record"),
            tag::RECORDTY => {
            tag::RECTY | tag::REC => {
            tag::RECTY | tag::REC => {
            tag::SPEC => Tm::Spec(self.run(ts, i, ids, "tcoe's line", |n| n >= 1)?),
            tag::SPEC => {
            tag::SUBTY => form!("Sub", 0, 1, 2),
            tag::SUBTY => Tm::SubTy(
            tag::SYS => Tm::Sys(self.run(ts, i, ids, "system", |n| n % 2 == 0)?),
            tag::SYS => {
            tag::TCOE => run!("tcoe", 0),
            tag::TCOE => Tm::TCoe(self.run(ts, i, ids, "tcoe", |n| n >= 4)?),
            tag::THE => form!("the", 0, 1),
            tag::THE => Tm::The(self.child(i, ids)?, self.child(i, ids)?),
            tag::TYPE => Tm::Type(self.level_id()?),
            tag::TYPE => {
            tag::V => form!("V", 0, 1, 2, 3),
            tag::V => Tm::V(
            tag::VAR => Tm::Var(Ix(self.r.u32()?)),
            tag::VAR => {
            tag::VIN => run!("vin", 0),
            tag::VIN => Tm::VIn(self.run(ts, i, ids, "vin", |n| n == 6)?),
            tag::VPROJ => run!("vproj", 0),
            tag::VPROJ => Tm::VProj(self.run(ts, i, ids, "vproj", |n| n == 5)?),
            Target::Con(c, _) => ItemRef::Data(c.data),
            Target::Con(c, nfields) => Ok((c, Some(nfields))),
            Target::Def(d) => ItemRef::Def(d),
            Target::Def(d) => Ok(d),
            Target::LocalCon(k, con) => {
            Target::LocalDef(_)
            Target::LocalDef(k) => match self.local_item(k)? {
            Target::LocalRecord(k) => match self.local_item(k)? {
            Target::LocalSort(k, sort) => Ok(SortRef {
            Target::Record(r) => ItemRef::Record(r),
            Target::Record(r) => Ok(r),
            Target::Sort(s) => ItemRef::Data(s.data),
            Target::Sort(s) => Ok(s),
            target_indices,
            targets: std::mem::take(&mut self.targets),
            targets: vec![None; refs.len()],
            terms,
            text,
            Tm::App(f, u) => node!(tag::APP, f, u),
            Tm::Bind(x, a) | Tm::ILam(x, a) | Tm::CLam(x, a) | Tm::Ext(x, a) | Tm::ExtLam(x, a) => {
            Tm::Box(a) => {
            Tm::Cap(a) => {
            Tm::Coe(a, b, c, d) => node!(tag::COE, a, b, c, d),
            Tm::CofAnd(a, b) => node!(tag::COFAND, a, b),
            Tm::CofBot => out.push(tag::COFBOT),
            Tm::CofEq(a, b) => node!(tag::COFEQ, a, b),
            Tm::CofOr(a, b) => node!(tag::COFOR, a, b),
            Tm::CofSym(d) => {
            Tm::CofTop => out.push(tag::COFTOP),
            Tm::CofType => out.push(tag::COFTYPE),
            Tm::Con(c, a) => {
            Tm::Con(r, _) | Tm::PathCon(r, _) if r.data == own && r.con as usize >= k => {
            Tm::DataTy(s, _) | Tm::Elim(s, _) if s.data == own && s.sort >= nsorts => Err(format!(
            Tm::DataTy(s, ls) => {
            Tm::Def(..)
            Tm::Def(d, ls) => {
            Tm::Elim(s, ls) => {
            Tm::ExtApp(a) => {
            Tm::ExtBody(a, b) => node!(tag::EXTBODY, a, b),
            Tm::FCoe(a, b, c, d) => node!(tag::FCOE, a, b, c, d),
            Tm::HCom(a) => {
            Tm::I0 => out.push(tag::I0),
            Tm::I1 => out.push(tag::I1),
            Tm::InS(a) => node!(tag::INS, a),
            Tm::IType => out.push(tag::ITYPE),
            Tm::Lam(x, b) => {
            Tm::LamP(a, b) => node!(tag::LAMP, a, b),
            Tm::Let(x, a, d, u) => {
            Tm::Lit(l) => {
            Tm::Meta(_) => {
            Tm::OutS(a) => node!(tag::OUTS, a),
            Tm::PathCon(c, ls) => {
            Tm::Pi(x, a, b) => {
            Tm::Prf => out.push(tag::PRF),
            Tm::PrfType(a) => node!(tag::PRFTYPE, a),
            Tm::Proj(u, f) => {
            Tm::RecordTy(r, ls) => {
            Tm::RecTy(fs) | Tm::Rec(fs) => {
            Tm::Spec(a) => {
            Tm::SubTy(a, b, c) => node!(tag::SUBTY, a, b, c),
            Tm::Sys(a) => {
            Tm::TCoe(a) => {
            Tm::The(a, u) => node!(tag::THE, a, u),
            Tm::Type(l) => {
            Tm::V(a, b, c, d) => node!(tag::V, a, b, c, d),
            Tm::Var(_)
            Tm::Var(Ix(i)) => {
            Tm::VIn(a) => {
            Tm::VProj(a) => {
            too_deep: &too_deep,
            ts.each_child(t, &mut |c| work.push((c, false)));
            ts.each_child(t, &mut |c| work.push(c));
            under,
            v.push((x, self.node_ix(ids)?));
            visits: &visits,
            work.push((t, true));
            work[children..].reverse();
            written.push(t);
            xs.push(self.child(i, ids)?);
            {
            | Target::LocalCon(..)
            | Target::LocalRecord(_) => return Ok(()),
            | Target::LocalSort(..)
            | Tm::App(..)
            | Tm::Bind(..)
            | Tm::Box(_)
            | Tm::Cap(_)
            | Tm::CLam(..)
            | Tm::Coe(..)
            | Tm::CofAnd(..)
            | Tm::CofBot
            | Tm::CofEq(..)
            | Tm::CofOr(..)
            | Tm::CofSym(_)
            | Tm::CofTop
            | Tm::CofType
            | Tm::Con(..)
            | Tm::DataTy(..)
            | Tm::Elim(..)
            | Tm::Ext(..)
            | Tm::ExtApp(_)
            | Tm::ExtBody(..)
            | Tm::ExtLam(..)
            | Tm::FCoe(..)
            | Tm::HCom(_)
            | Tm::I0
            | Tm::I1
            | Tm::ILam(..)
            | Tm::InS(_)
            | Tm::IType
            | Tm::Lam(..)
            | Tm::LamP(..)
            | Tm::Let(..)
            | Tm::Lit(_)
            | Tm::Meta(_)
            | Tm::OutS(..)
            | Tm::PathCon(..)
            | Tm::Pi(..)
            | Tm::Prf
            | Tm::PrfType(_)
            | Tm::Proj(..)
            | Tm::Rec(_)
            | Tm::RecordTy(..)
            | Tm::RecTy(_)
            | Tm::Spec(_)
            | Tm::SubTy(..)
            | Tm::Sys(_)
            | Tm::TCoe(_)
            | Tm::The(..)
            | Tm::Type(_)
            | Tm::V(..) => read == was,
            | Tm::VIn(_)
            | Tm::VProj(_) => false,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            }),
            }),
            });
            });
            });
            });
            },
            },
            },
            },
            },
            };
            };
            };
            }};
            }};
            }};
            }};
            }};
        && bodyless_read != reported.len()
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
        (0..n).map(|_| self.node_ix(ids)).collect()
        (0..n).map(|_| self.string().map(str::to_string)).collect()
        (children.drain(..).filter(bound)).for_each(|(c, _)| own[places[&c] as usize] = true);
        (from..).map(numbered).find(free).expect("one is free")
        (made, places)
        (read, rx.out)
        (roots, first): (&[TmId], usize),
        (self.places.get(name)).is_some_and(|places| !places.is_empty())
        (Tm::Con(c, a), Tm::Con(d, b)) => c == d && args(a, b),
        (Tm::DataTy(s, l), Tm::DataTy(t, m)) | (Tm::Elim(s, l), Tm::Elim(t, m)) => {
        (Tm::Def(d, l), Tm::Def(e, m)) => d == e && levels(l, m),
        (Tm::ExtApp(a), Tm::ExtApp(b))
        (Tm::PathCon(c, l), Tm::PathCon(d, m)) => c == d && levels(l, m),
        (Tm::RecordTy(r, l), Tm::RecordTy(s, m)) => r == s && levels(l, m),
        (Tm::RecTy(f), Tm::RecTy(g)) | (Tm::Rec(f), Tm::Rec(g)) => fields(f, g),
        ) {
        )));
        ),
        *more += 1;
        *read = i + 1;
        .collect()
        .map(|l| format!(" {}", variable(env, l, false)))
        // (a root comes after all that it reaches)
        // (after an error nothing of this call is admitted: the caller abandons what was prepared)
        // (entries may repeat one child, so `i` does not bound `n`; the bytes left do)
        // (only a definition has a first root, its type; the other items share nothing)
        // (the writer's own check of what it wrote: whether a READER takes it is the reader's)
        // `(head c₀ c₁ …)` over the children named
        // `(head c₀ c₁ …)` over the run of children whose length stands at `from` (a space after
        // `(head g ℓ…)`: the global `o[0]` at the levels whose number stands at `o[1]`
        // `(head x b)`: child `k` under the binder named by string `o[0]`; the children in `before`
        // a child is a back-distance 1 ≤ Δ ≤ i; anything else (which the loader refuses) prints
        // a child: its back-distance (children are earlier in the file by construction)
        // a definition's name and level names come BEFORE its nodes, a declaration's after
        // a resource limit is the session's to report, not a finding about the bytes
        // an item's names and constructors: an earlier item's, or this declaration's own so far
        // as a marker rather than recursing — Δ = 0 would be this node itself
        // child `k`
        // goes by the names in scope, and `write` leaves those as it found them)
        // module's does) is not followed to the end
        // stand between the name and it, outside the binder (the name can be chosen first: it
        // the head also when the run is empty)
        // the listing prints a tree: a body whose sharing makes that tree enormous (no honest
        // the nodes, standalone
        // this item's names, for local references from later items (filled in as it is read)
        ],
        _ => false,
        _ => match was {
        _: usize,
        a.len() == b.len() && (0..a.len()).all(|k| ts.arg(a, k) == ts.arg(b, k))
        a.len() == b.len() && (0..a.len()).all(|k| ts.field(a, k) == ts.field(b, k))
        a.len() == b.len() && (0..a.len()).all(|k| ts.level_arg_id(a, k) == ts.level_arg_id(b, k))
        above_new: false,
        after: u128,
        again: Map::new(),
        all.filter(move |it| !outside.contains(it))
        at
        begins.push(d.r.pos);
        body: DefBody,
        body: DefBody,
        body: DefBody,
        bodyless: &Bodyless,
        bodyless: &Bodyless,
        bodyless_read += usize::from(d.item(rx, k, bodyless, false)?);
        cons_met: Map::new(),
        current: None,
        current_data: None,
        data_sig,
        defs_met: Map::new(),
        Err(None)
        Err(panic) => {
        Err(panic) if panic.is::<antt_terms::store::ResourceLimitExceeded>() => {
        Err(row)
        f.write_str(&self.0)
        for (at, ((rn, rt), (wn, wt))) in read.iter().zip(was).enumerate() {
        for (at, (r, w)) in fields.iter().zip(&was.fields).enumerate() {
        for (i, &t) in nodes.iter().enumerate() {
        for (phi, m) in &c.boundary {
        for (r, w) in cons.iter().zip(&was.cons) {
        for (SortSig { name, indices }, w) in sorts.iter().zip(&was.sorts) {
        for _ in 0..n {
        for _ in 0..n {
        for _ in 0..n {
        for _ in 0..nc {
        for _ in 0..ns {
        for f in &c.fields {
        for f in &c.fields {
        for i in 0..n {
        for i in 0..n {
        for it in self.bound.drain(depth..) {
        for k in 0..ls.len() {
        for k in std::mem::take(&mut self.latest) {
        for root in &roots[..first] {
        for run in self.new_args.drain(..).map(|it| at.args(it)) {
        for run in self.new_fields.drain(..).map(|it| at.fields(it)) {
        g,
        g,
        g,
        g: &mut Globals,
        g: &mut Globals,
        held: &[TmId],
        i
        i
        i
        i
        i
        i
        i
        i
        i
        i: usize,
        i: usize,
        ids: &[TmId],
        ids: &[TmId],
        if !l.params_below(nparams as u32) {
        if !matches!(self.current, Some((at, ..)) if at == k) {
        if !name.starts_with(self.under) {
        if !same_node(ts, tm, ts.get(was)) {
        if (if stated { DefBody::Withheld } else { was.body }) != body {
        if *level_names != was.level_names || *level != was.level {
        if *name != was.name || *sort != was.sort || *dims != was.dims {
        if *target_indices != was.target_indices || *boundary != was.boundary {
        if 2 * self.rows > self.made.len() {
        if children_written {
        if d == 0 || d > i {
        if fields.len() != was.fields.len() {
        if let Some(&i) = self.cons_met.get(&c) {
        if let Some(&i) = self.defs_met.get(&d) {
        if let Some(&i) = self.level_ix.get(&l) {
        if let Some(&i) = self.levels_met.get(&l) {
        if let Some(&i) = self.names_met.get(&n) {
        if let Some(&i) = self.records_met.get(&r) {
        if let Some(&i) = self.ref_ix.get(&r) {
        if let Some(&i) = self.sorts_met.get(&s) {
        if let Some(&i) = self.string_ix.get(s) {
        if let Some((me, id)) = self.current_data
        if let Some(kept) = self.0.borrow().get(roots) {
        if let Some(n) = &mut self.numbering {
        if let Some(run) = (!self.above_new).then(|| runs.args.get(&xs[..])).flatten() {
        if let Some(runs) = &mut self.runs {
        if let Some(runs) = d.runs.as_mut().filter(|_| kind != itag::SEALED) {
        if marks.get() > 0 {
        if matches!(
        if n != begins.len() || begins.first().is_some_and(|first| *first != r.pos) {
        if n != self.items.len() {
        if n > r.left() {
        if n > self.r.left() {
        if n > self.r.left() {
        if n > self.r.left() {
        if n > self.r.left() {
        if n > self.r.left() {
        if n > self.r.left() || !ok(n) {
        if name != *was.name || !same_levels {
        if name != *was.name || !same_levels || level != was.level {
        if names_own(tm) {
        if nc > self.r.left() {
        if ns > self.r.left() {
        if read != encoded {
        if read.is_err() {
        if read.len() != was.len() {
        if self.listed.contains(&named) {
        if self.shares_nothing {
        if self.stack.exhausted() {
        if self.targets[i].is_none() {
        if sorts.len() != was.sorts.len() || cons.len() != was.cons.len() {
        if std::mem::replace(taken_by, k as u32) != k as u32 {
        if ty != was.ty {
        if visits > PRINT_NODE_BUDGET || self.too_deep.get() {
        if xs.is_empty() {
        index: &Map<TmId, u32>,
        item: &str,
        item: &str,
        item_cons.push(own_cons.into_inner());
        item_names.push(done_names);
        items,
        k: usize,
        k: usize,
        k: usize,
        k: usize,
        kept.unwrap_or_else(|| self.with_places(ts, roots).0)
        l.show_with(&|p: LevelParam| {
        labels.dedup();
        labels.sort_unstable();
        let (_, encoded, read) = self.current.as_mut().expect("set above");
        let (Bound::Label(name) | Bound::Name(name)) = self;
        let (encoded, read) = match self.current.take() {
        let (first, _, taken_by, more) = self.made[row].as_mut().expect("a full row");
        let (kind, begins, mut typed) = (r.u8()?, out.len(), None);
        let (levels, refs) = (tables.levels, tables.refs);
        let (made, places) = as_written(ts, roots);
        let (mut has_no_body, kind) = (false, d.r.u8()?);
        let (mut head, mut level_names): (String, Vec<&str>) = (String::new(), Vec::new());
        let (mut ids, mut new): (Vec<TmId>, _) = (Vec::with_capacity(n), Vec::new());
        let (nodes, index) = self.lists.with_places(self.g.terms, roots);
        let (params, fields) = record_telescopes(ts, was);
        let (read, out) = self.reading(g, under, |d, rx, begins| {
        let (terms, items) = (g.terms(), Installed::of(g));
        let a_record_type = matches!(ts.get(t), Tm::RecTy(_));
        let all = self.strings.iter().map(|at| &self.text[at.clone()]);
        let args_run = |out: &mut Vec<u8>, a: antt_terms::syntax::Args| {
        let at = ts.write_draft(&mut self.draft);
        let base = self.s(s);
        let bound = |&(_, binders): &(TmId, u32)| binders > 0 || a_record_type;
        let ch = |k: usize| -> usize {
        let ch = |out: &mut Vec<u8>, c: TmId| {
        let cons = |k: u32| -> Option<&[(u32, String)]> {
        let ConSig {
        let d = self.r.uint()? as usize;
        let d = self;
        let DataSig {
        let fields = self.telescope(ids)?;
        let free = |(name, _): &(String, u32)| {
        let from = env.next.get(&s).copied().unwrap_or(0);
        let home = rx.g.set_home(under.len());
        let i = self.level_value(v);
        let i = self.levels.len() as u32;
        let i = self.r.index(ids.len(), "node")?;
        let i = self.r.index(self.level_ids.len(), "level")?;
        let i = self.r.index(self.levels.len(), "level")?;
        let i = self.r.index(self.names.len(), "string")?;
        let i = self.r.index(self.strings.len(), "string")?;
        let i = self.r.index(self.targets.len(), "reference")?;
        let i = self.reference(self.con_named(c));
        let i = self.reference(self.def_named(d));
        let i = self.reference(self.record_named(r));
        let i = self.reference(self.sort_named(s));
        let i = self.refs.len() as u32;
        let i = self.string(&s);
        let i = self.strings.len() as u32;
        let id = p.id();
        let id = p.id();
        let id = p.id();
        let id = self.data_id(k)?;
        let item = (self.current.as_ref()).map(|(k, ..)| self.item(*k));
        let ItemRef::Def(id) = self.item(k)? else {
        let ItemRef::Record(id) = self.item(k)? else {
        let kept = self.0.borrow().get(roots).cloned();
        let l = self.levels[i].clone();
        let last = self.made.len() - 1;
        let level = self.declared_level(level_names.len())?;
        let level = self.declared_level(level_names.len())?;
        let level_ids = (self.0.levels.iter().map(|l| g.terms().level(l.clone()))).collect();
        let level_names = self.level_names()?;
        let level_names = self.level_names()?;
        let lrefs: Vec<&str> = level_names.iter().map(String::as_str).collect();
        let made = self.runs.as_mut().map(|runs| &mut runs.levels);
        let made: Nodes = made.into();
        let mut cons = Vec::with_capacity(nc);
        let mut d = Decoder {
        let mut done_names: Vec<String> = Vec::new();
        let mut it = own[at];
        let mut labels: Vec<&str> = nodes
        let mut latest = Vec::new();
        let mut ls = Vec::with_capacity(n);
        let mut nodes: Vec<PNode> = Vec::with_capacity(n);
        let mut out = String::new();
        let mut r = Reader {
        let mut row = sum as usize & last;
        let mut rx = Preparing {
        let mut sorts = Vec::with_capacity(ns);
        let mut text = String::new();
        let mut v = Vec::with_capacity(n);
        let mut work: Vec<TmId> = roots.to_vec();
        let mut xs = Vec::with_capacity(n);
        let n = (self.r.uint()? as usize).min(most);
        let n = r.uint()? as usize;
        let n = r.uint()? as usize;
        let n = self.r.uint()? as usize;
        let n = self.r.uint()? as usize;
        let n = self.r.uint()? as usize;
        let n = self.r.uint()? as usize;
        let n = self.r.uint()? as usize;
        let name = self.kernel_name()?;
        let name = self.string()?;
        let name = sig
        let named = match t {
        let named = |run: Vec<(Name, TmId)>| -> Vec<(std::sync::Arc<str>, TmId)> {
        let names = |k: u32| -> Option<&[String]> {
        let nc = self.r.uint()? as usize;
        let nearer = places.len() - places.partition_point(|at| *at <= l);
        let ns = self.r.uint()? as usize;
        let nth = (*first, *more);
        let nth = nth.or_else(|| match self.row(Some(tm), sum) {
        let numbered = |n: u32| match n {
        let o = &node.ops;
        let outside = self.refs.iter().flat_map(|it| match it {
        let outside: crate::hashed::Set<&str> = outside.flatten().collect();
        let own = (first > 0).then(|| its_own(self.g.terms, roots, &nodes, &index));
        let own_cons = self.own_cons.borrow();
        let own_cons: std::cell::RefCell<Vec<(u32, String)>> = Default::default();
        let own_sorts = self.own_sorts.borrow();
        let own_sorts: std::cell::RefCell<Vec<String>> = Default::default();
        let p = match body {
        let p = self.g.prepare_data(sig.clone());
        let p = self.g.prepare_record(&sig);
        let p = SxPrinter {
        let params = self.telescope(ids)?;
        let params = self.telescope(ids)?;
        let places = self.places.entry(it.name().to_string()).or_default();
        let places = self.places.get(self.bound[l].name()).expect("pushed");
        let read = read(&mut d, &mut rx, &self.begins);
        let read = self.reading(g, under, |d, rx, begins| {
        let RecordSig {
        let roots: Vec<TmId> = c.boundary.iter().flat_map(|(p, m)| [*p, *m]).collect();
        let row = self.row(Some(tm), sum_of(tm)).map_err(|_| None)?;
        let run = ts.draft_args(&mut runs.draft, &xs);
        let s = self.g.terms.name_str(n);
        let same_levels = level_names
        let same_levels = level_names
        let Some(&was) = encoded.get(i) else {
        let Some(node) = self.nodes.get(i) else {
        let Some(runs) = &mut self.runs else {
        let stated = self.lists.1.contains_key(&id);
        let strings = (tables.strings.iter())
        let strings: Vec<&str> = (self.strings.iter())
        let sum = sum_of(tm);
        let summands = Vec::from_iter(summands.iter().map(|&(p, k)| (LevelParam(p), k)));
        let t = resolve(rx.source(), rf)
        let t = self.r.u8()? & !tag::OWN;
        let tables = read_tables(&mut r)?;
        let tm = self.g.terms().get(node);
        let too_deep = std::cell::Cell::new(false);
        let ts = rx.terms();
        let ts = rx.terms();
        let ts = self.g.terms;
        let ts = self.g.terms;
        let ts = self.g.terms;
        let unknown = || self.mark("‹?›");
        let v = self.g.terms.get_level(l);
        let visits = self.visits.get() + 1;
        let visits = std::cell::Cell::new(0u64);
        let was =
        let was = self.g.items.def(id).expect("an admitted definition");
        let was = self.g.items.record(id).expect("an admitted record");
        Level::from_summands(n, &summands)
        level_ids,
        level_ix: TextMap::default(),
        level_names: Vec<String>,
        level_names: Vec<String>,
        level_names: Vec<String>,
        levels: tables.levels,
        levels: Vec::new(),
        levels_met: Map::new(),
        listed: items.iter().copied().collect(),
        lists,
        lists,
        local: Vec::new(),
        local_cons: Map::new(),
        local_datas: Map::new(),
        local_defs: Map::new(),
        local_records: Map::new(),
        macro_rules! child {
        macro_rules! form {
        macro_rules! global {
        macro_rules! node {
        macro_rules! run {
        macro_rules! under {
        made: vec![
        match *it {
        match *it {
        match it {
        match item.transpose()? {
        match kind {
        match kind {
        match nearer {
        match node.tag {
        match r {
        match self {
        match self.item(k)? {
        match self.local_datas.get(&c.data) {
        match self.local_datas.get(&s.data) {
        match self.local_defs.get(&d) {
        match self.local_item(k)? {
        match self.local_records.get(&r) {
        match self.nodes.get(i)? {
        match self.tables.levels.get(i as usize) {
        match self.tables.refs.get(i as usize) {
        match self.target(rx)? {
        match self.target(rx)? {
        match self.target(rx)? {
        match self.target(rx)? {
        match ts.get(t) {
        me: u32,
        most: usize,
        mut strings, refs, ..
        name
        name: String,
        name: String,
        name: String,
        names: vec![None; tables.strings.len()],
        names_met: Map::new(),
        natives: (rx.source().items.natives.set().iter())
        NodeLists(Default::default(), bodies)
        nth.inspect(|nth| _ = self.again.entry(*nth).or_insert(node));
        numbering,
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
        Ok(*self.names[i].get_or_insert_with(|| ts.name(self.strings[i])))
        Ok(DataSig {
        Ok(Err(e)) => Err(NotReadBack(e.to_string())),
        Ok(has_no_body)
        Ok(id)
        Ok(id)
        Ok(id)
        Ok(id)
        Ok(id)
        Ok(id)
        Ok(ids)
        Ok(ids[i - d])
        Ok(ids[i])
        Ok(index)
        Ok(l)
        Ok(match self.item(k)? {
        Ok(match t {
        Ok(name.to_string())
        Ok(Ok(begins)) => Ok(begins),
        Ok(once(made, ls, |ls| ts.level_args_once(ls)))
        Ok(Opened::read(bytes, begins)?.on(g))
        Ok(out)
        Ok(RecordSig {
        Ok(run)
        Ok(self.g.next_data_id())
        Ok(self.g.terms().add(tm))
        Ok(self.level_ids[i])
        Ok(self.lists.of(self.g.terms, &self.roots(k)?))
        Ok(self.strings[i])
        Ok(TablesRead(Opened {
        Ok(v)
        Ok(was)
        ok: impl Fn(usize) -> bool,
        Opened {
        out
        out: &mut Vec<u8>,
        out: &mut Vec<u8>,
        out: Decoded {
        outside.extend(c.target_indices.iter().copied());
        outside.extend(s.indices.iter().map(|(_, t)| *t));
        own[at] = it;
        places.push(self.bound.len());
        put_level(&mut out, l);
        put_ref(&mut out, r, |name| e.string_ix[name]);
        put_str(&mut out, s);
        put_uint(out, ls.len() as u64);
        put_uint(out, nodes.len() as u64);
        put_uint(out, off);
        put_uint(out, u64::from(p.0));
        r,
        read.0
        read: &[(String, TmId)],
        read: impl FnOnce(&mut Decoder<'_>, &mut Preparing<'_>, &[usize]) -> R,
        read?;
        read_items(bytes, &mut rx, under, &Bodyless::Any, None)
        records_met: Map::new(),
        Ref::Con(sn, cn) => match g.lookup_data(sn) {
        Ref::Def(n) => Target::Def(
        Ref::LocalCon(k, c) => Target::LocalCon(*k, *c),
        Ref::LocalDef(k) => Target::LocalDef(*k),
        Ref::LocalRecord(k) => Target::LocalRecord(*k),
        Ref::LocalSort(k, s) => Target::LocalSort(*k, *s),
        Ref::Record(n) => match g.lookup_data(n) {
        Ref::Sort(n) => match g.lookup_data(n) {
        ref_ix: TextMap::default(),
        refs: &[],
        refs: Vec::new(),
        rests_on: Vec::new(),
        rests_on: Vec<Result<usize, String>>,
        return Err(d.r.err("bytes after the last item"));
        return Err(d.r.err("more items than bytes"));
        return Err(d.r.err(format!(
        return Err(r.err("bytes after the last item"));
        return Err(r.err("more items than bytes"));
        return make(&entries);
        return run;
        roots.extend(c.target_indices.iter().copied());
        roots.extend(s.indices.iter().map(|(_, t)| *t));
        rows: 0,
        runs,
        runs.new_args.push(run);
        rx.g.set_home(home);
        rx.g.set_unfold_rank(n.after);
        rx: &dyn Receiver,
        rx: &mut dyn Receiver,
        rx: &mut dyn Receiver,
        self.0.borrow_mut().insert(roots.into(), made.clone());
        self.above_new = true;
        self.above_new |= ids[i - d].is_scratch();
        self.again.get(&nth).copied().ok_or(Some(nth))
        self.all_nodes_read(k)?;
        self.all_nodes_read(k)?;
        self.all_nodes_read(k)?;
        self.bound.push(it);
        self.bound[l].past(nearer, needed)
        self.cons_met.insert(c, i);
        self.defs_met.insert(d, i);
        self.first_nodes(rx, k, usize::MAX, &[])
        self.g
        self.g.terms
        self.g.terms()
        self.items
        self.latest = latest;
        self.level_ids = d.level_ids;
        self.level_ix.insert(l, i);
        self.levels = d.levels;
        self.levels.push(l.clone());
        self.levels_met.insert(l, i);
        self.local
        self.local = d.local;
        self.local.get(k).copied().flatten()
        self.local_cons = d.local_cons;
        self.names = d.names;
        self.names.lookup(name)
        self.names.lookup_data(name)
        self.names_met.insert(n, i);
        self.out.data_sigs.push((id, sig));
        self.out.items.push(PreparedItem::Data(p));
        self.out.items.push(PreparedItem::Def(p));
        self.out.items.push(PreparedItem::Record(p));
        self.out.names.push(name);
        self.out.names.push(name);
        self.out.names.push(sig.name);
        self.records_met.insert(r, i);
        self.ref_ix.insert(r, i);
        self.refs.push(r.clone());
        self.rests_on = these;
        self.rows += 1;
        self.runs.iter_mut().for_each(|it| it.marks.clear());
        self.sorts_met.insert(s, i);
        self.string_ix.insert(s.to_string(), i);
        self.strings.push(s.to_string());
        self.tables
        self.targets = d.targets;
        self.targets[i].ok_or_else(|| {
        self.visits.set(visits);
        self.write(i, lv, env, &mut out);
        Self::same_data(&sig, &was).map_err(|m| format!("item {k}, a data declaration: {m}"))?;
        Self::same_telescope("parameter", &read_params, &named(params))
        Self::same_telescope("parameter", params, &was.params)?;
        sorts_met: Map::new(),
        Source {
        Source::of(self.g)
        stand_in(self.marks, text)
        statement_alone: bool,
        string_ix: TextMap::default(),
        strings: tables.strings,
        strings: Vec::new(),
        t: TmId,
        tables.levels.iter().map(|l| ts.level(l.clone())).collect()
        Target::Con(..) | Target::LocalCon(..) => "a constructor",
        Target::Def(_) | Target::LocalDef(_) => "a definition",
        Target::Record(_) | Target::LocalRecord(_) => "a record",
        Target::Sort(_) | Target::LocalSort(..) => "a sort",
        targets,
        targets.push(Some(t));
        Tm::Con(c, _) | Tm::PathCon(c, _) => c.data == own,
        Tm::DataTy(s, _) | Tm::Elim(s, _) => s.data == own,
        ts.each_child(t, &mut |c| it = it || own[places[&c] as usize]);
        ts.push_children_under(t, 0, &mut children);
        ts: &Terms,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        under,
        under: &str,
        under: &str,
        walk(&roots, &|tm| match tm {
        was: &[(N, TmId)],
        what: &str,
        what: &str,
        which: &[(usize, u128, Part)],
        while let Some(it) = self.made[row] {
        while let Some(t) = work.pop() {
        {
        | (Tm::Box(a), Tm::Box(b))
        | (Tm::Cap(a), Tm::Cap(b))
        | (Tm::HCom(a), Tm::HCom(b))
        | (Tm::Spec(a), Tm::Spec(b))
        | (Tm::Sys(a), Tm::Sys(b))
        | (Tm::TCoe(a), Tm::TCoe(b))
        | (Tm::VIn(a), Tm::VIn(b))
        | (Tm::VProj(a), Tm::VProj(b)) => args(a, b),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = read;
        } = read;
        } = sig;
        } else if !places.contains_key(&t) {
        } else {
        })
        })
        })
        })
        })
        })
        }))
        });
        });
        });
        });
        })?;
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
        };
        };
    #[default]
    #[inline(never)]
    (0..np)
    (antt_terms::store::FixedState::default().hash_one(tm) >> 32) as u32
    (roots.iter()).for_each(|root| own[places[root] as usize] = true);
    (run(decl.params), run(decl.fields))
    (written, places)
    ) -> (R, Decoded) {
    ) -> Result<(), NotEncodable> {
    ) -> Result<(), String> {
    ) -> Result<antt_terms::syntax::Args, DecodeError> {
    ) -> Result<bool, DecodeError> {
    ) -> Result<Decoded, DecodeError> {
    ) -> Result<DefId, String> {
    ) -> Result<DefId, String> {
    ) -> Result<DefId, String>;
    ) -> Result<Map<TmId, u32>, NotEncodable> {
    ) -> Result<Tm, DecodeError> {
    ) -> Result<Vec<TmId>, DecodeError> {
    // (each signature is taken apart field by field, so that a field added to it is compared or
    // (item names are distinct, or the kernel refuses the second: so as many is all of them)
    // (nearer ones are counted by the name, however each is written: `7` and `"7"` are one spelling)
    // (no handle into what was read outlives this call)
    // (out of line, so that its locals stay out of `write`'s frame, which sets how deep a nest can be listed)
    // (terms have no cycle, so a node that is met again has been written)
    // A reader resolves the table before it has any of the file's items: a name that resolves
    // a reference may name a string not yet in the table
    // each walk's test is weaker than the one before: no own reference, then none to k or later.
    // Every node reachable from `roots` and not walked before, checked by `ok`. One set serves all
    // here only because the writer's session holds them would not resolve for it.
    // inside constructor k's boundary: its sorts, and constructors before k
    // items first (they discover the tables), into their own buffer
    // outside the boundaries: no self-reference at all
    // per item: its own names, for local references from later items
    // the walks, so K constructors sharing an N-node face cost N, not K times N. That is sound because
    // this does not compile)
    /// ([`Numbering`]). None of them has come in, and all that they mention has: items of this body by an earlier call or earlier in
    /// (`*@0`), so a bare `*` in a term is the constant (no binder the printer names is `*`).
    /// (a binder node is written `(i t)`: a dimension so spelled would read as a system). `_` is
    /// (name, term) pairs: a parameter or index telescope, a field's domains.
    /// (six minutes for the artifact that showed it, whose listing is 44 MB of nested numerals).
    /// [`NodeLists::of`], and the place of each node in the list.
    /// [`print`] then gives no listing. (A mark lexes as a name, so a reader could not tell.)
    /// [`Self::nodes`], the first `most` of them. `held`: those at the beginning that an earlier call has read.
    /// [`SxPrinter::term`], appended to `out`. One buffer serves the whole term: were each node's
    /// [`variable`], for the name at place `l` of `bound`.
    /// `first`: the number of the definition that comes next
    /// `None`: nodes are written one by one
    /// `read`, with a reader over this body's tables and a receiver that prepares what it is handed.
    /// `ref_ix`: only a first occurrence builds its name
    /// `which`, others as installed items of `g`. `after`: the number for what the session prepares next. A definition with no
    /// A constructor reference and, where it is known (an installed declaration's, or an
    /// A declaration's universe, which may mention only the declaration's `nparams` level
    /// A fresh printed name for binder string index `s`, with its number: the file's name, with 1, 2, …
    /// A kernel name, an item's own.
    /// A label of a record type, which binds in the fields after it.
    /// A run of children whose length satisfies `ok` (the shape `Terms::add` asserts, checked
    /// a term holds a metavariable (never admitted — an API misuse)
    /// An earlier item's node that item `k` may take for `tm`. `Err`: there is none; with the first like it and its number, if that is known by now.
    /// and which would only take room in the session's arena
    /// Any other: a header's name, a binder the printer names, `lam*`'s `*`.
    /// appended until it is neither the name of a binder in scope, nor one of the listing's
    /// As [`decode`], of the items `which` alone: each by its number in the body, rising, with the number that it gets if it is a definition
    /// As `Exactly`, and the bodies of other definitions may have been left out ([`NodeLists::leaving_out`]). For a load on trust alone.
    /// as having holes: the body's definitions with no body must be exactly these, so
    /// as the file has it and binds in the fields after it, so no binder the printer names spells it
    /// at decoding, before anything is prepared.)
    /// binder would otherwise take over the binder's name in the fields after it), nor `sys`
    /// binder, or holds for the whole item.
    /// body must be one of those that `bodyless` names; that the body holds all of those is not asked here.
    /// body uses).
    /// boundary terms may name its own sorts and earlier constructors)
    /// Called for each reference of the file's table as resolved, before any item is read.
    /// Called once after the last of the `n` items.
    /// can be referred to (a constructor's unnamed fields become `_` binders that the case's
    /// earlier item's of this file), its field count — `None` only for the declaration whose own
    /// endpoint), nor a record type's field label anywhere in this item (a label under the
    /// every field label of every record type among this item's nodes, sorted: a label is printed
    /// field's). Most strings of a table are items' and references' full names, which no term holds
    /// For a caller that writes these definitions by their types alone, each with the definitions with no body to which its body leads.
    /// has taken. Two records of ONE item never get one node, since a cache's hash sees what an item's terms share.
    /// here so that a bad body is an error, not a panic).
    /// here, as the kernel's sexp notation writes `lam*`'s variable; [`variable`] always marks it
    /// How a variable bound here is written when `nearer` closer names share its spelling ([`variable`]).
    /// how many of these are taken
    /// how often a mark (`‹…›`, `‹bad child›`, …) was written where a part of the item should stand:
    /// If node `i` is a variable that `env` reaches: which of its names binds it.
    /// Item `k` has written this node, for which [`Receiver::shared`] had none.
    /// Item `k`'s N node records, each handed to `rx`; returns the handle of each file index.
    /// its own sorts and the constructors listed so far
    /// leads, each by its number in this body or by its name.
    /// name spelled `*` (`lam*`'s, or a label or header name the file spells so) alone stays UNQUOTED
    /// Node `i` as an s-expression under binders `env` (innermost last).
    /// Node record `i` of item `k` as read, its children the handles returned for earlier
    /// nodes are being read, whose boundary terms the kernel's shape check polices.
    /// nodes printed so far for this item ([`PRINT_NODE_BUDGET`])
    /// nothing is shared: nodes only go through `draft`
    /// of a definition that comes by its statement ([`Part::Statement`])
    /// Of a definition with a body: its type alone (`DefBody::Withheld`; [`Opened::body_of`] reads the rest). `rests_on`: the definitions with no body to which the body
    /// of a later item's `Con` node naming it)
    /// of each name, its places in `bound`, in order
    /// Of each string that names binders, the first number that may be free. The numbers below it
    /// of such a body, the references: each is resolved when an item first uses it
    /// Of the definition that comes next, whose body was left out.
    /// own atoms (an inner `i` under an outer `i` reads `i2`: `i1` is the interval's
    /// parameters. (The kernel's scope pass asks the same on trust. Here it is refused
    /// per data item of this file prepared so far: each constructor's field count (for the arity
    /// per item: its name (a data declaration's first sort)
    /// per reference of the table: what it resolved to. `None`: nothing yet, in a body that is read item by item ([`Opened`])
    /// per string: its interned name, from the first term that uses it as one (a binder's, a
    /// Reads the item that begins where the reader stands, the file's item number `k`, and hands it to `rx`. Whether it is a definition with no body.
    /// Reads the tables of the body `bytes`, whose items begin at `begins`. Nothing is resolved, and nothing is asked of a session but to intern the levels.
    /// records. Returns the handle by which later records, and the item, refer to it.
    /// Refuses unless as many node records of item `k` were read as the item has nodes.
    /// Room for one more.
    /// stay taken while the binder that set it is in scope: what took them stands outside that
    /// text made from its children's texts, a nest `n` deep would copy its innermost text `n` times
    /// that none comes in unreported.
    /// The body of the definition number `k`, which came in by its statement ([`Part::Statement`]), read into the session's arena. All that it mentions is installed.
    /// the byte at which each item begins ([`read_back_with`] gives them to the writer)
    /// the caller has no `DataSig` for a data declaration it asks to encode
    /// The first half of [`Opened::new`], which wants no session.
    /// The id item `k`, a data declaration, will bear: its boundary terms may name it.
    /// the id of each item prepared so far, by file position
    /// the innermost last
    /// The item number `k` of the body, if it has come in.
    /// the item whose node records are being read, its nodes as encoded, and how many were read
    /// the items before this one: their names, and their (sort, constructor) lists
    /// the items being encoded, by session id → their position in the file
    /// the items that the last call of [`Opened::decode`] prepared
    /// The N node records of the sub-DAG reachable from `roots`; returns the index map for
    /// The name as it is written where a variable means it, which is as it is written where it is bound. A
    /// the native extensions this session has enabled, by name
    /// The new nodes of the item in hand, and the runs that name them: laid out while other hands write, and written at once.
    /// the node in hand has a part that is not written yet
    /// the nodes of the statement of the definition that holds the body of the seal in hand, each with whether it has [`tag::OWN`]; the seal shares those that do
    /// The nodes that this reading has made, for later items to share: the first of a kind, with its hash, the last item that took it, and how many more that item
    /// the others, by the first and their number
    /// The strings among which its own items' names stand, as in [`names_in`].
    /// the strings of the body's table, one after the other, and where each lies in that: read as text once
    /// The terms item `k`'s node records were written from, as the encoder lists them.
    /// These, by the session's names, are the declarations reported as axioms or, in a run under `--allow-holes`,
    /// this item's position, and — for a data declaration, whose boundary terms may name them —
    /// treated like any other name: in an artifact a variable is an index, so a `_` binder
    /// what has been written already, by session id, with its index in `string_ix`, `level_ix` or
    /// What the last call of [`Opened::decode`] prepared did not come in after all: it was refused or abandoned.
    /// what the name of every item of the bytes must begin with ([`decode`])
    /// Where such a node stands in `made`, or else is to stand.
    /// whether the listing ran out of stack
    /// which records of the item in hand have [`tag::OWN`]
    /// whichever there are, and no body left out: the caller asks the kernel's trust report
    /// whichever there are: the writer's own check of what it wrote ([`read_back`])
    /// while a data declaration's nodes are decoded: its position and the id it will get (its
    /// with the constructor's field count, for the arity of a `Con` node naming it
    /// writing the roots and signature terms after them.
    above_new: bool,
    again: Map<(TmId, u32), TmId>,
    antt_bytes::items::read_tables(r, &|n, summands| {
    Any,
    args: Map<Box<[TmId]>, antt_terms::syntax::Args>,
    Assumed,
    begins: Vec<usize>,
    bodyless: &Bodyless,
    bodyless: &Bodyless,
    bound: Vec<Bound>,
    bytes: &[u8],
    bytes: &[u8],
    bytes: &[u8],
    bytes: &[u8],
    bytes: &[u8],
    bytes: Vec<u8>,
    Con(ConRef, u32),
    ConRef, DataId, DefId, Draft, Ix, LevelId, Name, RecordId, SortRef, Terms, Tm, TmId, Written,
    cons_met: Map<ConRef, u32>,
    crate::names::text_label(name).into_owned()
    crate::names::text_name(name).into_owned()
    current: Option<(usize, Nodes, usize)>,
    current_data: Option<(u32, DataId)>,
    d.local = vec![None; n];
    data_sig: &'a dyn Fn(DataId) -> Option<DataSig>,
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
    data_sig: &dyn Fn(DataId) -> Option<DataSig>,
    Def(DefId),
    defs_met: Map<DefId, u32>,
    draft: Draft,
    drop(scratch);
    encode_with(&NodeLists::default(), Source::of(g), items, data_sig)
    entries: Vec<T>,
    env[l].past(nearer, needed)
    Exactly(Vec<String>),
    fields: Map<Box<[(Name, TmId)]>, antt_terms::syntax::Fields>,
    fn all_nodes_read(&mut self, k: usize) -> Result<(), String> {
    fn child(&mut self, i: usize, ids: &[TmId]) -> Result<TmId, DecodeError> {
    fn con_named(&self, c: ConRef) -> Ref {
    fn con_ref(&mut self, c: ConRef) -> u32 {
    fn con_ref(&mut self, rx: &dyn Receiver) -> Result<(ConRef, Option<u32>), DecodeError> {
    fn data(&mut self, _: usize, sig: DataSig) -> Result<DataId, String> {
    fn data(&mut self, k: usize, sig: DataSig) -> Result<DataId, String> {
    fn data(&mut self, k: usize, sig: DataSig) -> Result<DataId, String>;
    fn data_id(&self, _: usize) -> Result<DataId, String> {
    fn data_id(&self, k: usize) -> Result<DataId, String> {
    fn data_id(&self, k: usize) -> Result<DataId, String>;
    fn data_sig(&mut self, ids: &[TmId]) -> Result<DataSig, DecodeError> {
    fn declared_level(&mut self, nparams: usize) -> Result<Level, DecodeError> {
    fn decode_node(
    fn def_id(&mut self, rx: &dyn Receiver) -> Result<DefId, DecodeError> {
    fn def_named(&self, d: DefId) -> Ref {
    fn def_ref(&mut self, d: DefId) -> u32 {
    fn definition(
    fn definition(
    fn definition(
    fn encode_node(
    fn external(&self, _: Target) -> Result<(), String> {
    fn external(&self, t: Target) -> Result<(), String> {
    fn external(&self, t: Target) -> Result<(), String>;
    fn finish(&mut self, _: usize) -> Result<(), String> {
    fn finish(&mut self, n: usize) -> Result<(), String> {
    fn finish(&mut self, n: usize) -> Result<(), String>;
    fn first_nodes(
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fresh(&self, s: u64, env: &InScope) -> (String, u32) {
    fn has(&self, name: &str) -> bool {
    fn item(
    fn item(&self, k: usize) -> Result<ItemRef, String> {
    fn kernel_name(&mut self) -> Result<String, DecodeError> {
    fn level(&mut self, l: LevelId) -> u32 {
    fn level(&self, i: u64, level_names: &[&str]) -> String {
    fn level_args(&mut self, out: &mut Vec<u8>, ls: antt_terms::syntax::LevelArgs) {
    fn level_args(&mut self, ts: &Terms) -> Result<antt_terms::syntax::LevelArgs, DecodeError> {
    fn level_id(&mut self) -> Result<LevelId, DecodeError> {
    fn level_names(&mut self) -> Result<Vec<String>, DecodeError> {
    fn level_value(&mut self, l: Level) -> u32 {
    fn local_data(&self, k: u32) -> Result<DataId, DecodeError> {
    fn local_item(&self, k: u32) -> Result<ItemRef, DecodeError> {
    fn lookup(&self, name: &str) -> Option<DefId> {
    fn lookup_data(&self, name: &str) -> Option<DataName> {
    fn mark(&self, text: &str) -> String {
    fn may_be_shared(&mut self, _k: usize, _node: TmId, _nth: Option<(TmId, u32)>) {}
    fn may_be_shared(&mut self, k: usize, node: TmId, nth: Option<(TmId, u32)>) {
    fn name(&mut self, n: Name) -> u32 {
    fn name(&mut self, ts: &Terms) -> Result<Name, DecodeError> {
    fn name(&self) -> &str {
    fn node(&mut self, _: usize, _: usize, tm: Tm) -> Result<TmId, String> {
    fn node(&mut self, k: usize, i: usize, tm: Tm) -> Result<TmId, String> {
    fn node(&mut self, k: usize, i: usize, tm: Tm) -> Result<TmId, String>;
    fn node_ix(&mut self, ids: &[TmId]) -> Result<TmId, DecodeError> {
    fn node_list(&mut self, ids: &[TmId]) -> Result<Vec<TmId>, DecodeError> {
    fn nodes(
    fn nodes(&mut self, rx: &mut dyn Receiver, k: usize) -> Result<Vec<TmId>, DecodeError> {
    fn nodes_of(&self, k: usize) -> Result<Nodes, String> {
    fn of(&self, ts: &Terms, roots: &[TmId]) -> Nodes {
    fn past(&self, nearer: usize, needed: bool) -> String {
    fn push(&mut self, it: Bound) {
    fn reading<R>(
    fn record(&mut self, _: usize, sig: RecordSig) -> Result<RecordId, String> {
    fn record(&mut self, k: usize, sig: RecordSig) -> Result<RecordId, String> {
    fn record(&mut self, k: usize, sig: RecordSig) -> Result<RecordId, String>;
    fn record_id(&mut self, rx: &dyn Receiver) -> Result<RecordId, DecodeError> {
    fn record_named(&self, r: RecordId) -> Ref {
    fn record_ref(&mut self, r: RecordId) -> u32 {
    fn record_sig(&mut self, ids: &[TmId]) -> Result<RecordSig, DecodeError> {
    fn reference(&mut self, r: Ref) -> u32 {
    fn reference(&self, i: u64) -> String {
    fn rests_on(&mut self, these: Vec<DefId>) -> Result<(), String> {
    fn rests_on(&mut self, these: Vec<DefId>) -> Result<(), String> {
    fn rests_on(&mut self, these: Vec<DefId>) -> Result<(), String>;
    fn roots(&self, k: usize) -> Result<Vec<TmId>, String> {
    fn row(&self, tm: Option<Tm>, sum: u32) -> Result<usize, usize> {
    fn run(
    fn s(&self, i: u64) -> &str {
    fn same_con(read: &ConSig, was: &ConSig) -> Result<(), String> {
    fn same_data(read: &DataSig, was: &DataSig) -> Result<(), String> {
    fn same_telescope<N: AsRef<str>>(
    fn shared(&mut self, _k: usize, _tm: Tm) -> Result<TmId, Option<(TmId, u32)>> {
    fn shared(&mut self, k: usize, tm: Tm) -> Result<TmId, Option<(TmId, u32)>> {
    fn sort_named(&self, s: SortRef) -> Ref {
    fn sort_ref(&mut self, rx: &dyn Receiver) -> Result<SortRef, DecodeError> {
    fn sort_ref(&mut self, s: SortRef) -> u32 {
    fn source(&self) -> Source<'_> {
    fn source(&self) -> Source<'_> {
    fn source(&self) -> Source<'_>;
    fn string(&mut self) -> Result<&'a str, DecodeError> {
    fn string(&mut self, s: &str) -> u32 {
    fn target(&mut self, rx: &dyn Receiver) -> Result<Target, DecodeError> {
    fn telescope(&mut self, ids: &[TmId]) -> Result<Vec<(String, TmId)>, DecodeError> {
    fn term(&self, i: usize, lv: &[&str], env: &mut InScope) -> String {
    fn terms(&self) -> &Terms {
    fn terms(&self) -> &Terms {
    fn terms(&self) -> &Terms;
    fn truncate(&mut self, depth: usize) {
    fn variable(&self, l: usize, needed: bool) -> String {
    fn variable_at(&self, i: usize, env: &InScope) -> Option<usize> {
    fn widen(&mut self) {
    fn with_places(&self, ts: &Terms, roots: &[TmId]) -> (Nodes, Map<TmId, u32>) {
    fn write(&mut self, ts: &Terms) -> Written {
    fn write(&self, i: usize, lv: &[&str], env: &mut InScope, out: &mut String) {
    fn written(&self) -> String {
    for &(p, off) in params {
    for &t in nodes {
    for (at, &t) in nodes.iter().enumerate() {
    for (i, rf) in tables.refs.iter().enumerate() {
    for (k, c) in sig.cons.iter().enumerate() {
    for (k, it) in items.iter().enumerate() {
    for c in &sig.cons {
    for c in &sig.cons {
    for it in items {
    for it in refs {
    for k in 0..n {
    for k in 0..n_items {
    for l in &e.levels {
    for r in &refs {
    for r in &refs {
    for s in &e.strings {
    for s in &sig.sorts {
    for s in &sig.sorts {
    g: &'g mut Globals,
    g: &Globals,
    g: &Globals,
    g: &mut Globals,
    g: Source<'_>,
    g: Source<'_>,
    g: Source<'a>,
    g: Source<'g>,
    if d.r.pos != bytes.len() {
    if let Bodyless::Exactly(reported) | Bodyless::OfAPart(reported) = bodyless
    if let Some(&run) = made.get(&entries[..]) {
    if let Some(n) = numbering {
    if n > d.r.left() {
    if n_items > r.left() {
    if r.left() > 0 {
    item_cons: &'a [Vec<(u32, String)>],
    item_names: &'a [Vec<String>],
    items: &'a [ItemRef],
    items: &[ItemRef],
    items: &[ItemRef],
    items: &[ItemRef],
    items: &[ItemRef],
    items: Installed<'a>,
    Label(String),
    labels: &'a [&'a str],
    latest: Vec<usize>,
    let (listing, passed_over) = print_passing_over(bytes, stack)?;
    let (lists, g) = (NodeLists::default(), Source::of(g));
    let (mut begins, mut bodyless_read) = (Vec::with_capacity(n), 0);
    let (mut items, mut cons) = (Vec::new(), Vec::new());
    let (mut out, mut passed_over) = (String::new(), Vec::new());
    let (mut own, mut children) = (vec![false; nodes.len()], Vec::new());
    let (mut places, mut written) = (Map::new(), Vec::new());
    let (n, params) = l.summands();
    let args = |a: antt_terms::syntax::Args, b: antt_terms::syntax::Args| {
    let fields = |a: antt_terms::syntax::Fields, b: antt_terms::syntax::Fields| {
    let home = rx.g.set_home(under.len());
    let level_ids: Vec<LevelId> = {
    let level_text = |l: &Level, names: &[&str]| {
    let levels = |a: antt_terms::syntax::LevelArgs, b: antt_terms::syntax::LevelArgs| {
    let marks = std::cell::Cell::new(0u64);
    let mut body: Vec<u8> = Vec::new();
    let mut d = Decoder {
    let mut e = Encoder {
    let mut item_cons: Vec<Vec<(u32, String)>> = Vec::new(); // [item] → (sort, con name)
    let mut item_names: Vec<Vec<String>> = Vec::new(); // [item] → sort/record/def name(s)
    let mut out: Vec<u8> = Vec::with_capacity(body.len() + 4096);
    let mut outside: Vec<TmId> = sig.params.iter().map(|(_, t)| *t).collect();
    let mut r = Reader { bytes, pos: 0 };
    let mut r = Reader { bytes, pos: 0 };
    let mut roots: Vec<TmId> = sig.params.iter().map(|(_, t)| *t).collect();
    let mut rx = Comparing {
    let mut rx = Preparing {
    let mut seen = Set::new();
    let mut targets = Vec::with_capacity(tables.refs.len());
    let mut walk = |roots: &[TmId], ok: &dyn Fn(Tm) -> Result<(), String>| -> Result<(), String> {
    let mut work: Vec<(TmId, bool)> = roots.iter().rev().map(|&t| (t, false)).collect();
    let n = d.r.uint()? as usize;
    let n_items = r.uint()? as usize;
    let name = env[l].name();
    let names_own = |tm: Tm| match tm {
    let nearer = env[l + 1..].iter().filter(|n| n.name() == name).count();
    let nsorts = sig.sorts.len() as u32;
    let outermost = [Bound::Name(sort.to_string())];
    let outside: crate::hashed::Set<&str> = items.iter().chain(&cons).map(|it| &**it).collect();
    let read = read_items(bytes, &mut rx, under, bodyless, Some(Runs::default()));
    let read = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
    let refs = std::mem::take(&mut e.refs);
    let run = make(&entries);
    let run = |fs: antt_terms::syntax::Fields| (0..fs.len()).map(|k| ts.field(fs, k)).collect();
    let scratch = g.terms.scratch();
    let Some(made) = made else {
    let tables = read_tables(&mut r)?;
    let tables = read_tables(&mut r)?;
    let Tables {
    let ts = g.terms;
    level_ids: Vec<LevelId>,
    level_ids: Vec<LevelId>,
    level_ix: TextMap<Level, u32>,
    levels: Map<Box<[LevelId]>, antt_terms::syntax::LevelArgs>,
    levels: Vec<Level>,
    levels: Vec<Level>,
    levels: Vec<Level>,
    levels_met: Map<LevelId, u32>,
    listed: Set<ItemRef>,
    lists: &'a NodeLists,
    lists: &'g NodeLists,
    lists: &NodeLists,
    lists: &NodeLists,
    local: Vec<Option<ItemRef>>,
    local: Vec<Option<ItemRef>>,
    local_cons: Map<u32, Vec<u32>>,
    local_cons: Map<u32, Vec<u32>>,
    local_datas: Map<DataId, u32>,
    local_defs: Map<DefId, u32>,
    local_records: Map<RecordId, u32>,
    LocalCon(u32, u32),
    LocalDef(u32),
    LocalRecord(u32),
    LocalSort(u32, u32),
    made.insert(entries.into(), run);
    made: Option<&mut Map<Box<[T]>, R>>,
    made: Vec<Option<(TmId, u32, u32, u32)>>,
    make: impl FnOnce(&[T]) -> R,
    marks.set(marks.get() + 1);
    marks: &'a std::cell::Cell<u64>,
    marks: Vec<bool>,
    match (read, was) {
    match read {
    match t {
    me: u32,
    Name(String),
    names: &'a Globals,
    names: Vec<Option<Name>>,
    names: Vec<Option<Name>>,
    names_met: Map<Name, u32>,
    natives: Vec<(&'static str, antt_terms::native::ExtIx)>,
    new_args: Vec<antt_terms::syntax::Args>,
    new_fields: Vec<antt_terms::syntax::Fields>,
    next: Map<u64, u32>,
    nodes: &'a [PNode],
    NoSignature(String),
    numbering: Option<Numbering>,
    numbering: Option<Numbering>,
    OfAPart(Vec<String>),
    Ok(())
    Ok((out, passed_over))
    Ok((strings, items))
    Ok(begins)
    Ok(match r {
    Ok(out)
    Ok(rx.out)
    out.extend_from_slice(&body);
    out.extend_from_slice(MAGIC);
    out: Decoded,
    own
    own_cons: &'a std::cell::RefCell<Vec<(u32, String)>>,
    own_sorts: &'a std::cell::RefCell<Vec<String>>,
    passed_over.into_iter().next().map_or(Ok(listing), Err)
    places: TextMap<String, Vec<usize>>,
    pub after: u128,
    pub data_sigs: Vec<(DataId, DataSig)>,
    pub first: u128,
    pub fn body_of(&mut self, g: &mut Globals, k: usize, under: &str) -> Result<TmId, DecodeError> {
    pub fn came(&self, k: usize) -> Option<ItemRef> {
    pub fn decode(
    pub fn forget_the_latest(&mut self) {
    pub fn leaving_out(bodies: std::sync::Arc<Map<DefId, Vec<DefId>>>) -> NodeLists {
    pub fn new(bytes: Vec<u8>, begins: Vec<usize>, g: &Globals) -> Result<Opened, DecodeError> {
    pub fn of(g: &'a Globals) -> Source<'a> {
    pub fn on(self, g: &Globals) -> Opened {
    pub fn own_names(&self) -> impl Iterator<Item = &str> {
    pub fn read(bytes: Vec<u8>, begins: Vec<usize>) -> Result<TablesRead, DecodeError> {
    pub items: Vec<PreparedItem>,
    pub last: u128,
    pub names: Vec<String>,
    put_uint(&mut body, items.len() as u64);
    put_uint(&mut out, e.levels.len() as u64);
    put_uint(&mut out, e.strings.len() as u64);
    put_uint(&mut out, refs.len() as u64);
    put_uint(out, n);
    put_uint(out, params.len() as u64);
    r: Reader<'a>,
    read?;
    read_back_with(&lists, bytes, g, items, data_sig, under).map(|_| ())
    Record(RecordId),
    records_met: Map<RecordId, u32>,
    ref_ix: TextMap<Ref, u32>,
    refs: &'a [Ref],
    refs: Vec<Ref>,
    refs: Vec<Ref>,
    Refused,
    rests_on: Vec<DefId>,
    roots
    rows: usize,
    run
    runs: Option<Runs>,
    runs: Option<Runs>,
    rx.finish(n).map_err(|m| d.r.err(m))?;
    rx.g.set_home(home);
    rx: &mut dyn Receiver,
    shares_nothing: bool,
    Sort(SortRef),
    sorts_met: Map<SortRef, u32>,
    stack.check_thread();
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stated: Vec<(TmId, bool)>,
    Statement {
    std::cell::RefCell<Map<Box<[TmId]>, Nodes>>,
    std::sync::Arc<Map<DefId, Vec<DefId>>>,
    string_ix: TextMap<String, u32>,
    strings.retain(|it| !outside.contains(it));
    strings: Vec<&'a str>,
    strings: Vec<std::ops::Range<usize>>,
    strings: Vec<String>,
    tables: &'a Tables<'a>,
    targets: Vec<Option<Target>>,
    targets: Vec<Option<Target>>,
    Term(String),
    terms: &'a Terms,
    text.to_string()
    text: String,
    too_deep: &'a std::cell::Cell<bool>,
    under: &'a str,
    under: &str,
    under: &str,
    under: &str,
    under: &str,
    use std::hash::BuildHasher;
    variable(&[&outermost, env].concat(), 0, false)
    visits: &'a std::cell::Cell<u64>,
    walk(&outside, &|tm| {
    while let Some((t, children_written)) = work.pop() {
    Whole,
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
    } = read_tables(&mut Reader { bytes, pos: 0 })?;
    })
    })
    }));
    })?;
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
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Default)]
#[derive(Default)]
) -> R {
) -> Result<(), NotReadBack> {
) -> Result<(String, Vec<DecodeError>), DecodeError> {
) -> Result<Decoded, DecodeError> {
) -> Result<Vec<u8>, NotEncodable> {
) -> Result<Vec<u8>, NotEncodable> {
) -> Result<Vec<usize>, DecodeError> {
) -> Result<Vec<usize>, NotReadBack> {
);
// ============================================================================ decoding
// ============================================================================ encoding
// ============================================================================ printing (audit)
// ============================================================================ read-back
// ============================================================================ references
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! `antt check --no-cache` reads no such bytes.
//! `Terms::add` (whose older-children check is the structural validation), and each item is handed
//! A check that uses the cache admits what it loads from it on trust, so for such a check the
//! a walk from the item's roots ([`as_written`]), numbered from 0, a child always before its parent,
//! an error before the item it is in is prepared; nothing here admits anything — the caller runs
//! and scope-checking its printed terms.
//! declaration, record) in an order a reader can admit one by one, each with its names, its
//! DECODING goes through the kernel's public front door only: names and levels are interned
//! equal nodes, but for those that are marked [`tag::OWN`].
//! from its type and body, for a data declaration the sub-DAG reachable from its SIGNATURE's
//! holds (antt-elab's `artifact.rs`, docs/packaging.md §4.3a) in place of core text, so that
//! kernel's interface/body hashes of the item that was encoded (the hash encoding writes a node
//! level parameters and ITS TERMS — for a definition the sub-DAG of the session arena reachable
//! loading a module costs one linear pass over compact node records instead of lexing, parsing
//! lookups the text scope checker makes per occurrence), every node enters the arena through
//! Phase B (`Session::load_items`). The items of a body that is read whole ([`decode`]) share their
//! reached twice as a back-reference: `antt_terms::trace`).
//! reader and writer are
//! reader's kernel derives again), for a record its `RecordSig`. Nodes are written in the order of
//! so sharing inside an item is kept node for node and a re-loaded item has the
//! stable name (`Globals::lookup`, `lookup_data`, a sort's constructors — the
//! terms (`DataSig`, exactly as the kernel's `prepare_data` received it: nothing derived is stored, the
//! The BINARY form of a sequence of admitted kernel items — what a checked-module artifact's body
//! The layout is [`antt_bytes::items`]'s.
//! to `Globals::prepare_*` exactly as the text front end hands it. Anything wrong with the bytes is
//! trusted to round-trip, which the cache's writers verify of each body they make ([`read_back`]).
//! What is encoded is exactly what the text body carried: every admitted item (definition, data
//! with `Terms::name`/`Terms::level` once per file, external references are resolved once each by
///
///
///
///
///
///
///
/// (`(def I)`), and in a level slot (after `Type`, and the ℓ… after a global's name), where a level
/// (`Globals::abandon_prepared`,
/// --allow-holes` admits a declaration with holes by. [`read_items`] is the one place where bytes can
/// [`encode`] was given it, `under` as [`decode`] will be), node for node: the same forms, operands, names (binder names
/// [`encode`], reusing and adding to `lists`.
/// [`print`], for a reader: an item that has no listing at a limit stands in comment lines, with its type if that could be listed. With the text come the refusals of those items.
/// [`read_back`], reusing and adding to `lists`, under the roots it finds for each item itself. It returns the byte at which each item
/// [`SxPrinter::write`] that print no parentheses; the `‹…›` markers aside). No binder the printer
/// ` p₁ … pₙ` — the parameters a sort is applied to in a constructor's line: the first `np` names of
/// `(con X.c …)`, `(elim X ℓ…)`, `(pcon X.c ℓ…)`, `(record R ℓ…)` for what that grammar reaches by
/// `(record R ℓ…)` (headers are not terms: a constructor line shows its sort as `D p…`, the `D`
/// `(φ t)` of a `sys`, the body `(A (sys …))` of an `Ext`. (How this came about:
/// `*`. A VARIABLE so spelled is therefore printed with its mark even when nothing hides it,
/// `<module>.` with the dot; `""` allows every name). On an error the items prepared so far are left
/// `bodyless`: whether the bytes may hold a definition with NO body ([`Bodyless`]). `numbering`: the numbers that the definitions get;
/// `D@1` under one nearer `D`, `F@0` if it spells a constant word (`docs/listing.md`, "A sort in a
/// `docs/packaging.md` §4.3a.)
/// `env`, the names in scope there, each written as the variable it is.
/// `F@0`, `*@0`: wherever a term stands, a bare one of these words is the constant. (The word
/// `first`, each later one one more, and none more than `last`. So of two definitions of the body conversion unfolds first the one that
/// `Globals::discard_open_terms`), as after a text that stops part-way.
/// `i`-th node of `items[k]` in the encoder's order and takes ITS handle, and item `k` takes
/// `items[k]`'s id; so what is read refers to the session's own nodes and items, and equal means
/// `k` = 0 (`F@0`), so that a bare one of them in a term is the constant, and so does a variable
/// `needed` (at the head of an application).
/// `None`: each gets the session's number of the moment.
/// `stack`, the calling thread's budget (these two say [`DecodeError::at_a_limit`]), for a malformed file, and for
/// A body of which a session takes the items that it is asked for, and not all ([`Opened::decode`]). It keeps, from one
/// A body rendered for a human: each item's header in the text format's shape and its terms in
/// A data declaration's constructor line is a header, not a term. The names in scope at a place
/// A data signature names its OWN declaration by id only where the text front end could have
/// a field it calls `top`), a record type's field labels, and `lam*`'s binder, which is always
/// A label of `Sg`, of `rec` or of a projection: like [`quote`], except that a number as one writes it
/// A listing is what another checker judges, so there is none with a part of an item left out. `Err`
/// A name as the listing writes it ([`crate::names::text_name`]): in double quotes when, among others, it
/// A name in scope. (It has no `==`: names are compared by [`Bound::name`], however they are written.)
/// A reference as the reader resolved it: an installed item's id, or a position in this file.
/// A reference's kind, for a refusal's message.
/// A sort of the declaration in a constructor's line, `env` being the names in scope there: it is
/// A telescope as the arena holds it: names and types in order.
/// A translator may parse this listing and build its kernels' input
/// against the items the bytes were encoded from ([`read_back`]). The bytes are read by the same
/// An admitted record's parameter and field telescopes.
/// an s-expression rendering after `antt_terms`'s `sexp` grammar (with `(data X ℓ…)`,
/// and signature shapes. A reference by name to one of `items` is refused, and so is a panic while
/// and the signature each data declaration was prepared from.
/// another session's they can make the encoder panic or the read-back refuse, no worse.
/// application begins with a marked variable or with `(`. What else begins with `(` stands where
/// begins ([`Opened::new`]).
/// bound it; `x@k` (`k` the digits after the last `@`; the name before it quoted when it needs
/// bring one into a session, and it refuses the whole body, before anything is admitted, unless
/// bytes after the last item.
/// call to the next, what a reader of the whole body keeps from one item to the next: the tables, what their references
/// code either way, so what the writer verified is what a load will do.
/// constructors), as one of its sorts or an EARLIER constructor, indices in range — and nowhere
/// could have produced, and so that under trusted admission (no signature check) a body cannot
/// data declarations derived — nothing checked or admitted), each with its name for reporting,
/// declaration is a name bound outside all of those, and is written as such a variable would be:
/// Decode a body into `g`: intern its levels (and each name that a term uses, as it is met), resolve
/// derivation, which runs at prepare time before any check, never meets an index no front end
/// dimensions bind in the boundary only). The sort's parameters are written as the variables
/// double quote in it is written with an escape, `"a\u{22}b"`: [`crate::names`]).
/// else about the listing's format is promised.
/// else: not in a parameter, index, field or target type, where an own sort would be the
/// Encode `items` (admitted items of `g`, in an order each comes after every item of the list it
/// encodes and reads back the same items more than once. FOR ONE SESSION's items only: with
/// Every term of a data signature, in the order its item lists them as roots.
/// excepted). Any of the three may change, and a change to one is announced before it lands. Nothing
/// exponential tree, is given up after a bounded amount of work.
/// fields, in a recursive field's type those and its own domains' names. A sort of the
/// for a variable spelled like one of the seven constant words, and where the caller says it is
/// for an item that has more than [`PRINT_NODE_BUDGET`] nodes as a tree or nests too deep for
/// form that holds a run (of arguments, fields or level arguments) holds a fresh one when read, so
/// from (the kernel keeps only what it derived from it). The items' own names and their external
/// from it. It can rely, with notice and not with stability, on three things: (1) in a term a reference to a global never
/// has a head that says its kind (`def`, `data`, `record`, `elim`, `con`, `pcon`), and an
/// has such a reference, so an honest file never fails this.
/// has them and can still spell one: every header name (a record parameter the file calls `F`,
/// have resolved to, and the id of each item that came in. FOR ONE SESSION: the ids are that session's.
/// hcom's tubes as the nodes nest rather than flattened), external references by their stable
/// header").
/// heads, whatever is in scope and whatever the file's items are called. A reference to a global
/// holds a delimiter of the text format (`@` among them: a bare word with `@` in it is therefore never a
/// holds one, so in an item, outside quotes, `@` begins a mark and nothing else (a name with a
/// honest item comes near it, while an adversarial ladder of shared nodes, which unfolds to an
/// How many node occurrences ONE item's listing prints before [`print`] gives up: more than all the
/// How much of an item [`Opened::decode`] reads.
/// identical: the same forms, operands, names, levels, references and sharing.
/// in it are not the names the line shows before that place (a recursive field and the
/// install a signature shape the text body could not even spell. An admitted signature never
/// is written out at each occurrence (the file stores it once).
/// it is bound. That rule quotes a number. A label of `Sg`, `rec` or a projection, and a variable that
/// it: `"a.b"@1`) means the one `k` further out, which only names that are never renamed can make
/// items of the 388 artifacts measured hold together (4.6 million nodes), so no
/// its caller says which they are, or takes any.
/// its external references, rebuild every item's terms in the arena and PREPARE each item in file
/// its run is compared entry by entry; every other form compares as a value.
/// kernel wants the constant `*` as the argument of a `[φ]`-function, and no other place takes a proof).
/// left to right. It does not turn on where the nodes lie in the arena, so an item is written alike whatever it shares with other items. And the place of each.
/// library-qualified name does: `(def "std.Path.refl")`), where a variable means it as where
/// Lists of the nodes reachable from items' roots, kept under those roots, for a caller that
/// loaded or elaborated before this one), or keep a local one for the item decoder.
/// mark `x@k` (`k` ≥ 1, except where the bare word would read as something else, above, where it is
/// mark, `*@0`: below; no listing of checked items shows a variable meaning a `lam*`'s proof: the
/// marked where the bare word would read as something else); (2) the
/// means a `Sg`'s label, go through the rule for a field's name, under which a number as one writes it
/// means the NEAREST name of that spelling; the mark says how many nearer ones to pass over (names
/// mentions) as one body. `data_sig` supplies the signature each data declaration was admitted
/// name), is one of its words, or is spelled like a number.
/// name, a definition as `(def f ℓ…)`, `eapp` for `ext@`, a binder node as `(x t)`, and an extension type's layers and an
/// names gets one of these spellings, so a bare word that it chose always means that variable and
/// names, binders by the names in the file. An AUDIT listing of what the bytes hold — it needs no
/// Names. A binder the printer names (`lam`, `Pi`, `let`, `ilam`, `clam`, `elam`, `Ext`, a binder
/// necessary; a variable spelled like one of the seven constant words carries the mark even at
/// never one of these constants. Names that it does not choose are printed as the file
/// next get `after`.
/// No name holds `@` bare ([`quote`]), so the mark cannot be part of one. The mark is
/// node) gets a suffix (`x1`) until it spells no name in scope, none of the words the listing
/// non-positive occurrence the text front end refuses as `NotStrictlyPositive` and the kernel's
/// One list of nodes, shared by those who hold it.
/// order (nothing is checked or admitted). Every item's name must begin with `under` (a plain string
/// order. It returns the byte at which each item begins.
/// outside this tree: the standing promise below); a term is printed as a tree, so a node the item shares
/// parameter is written by its name.)
/// prepared and the arena's open segment may hold a half-built item: the caller abandons both
/// prints for a constant (`I i0 i1 F top bot *`), not `sys`, and no field label of a record type in
/// Read a body: its tables, then each item's node records and the item itself to `rx`, in file
/// Reading a form: where a TERM stands, an unmarked word after `(` is one of the listing's own
/// Reading a variable: a bare name means the NEAREST name of that spelling in scope, whoever
/// reading, except a resource limit's, which resumes. Nothing is built in the arena but the runs
/// references' are written as the kernel has them.
/// Resolve an external reference in `g`'s tables (an installed item — the module it belongs to was
/// session and no imports —, not a file any antt front end reads back (three programs do parse it:
/// signature check refuses when the item is CHECKED. Checked here so that the kernel's
/// stands bare, as a label does in the text format.
/// stands bare. A variable spelled `*` alone stays unquoted (and always carries the
/// stands bare: it is `(def f ℓ…)`, `(data D ℓ…)`, `(con D.c …)`, `(elim D ℓ…)`, `(pcon D.c ℓ…)` or
/// stands later in it, whichever of the two has the greater id. Once the body is read, or refused, the definitions that the session prepares
/// still stands bare where a name is bound or a label written, as a global's name after its head
/// test: for one module's cache file or record, which holds items named under that module only, pass
/// that is applied (`(f@0 x)`). `@` is a delimiter of both of antt's lexers and the quoting rule quotes a name that
/// The [`Receiver`] of [`decode`]: each item handed to the kernel's `prepare_*`.
/// The [`Receiver`] of [`read_back`]: nothing is built. Node record `i` of item `k` is held to the
/// the form around it expects it, not a term: a binder node `(x t)`, a field `(l A)`, a face
/// the item. A header's names, a record type's field labels and `lam*`'s `*` are never renamed. Every name is
/// The names in scope while a term is written, indexed so that a lookup need not walk them all.
/// The nodes reachable from `roots` in the order in which an item's node records are written: root after root, each node behind its children, and those from
/// the nodes read hold, which are dropped again; levels stay interned, as after a load (the names that
/// The numbers that the definitions of one body get as they are prepared (`antt_terms::globals::Def::unfold_rank`): the first gets
/// the printer did not choose can spell the same: a label under a label, a header's name, `lam*`'s `*`).
/// the reference checker and a script of the differential tests, which change with it, and one
/// The runs that one reading has put into the arena, by their entries: each is put there once.
/// The strings of a body among which its own items' names stand, and the names of the other bodies' items that it mentions.
/// the terms use are `g`'s own already).
/// The variable that `env[l]` binds, `env` being the names in scope, innermost last. A bare name
/// The words the listing prints bare for a term that is not a variable (the seven arms of
/// they are under the names that ARE in scope: in the target the parameters and the external
/// too), levels, references and sharing, under the same item names, level parameters, universes
/// What [`Opened::read`] gives: its levels are not interned yet.
/// What a reader does with a definition that has no body: an ASSUMPTION, what an axiom is, and what `antt check
/// What decoding a body produced: the items, PREPARED in file order (ids minted, blocks frozen,
/// What is written where a part of an item should stand, counted: [`print`] then gives no listing.
/// What the writer and the reader see of a session.
/// Where the items [`read_items`] reads go: prepared in a session for admission ([`decode`]), or held
/// Whether `bytes`, read as [`decode`] reads them, give back `items` as `g` holds them (`data_sig` as
/// Whether a node as read is the node encoded, their children being the same handles already. A
/// Which of a definition's `nodes`, which stand [`as_written`] at `places`, get [`tag::OWN`].
/// Why [`read_back`] refused: the bytes did not decode, or decoded to other items.
/// Why a sequence of items cannot be encoded.
/// written as a variable bound outside all of them would be.
/// written at `k` = 0 too); (3) a name is quoted where a variable means it exactly as where it is bound (`*`
/// written it — in a constructor's boundary terms (`crate::data`'s markers and provisional
/// written through the text format's quoting rule (`f` in double quotes when the rule asks, as every
/// written when there are any, and also at 0 where the bare word would read as something else:
const LISTING_ATOMS: [&str; 7] = ["I", "i0", "i1", "F", "top", "bot", "*"];
enum Target {
fn as_written(ts: &Terms, roots: &[TmId]) -> (Vec<TmId>, Map<TmId, u32>) {
fn data_roots(sig: &DataSig) -> Vec<TmId> {
fn its_own(ts: &Terms, roots: &[TmId], nodes: &[TmId], places: &Map<TmId, u32>) -> Vec<bool> {
fn kind_of(t: Target) -> &'static str {
fn label_name(name: &str) -> String {
fn once<T: Eq + std::hash::Hash, R: Copy>(
fn own_references_ok(ts: &Terms, sig: &DataSig, own: DataId) -> Result<(), String> {
fn put_level(out: &mut Vec<u8>, l: &Level) {
fn quote(name: &str) -> String {
fn read_items(
fn read_tables<'a>(r: &mut Reader<'a>) -> Result<Tables<'a>, DecodeError> {
fn record_telescopes(ts: &Terms, decl: &antt_terms::record::RecordDecl) -> (Telescope, Telescope) {
fn resolve(g: Source<'_>, r: &Ref) -> Result<Target, String> {
fn same_node(ts: &Terms, read: Tm, was: Tm) -> bool {
fn sort_under(sort: &str, env: &[Bound]) -> String {
fn stand_in(marks: &std::cell::Cell<u64>, text: &str) -> String {
fn sum_of(tm: Tm) -> u32 {
impl Bound {
impl Comparing<'_> {
impl Decoder<'_> {
impl InScope {
impl NodeLists {
impl Opened {
impl Preparing<'_> {
impl Receiver for Comparing<'_> {
impl Receiver for Preparing<'_> {
impl Runs {
impl std::fmt::Display for NotReadBack {
impl SxPrinter<'_> {
impl TablesRead {
impl<'a> Decoder<'a> {
impl<'a> Source<'a> {
impl<'g> Encoder<'g> {
pub enum Bodyless {
pub enum NotEncodable {
pub enum Part {
pub fn decode(
pub fn encode(
pub fn encode_with(
pub fn names_in(bytes: &[u8]) -> Result<(Vec<&str>, Vec<String>), DecodeError> {
pub fn print(bytes: &[u8], stack: antt_terms::StackBudget) -> Result<String, DecodeError> {
pub fn print_passing_over(
pub fn read_back(
pub fn read_back_with(
pub struct Decoded {
pub struct NodeLists(
pub struct NotReadBack(pub String);
pub struct Numbering {
pub struct Opened {
pub struct Source<'a> {
pub struct TablesRead(Opened);
pub use antt_bytes::items::{DecodeError, MAGIC, Ref, tag};
pub(crate) const PRINT_NODE_BUDGET: u64 = 5_000_000;
pub(crate) enum Bound {
pub(crate) fn pnames(np: usize, env: &[Bound]) -> String {
pub(crate) fn variable(env: &[Bound], l: usize, needed: bool) -> String {
struct Comparing<'a> {
struct Decoder<'a> {
struct Encoder<'g> {
struct InScope {
struct Preparing<'g> {
struct Runs {
struct SxPrinter<'a> {
trait Receiver {
type Nodes = std::sync::Arc<[TmId]>;
type Tables<'a> = antt_bytes::items::Tables<'a, Level>;
type Telescope = Vec<(Name, TmId)>;
use antt_bytes::bytes::{put_str, put_uint};
use antt_bytes::items::{PNode, Reader, itag, put_ref, read_pnode};
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{DataName, DefBody, ItemRef, PreparedItem};
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{
use crate::digest::Installed;
use crate::hashed::{Map, Set, TextMap};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
