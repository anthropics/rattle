
















































































                            0 => format!("`{}`", k.qualified()),
                            let ls = self.levels(ls)?;
                            n => format!("`{}@{n}.{x}`", k.sort_name),
                            None
                            self.note_qualified_con(x, *xspan, c, *span, &k);
                            Some((k, format!("{}.{c}", stated(x, *past)), *span, ls))
                            |&p: &u32| self.locals.index_of(&k.sort_name, p).is_ok_and(ordinary);
                        "`Prim.{f}`: the built-in module `Prim` has no `{f}` (it has {})",
                        "`{0}.{c}`: `{c}` constructs `{1}`, not `{0}` — it is written `{2}`",
                        "`{0}.{c}`: sort `{0}` has no constructor `{c}`",
                        "`{x}` names constructors of several data types here — write it by its sort: {}",
                        "a universe level this large is not supported".into(),
                        *at,
                        *span,
                        *span,
                        .collect::<Result<Vec<_>, _>>()?;
                        .iter()
                        .map(|l| self.level(l))
                        // past the keyword of `elim X {…}`, whose letters a sort name may share
                        > self.env.globals.limits().max_steps
                        end: span.start + k + x.len(),
                        end: start + dotted.len(),
                        format!("`elim {x}`: `{x}` is not a data type's sort"),
                        format!("`{a}` is not a level parameter of this definition"),
                        format!("`Υ {c}`: no definition named `{c}` comes before this point. A proposition symbol names a definition, not a data type or a variable, and a built-in is written with its module, in quotes: `Υ \"Prim.Fiber\"`"),
                        FrontErrorKind::Parse,
                        FrontErrorKind::UnboundName,
                        FrontErrorKind::UnboundName,
                        FrontErrorKind::UnboundName,
                        has.join(", ")
                        head()
                        head(),
                        if k.arity.is_some() {
                        k.qualified()
                        k.sort_name,
                        let from = if s.starts_with("elim") { 4 } else { 0 };
                        let hidden =
                        let k = k?;
                        let ls = self.levels(ls)?;
                        level_span(l),
                        match (0..).take_while(hidden).count() {
                        s[from..].find(x).map(|k| from + k)
                        self.note_con(*span, &k, x);
                        self.note_con(*span, &k, x);
                        Some((k, stated(x, *past).into_owned(), *span, ls))
                        Some((k, stated(x, *past).into_owned(), *span, Vec::new()))
                        spellings.join(" or ")
                        start,
                        start: span.start + k,
                        }
                        }
                        } else {
                    " — here `Prim` is a local or one of this file's declarations, which hides the built-in module `Prim`, so this is read as a projection from it"
                    "`{0}.{c}`: `{c}` constructs `{1}`, not `{0}` — it is written `{2}`",
                    "`{0}.{c}`: no constructor `{c}` of sort `{0}` is declared before this point",
                    "`{}` is a local variable and takes no level arguments",
                    "a path constructor's arguments are not packed"
                    "after {k} pushes, {q}@{past}"
                    "inside its own declaration `{0}` can be used only at the declaration's own level parameters: write `{0}`, without level arguments",
                    && (self.read_again + self.spans.len() - from) as u64
                    )),
                    )),
                    ));
                    ));
                    ));
                    ));
                    ),
                    ),
                    .and_then(|s| s.find(&dotted))
                    .and_then(|s| {
                    .collect();
                    .collect();
                    .cons_named(c)
                    .env
                    .filter_map(|n| n.strip_prefix("Prim."))
                    .find(|k| k.sort.data == s.data)
                    .fold(body, |b, x| ts.add(Tm::Ext(ts.name(x), b)))
                    .get(pspan.end..span.end)
                    .get(span.start..span.end)
                    .into()
                    .into_iter()
                    .iter()
                    .map(|k| {
                    .map_or(span, |k| Span {
                    .rev()
                    .src
                    .src
                    _ => None,
                    _ => None,
                    args.is_empty(),
                    BinderSort::Cof => ts.add(Tm::CLam(ts.name(x), b)),
                    BinderSort::Interval => ts.add(Tm::ILam(ts.name(x), b)),
                    BinderSort::Term => ts.add(Tm::Lam(ts.name(x), b)),
                    data: c.data,
                    end: start + dotted.len(),
                    false => self.locals.push(x),
                    format!(
                    format!(
                    FrontErrorKind::AmbiguousName,
                    FrontErrorKind::UnboundName,
                    head()
                    head(),
                    k.qualified()
                    k.sort_name,
                    l.index_of(q, past),
                    let a = s.term(a)?;
                    let args = ts.level_args(&ls);
                    let dot = Span {
                    let ls = levels
                    let ls: Vec<_> = ls.iter().map(|l| ts.level(l.clone())).collect();
                    let start = pspan.end + off;
                    let sys = s.sys(faces)?;
                    Level::param(LevelParam(i as u32), 0)
                    None => no_such(format!(
                    None => None,
                    Ok((a, sys))
                    out.push((ts.name(f), self.term(t)?));
                    out.push(self.term(p)?);
                    out.push(self.term(p)?);
                    parts.push(self.bind(x, b)?);
                    parts.push(self.bind(x, b)?);
                    parts.push(self.bind(x, t)?);
                    parts.push(self.term(e)?);
                    parts.push(self.term(phi)?);
                    parts.push(self.term(phi)?);
                    parts.push(self.term(phi)?);
                    parts.push(self.term(u)?);
                    return Err(self.err(
                    return Err(self.err(
                    return Err(self.err(
                    return Err(self.err(
                    return Err(self.read_too_often(at));
                    return Ok(ts.add(Tm::DataTy(s, args)));
                    return Ok(ts.add(Tm::RecordTy(r, args)));
                    run.push(self.term(r)?);
                    scan(&names, q, past),
                    self.again_from = Some((self.spans.len(), a.span()));
                    self.note(*at, RefKind::Def, Some(c));
                    self.note(*span, RefKind::LevelParam, None);
                    self.note(*span, RefKind::Sort, Some(x));
                    self.note(span, RefKind::Record, Some(x));
                    self.note(span, RefKind::Sort, Some(x));
                    self.note_exact(dot, RefKind::Def, Some(&format!("Prim.{f}")));
                    self.term(a)?,
                    self.term(cap_ty)?,
                    self.term(cap_ty)?,
                    self.term(r)?,
                    self.term(r)?,
                    self.term(s)?,
                    self.term(s)?,
                    self.term(t)?,
                    Some(k) => no_such(format!(
                    Some(k) => {
                    Some(k) if k.arity.is_some() => {
                    Some(k) if k.arity.is_some() => {
                    sort: cd.sort,
                    span,
                    span,
                    start,
                    stated(x, past)
                    stated(x, past)
                    t = ts.add(Tm::Pi(ts.name(x), dom, t));
                    true => self.locals.push_label(x),
                    ts.add(Tm::CofSym(d))
                    ts.add(Tm::Elim(s, args))
                    |i: u32| self.locals.len() - 1 - i as usize >= self.sort_markers.len();
                    }
                    }
                    }
                    })
                    })
                    }),
                    };
                 limit of this build of the checker, not a judgment about the input; inputs close \
                 stack the checker runs with — it is nested deeper than the reader can follow (a \
                 to it may pass on one build and not another)",
                "`{x}@{past}` is not in scope: the mark passes over more bindings of `{x}` than there are here"
                "`{x}` is not in scope: not a local variable, nor a definition admitted earlier{hint}"
                "after truncate, {q}@1"
                "deep nesting: resolving the names in this term needs more than the {} MiB of \
                "no literals of `{name}` are read here: in core text `antt check` reads none, and `antt-core` those of the extensions after --allow-native-ext"
                "write this literal as antt prints it: no leading zero, no needless or upper-case escape"
                ))
                )),
                )),
                ));
                ),
                ),
                );
                );
                .and_then(|s| s.find(&dotted))
                .cloned()
                .collect();
                .con_term(&k, &format!("{}.{f}", stated(x, *past)), span, &ls, &[])
                .cons_named(x)
                .data(c.data)
                .declared
                .expect("a registered constructor's declaration exists");
                .filter(|&d| x.starts_with("Prim.") || !self.globals.is_prelude(d)),
                .first()
                .flat_map(|q| (0..4).map(move |p| (q, p)))
                .get(xspan.end..span.end)
                .globals
                .into_iter()
                .iter()
                .levels(levels)?
                .map(Some);
                .map(|k| format!("a constructor of `{}`", k.decl_name)),
                .map(|l| ts.level(l))
                .or_else(|| self.env.cons_named(x).pop())),
                .src
                // (a candidate whose sort's name ordinary locals hide here is written past them)
                // (the kernel refuses any other line)
                // a mutual signature's constructor written by the wrong sort is said so
                // a mutual signature's constructor, written by the wrong sort
                ];
                ];
                _ => "",
                _ => None,
                _ => span,
                _ => {
                args.push(self.term(u)?);
                arity: (cd.dims == 0).then_some(cd.fields.len()),
                assert!(
                assert_eq!(
                cref: c,
                decl_name: d.sorts[0].name.clone(),
                doms.push(self.term(a)?);
                end: span.end,
                Err(self.err(
                for ((x, _), dom) in xs.iter().zip(doms).rev() {
                for (f, t) in fields {
                for (phi, x, b) in tubes {
                for (phi, x, b, u) in sides {
                for (phi, x, t) in tubes {
                for e in es {
                for p in parts {
                for p in parts {
                for r in dims {
                format!(
                format!(
                format!("`.{f} {{…}}`: a projection takes no level arguments (only a name does: a definition, a sort, a constructor `X.c`, a builtin `Prim.X`){why}"),
                format!("the constructor `{x}` must be applied to exactly its {want} field(s), found {}; write `λ`s for a partial application", args.len()),
                format!("the constructor `{x}` takes no level arguments (its type supplies them)"),
                format!("this is no literal of `{name}`; one is `\\{name} {sample}`")
                from.index_of("_", 0),
                from.index_of("a", 0),
                from.index_of("a", 1),
                from.len()
                FrontErrorKind::Kernel(antt_terms::ErrorKind::InvalidSignature),
                FrontErrorKind::Parse,
                FrontErrorKind::Parse,
                FrontErrorKind::Parse,
                FrontErrorKind::Parse,
                if let Some((from, at)) = self.again_from
                if let Some(off) = self
                if outermost && k == 1 {
                if self.past_the_locals(x, *past) && self.env.lookup_def(x).is_none() =>
                if self.past_the_locals(x, *past) && self.env.lookup_def(x).is_none() =>
                kind,
                kind,
                l.index_of(q, 1),
                let (a, b) = (self.term(a)?, self.term(b)?);
                let (a, b) = (self.term(a)?, self.term(b)?);
                let (a, b) = (self.term(a)?, self.term(b)?);
                let (a, phi, u) = (self.term(a)?, self.term(phi)?, self.term(u)?);
                let (a, sys) = self.under_all(xs, |s| {
                let (a0, a1) = (self.term(a0)?, self.term(a1)?);
                let (r, a, b, e) = (self.term(r)?, self.term(a)?, self.term(b)?, self.term(e)?);
                let (r, s) = (self.term(r)?, self.term(s)?);
                let (r, s) = (self.term(r)?, self.term(s)?);
                let (r, s) = (self.term(r)?, self.term(s)?);
                let (ts, bytes) = (self.terms(), bytes.into());
                let a = self.term(a)?;
                let a = self.term(a)?;
                let a = self.term(a)?;
                let a = self.term(a)?;
                let applied = self.under(x, |s| s.term(a))?;
                let args = ts.args(&parts);
                let args = ts.args(&parts);
                let args = ts.args(&parts);
                let args = ts.args(&parts);
                let args = ts.level_args(&ls);
                let b = self.under("*", |s| s.term(b))?;
                let b = self.under(x, |s| s.term(b))?;
                let b = self.under(x, |s| s.term(b))?;
                let b = self.under(x, |s| s.term(b))?;
                let body = self.under(x, |s| s.term(a))?;
                let body = ts.add(Tm::ExtBody(a, sys));
                let doms = self.group_domains(xs.len(), a)?;
                let dot = Span {
                let dotted = format!(".{f}");
                let fields = fields.iter().map(|(f, a)| (Cow::from(&**f), &**f, a));
                let fs = ts.fields(&out);
                let has: Vec<&str> = antt_terms::prelude::NAMES
                let l = self.level(l)?;
                let l = ts.level(l);
                let line = self.bind(x, a)?;
                let line = self.bind(x, a)?;
                let ls: Vec<_> = levels.iter().map(|l| ts.level(l.clone())).collect();
                let m = MetaId(self.next_meta);
                let mut out = Vec::with_capacity(fields.len());
                let mut out = Vec::with_capacity(parts.len());
                let mut out = Vec::with_capacity(parts.len());
                let mut parts = vec![
                let mut parts = vec![
                let mut parts = vec![r, s, ts.add(Tm::Bind(ts.name(x), spec)), self.term(t)?];
                let mut parts = vec![self.term(r)?, self.term(s)?, self.term(a)?, self.term(cap)?];
                let mut run = vec![self.term(e)?];
                let mut t = self.under_all(xs.iter().map(|(x, _)| x), |s| s.term(b))?;
                let ordinary =
                let phi = self.term(phi)?;
                let phi = self.term(phi)?;
                let places = comps.iter().enumerate();
                let places = places.map(|(k, (x, a))| (Cow::from(k.to_string()), &**x, a));
                let sample = scalar.print(&scalar.witness());
                let spec = crate::readback::spec_of(ts, applied).unwrap_or(applied);
                let spellings: Vec<String> = (self.con_candidates(x).iter())
                let start = xspan.end + off;
                let t = self.term(t)?;
                let t = self.term(t)?;
                let t = self.term(t)?;
                let t = self.term(t)?;
                let t = self.term(t)?;
                let t = self.term(t)?;
                let ts = self.terms();
                let u = self.under(x, |s| s.term(u))?;
                match by_their_labels {
                match self.con_ref(x, *span)? {
                match self.con_ref(x, *span)? {
                match sort {
                name: cd.name.clone(),
                None => match self
                None => no_such(format!(
                None => ts.add(Tm::Proj(self.term(t)?, ts.name(f))),
                None => {
                None => {
                None => {
                None => {}
                Ok(ts.add(Tm::PathCon(k.cref, args)))
                out.push((ts.name(&label), a));
                own &= self.level(l)? == Level::param(LevelParam(k as u32), 0);
                Raw::Var(p, 0, _) if p == "Prim" && self.env.lookup_builtin(f).is_some() => {
                Raw::Var(x, past, xspan) => match self.qualified_con(x, *past, c, *span) {
                return Err(self.err(
                return None;
                return None;
                return Ok(ts.add(Tm::Def(d, args)));
                return Ok(ts.add(Tm::Lit(ts.lit(Lit { ext, bytes }).0)));
                return Ok(ts.add(Tm::Var(Ix(i))));
                return self.con_term(&k, &stated(x, past), span, levels, &[]);
                scan(&names, q, 1),
                self.env.globals.limits().stack.bytes() >> 20
                self.locals.push("_"); // anonymous: matches no name
                self.next_meta += 1;
                self.note(*span, RefKind::Hole, None);
                self.note(span, RefKind::Def, Some(x));
                self.note(span, RefKind::Local, None);
                self.note(span, RefKind::Sort, Some(x));
                self.note_con(span, &k, x);
                self.note_exact(dot, RefKind::Con, Some(&k.qualified()));
                self.rec_ty(fields, true)?
                self.rec_ty(places, false)?
                self.spans.insert(spec, a.span());
                Some(d) => {
                Some(DataName::Record(r)) => {
                Some(DataName::Sort(s)) => {
                Some(DataName::Sort(s)) => {
                Some(i) => {
                Some(k) => no_such(format!(
                Some(k) => Some(Ok(k)),
                Some(k) if k.sort.sort as usize == level => Some(Ok(k.clone())),
                Some(l) => l,
                Some(named) => named,
                Some(x) if span.end - span.start > x.len() => self
                sort: SortRef {
                sort_name: d.sorts[cd.sort as usize].name.clone(),
                span,
                span,
                span,
                span,
                span,
                span,
                span,
                start,
                t
                target: target.map(str::to_owned),
                target: target.map(str::to_owned),
                ts.add(Tm::Box(args))
                ts.add(Tm::Cap(args))
                ts.add(Tm::Coe(r, s, line, t))
                ts.add(Tm::CofAnd(a, b))
                ts.add(Tm::CofEq(a, b))
                ts.add(Tm::CofOr(a, b))
                ts.add(Tm::ExtApp(ts.args(&run)))
                ts.add(Tm::ExtLam(ts.name(x), b))
                ts.add(Tm::FCoe(r, s, line, t))
                ts.add(Tm::HCom(args))
                ts.add(Tm::InS(t))
                ts.add(Tm::LamP(phi, b))
                ts.add(Tm::Let(ts.name(x), a, t, u))
                ts.add(Tm::Meta(m))
                ts.add(Tm::OutS(t))
                ts.add(Tm::Pi(ts.name(x), a, b))
                ts.add(Tm::PrfType(phi))
                ts.add(Tm::Rec(fs))
                ts.add(Tm::SubTy(a, phi, u))
                ts.add(Tm::TCoe(args))
                ts.add(Tm::The(a, t))
                ts.add(Tm::Type(l))
                ts.add(Tm::V(r, a, b, e))
                ts.add(Tm::VIn(ts.args(&out)))
                ts.add(Tm::VProj(ts.args(&out)))
                ts.pathp(ts.name(x), body, a0, a1)
                xs.iter()
                {
                {
                {
                || !self.con_candidates(x).is_empty()
                || env.lookup_data(x).is_some()
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                },
                };
            !self.cons.contains_key(x),
            !self.names.contains_key(x),
            " (it is a level parameter, usable only inside `Type …` or `{…}` level arguments)"
            ""
            "_" => self.names.push(None),
            "Declared::insert: `{x}` is a constructor"
            "Declared::insert_con: `{x}` is a definition, sort or record"
            "ProvisionalCons::insert: `{name}` twice in one declaration"
            "the type in a group `(x y : A)` is read once for each name, which multiplies where groups nest: give each nested type a definition of its own, and write its name in the group. Reading {stopped}"
            "with_sort_markers needs a scope with no locals: the sorts of a declaration are bound outside everything else"
            && (depths.pop(), depths.is_empty()).1
            && (i as usize) >= self.locals.len() - self.sort_markers.len()
            && let Ok(i) = found
            && let Ok(i) = self.locals.index_of(x, past)
            && let Some(d) = self.env.lookup_builtin(x)
            && let Some(depths) = self.index.get_mut(&x)
            && let Some(k) = self.qualified_con(x, *past, f, span)
            && p == "Prim"
            && self.con_candidates(p).is_empty()
            && self.env.lookup_data(p).is_none()
            && self.env.lookup_def(p).is_none()
            && self.local_index(p).is_none()
            (
            (g.native_bindings().ext_of(sort) == Some(ext)).then_some((ext, scalar))
            (named.index_of("_", 0), named.index_of("_", 1)),
            (Ok(0), Ok(2), Err(0), 3)
            (Ok(1), Err(0))
            ));
            ));
            ));
            ));
            ));
            ),
            ),
            ),
            ),
            );
            );
            ..self.err(FrontErrorKind::ResourceLimit, span, message)
            .and_then(|p| p.named(x))
            .cloned()
            .collect();
            .collect::<Result<Vec<_>, _>>()?;
            .into_iter()
            .iter()
            .map(|l| self.level(l))
            .provisional_cons
            // (a `Paren` is no name, so the arms that look for one at a spine's head or under a dot do not match)
            // (not reached: `term` has sent it there already)
            // (of the kernel's own definitions a text can mean the three under `Prim`. The Kan
            // ---- the cubical forms ----
            // `Prim.X {ℓ}` meant the builtin, but `Prim` is bound nearer here: say so
            // `sort_markers.len()` locals), not a binder that shadows it
            // a constructor — installed, of this load, or an earlier one of the declaration being
            // a node wider than the name (`f {ℓ}`, `elim X {ℓ}`) is narrowed to the name itself,
            // a sort placeholder of the declaration being read counts as the sort
            // binder it was written with (`_` binds nothing nameable)
            // constant with the declaration's level arguments, applied by ordinary application (to
            // each field is in scope, by its name, in the later field types
            // Ext (ī. A) [faces]: A and the faces under the binders
            // head, as for `X.c`); `Prim` itself denotes nothing on its own
            // how the printer writes one that means it
            // its first occurrence in the node's text
            // levels are compared as levels are everywhere, by value: `ℓ ⊔ 0` is `ℓ`
            // read: a point constructor is written applied to exactly its fields, a bare name being
            // rules' four, `hcom:V` and its like, are taken names and no more: docs/listing.md)
            // the binding that is meant must BE the marker (one of the outermost
            // the editor: the `.X` token, dot included, is the reference (found after the
            // the fields are named 0, 1, …; a component is in scope in the later ones by the
            // the parameters, its fields, its dimension)
            // the path spelling: the endpoints are written OUTSIDE the binder (the kernel helper
            // the zero-field case (packing of `c t̄` happens in the App arm); a path constructor is a
            // weakens them under it)
            // λ [φ]. t binds the proof; `*` denotes it, and as a variable it is spelled `"*"`, which is
            0 => format!(
            0 => Ok(None),
            0,
            1 => Ok(provisional
            _ => format!(
            _ => None,
            _ => self.push_label(x),
            _ => self.term_inner(r)?,
            _ => {
            again_from: None,
            again_from: None,
            assert_eq!(
            assert_eq!(l.index_of(q, 0), scan(&names, q, 0), "after truncate, {q}");
            at.map(|(i, _)| i as u32).ok_or(past.saturating_sub(there))
            bytes: 0,
            definition: None,
            env,
            env,
            env.lookup_def(x).is_some()
            f = self.terms().add(Tm::App(f, u));
            for (k, l) in levels.iter().enumerate() {
            for (label, x, a) in fields {
            for (q, past) in ["x", "y", "z", "_", "", "w"]
            for k in 0..n {
            for u in spine {
            format!(
            FrontErrorKind::ResourceLimit,
            head = f;
            if let Some(d) = self.env.lookup_def(x) {
            if let Some(k) = self.con_ref(x, span)? {
            if let Some(off) = self
            if level < self.sort_markers.len() {
            if level >= self.sort_markers.len() {
            if own {
            if self.refs.is_some() {
            kind,
            KnownCon {
            l.push(&x);
            l.push(x);
            let (k, written, span, ls) = &*con;
            let args = ts.level_args(&ls);
            let at = found.nth(past as usize);
            let cd = &d.cons[c.con as usize];
            let d = self
            let DataName::Sort(sort) = g.lookup_data(scalar.sort())? else {
            let dotted = format!(".{c}");
            let env = self.env;
            let k = k?;
            let level = self.locals.len() - 1 - i as usize;
            let level = self.locals.len() - 1 - i as usize;
            let ls = self.levels(levels)?;
            let ls: Vec<_> = self
            let mut args = Vec::with_capacity(spine.len());
            let mut found = (names.iter().rev().enumerate()).filter(|(_, y)| **y == x && x != "_");
            let mut own = levels.len() == self.level_params.len();
            let scalar = it.scalar().filter(|_| it.name() == name)?;
            let Some(d) = self.env.lookup_builtin(f) else {
            let span = match written {
            let there = found.clone().count() as u32;
            let u = self.term(u)?;
            let why = format!(
            let why = match t {
            level_params,
            level_params,
            limit,
            limit: None,
            limit: Some(Steps),
            locals: Locals::default(),
            locals: Locals::from_names(locals),
            match self.env.lookup_data(x) {
            message,
            names.push(x);
            next_meta: 0,
            next_meta: 0,
            None => (self.globals.lookup(x))
            None => Err(past - depths.len() as u32),
            None => self
            None => self.globals.duplicate(x),
            None => self.globals.lookup_data(x),
            None => {
            None => {
            None,
            Ok(())
            Ok(())
            parts.push(self.term(phi)?);
            parts.push(self.term(t)?);
            pos: Some(line_col(self.src, span.start)),
            provisional_cons: None,
            provisional_cons: None,
            Raw::App(..) => self.app(r)?,
            Raw::App(..) => self.app(r)?,
            Raw::Box(r, s, cap_ty, sides, a, _) => {
            Raw::Cap(r, s, cap_ty, tubes, t, _) => {
            Raw::Coe(r, s, x, a, t, _) => {
            Raw::CofAnd(a, b, _) => {
            Raw::CofBot(_) => ts.add(Tm::CofBot),
            Raw::CofEq(a, b, _) => {
            Raw::CofOr(a, b, _) => {
            Raw::CofSym(c, at, _) => match self.env.lookup_def(c) {
            Raw::CofTop(_) => ts.add(Tm::CofTop),
            Raw::CofTy(_) => ts.add(Tm::CofType),
            Raw::Elim(x, levels, span) => match self.env.lookup_data(x) {
            Raw::Ext(xs, a, faces, _) => {
            Raw::ExtApp(e, dims, _) => {
            Raw::FCoe(r, s, x, a, t, _) => {
            Raw::HCom(r, s, a, tubes, cap, _) => {
            Raw::Hole(span) => {
            Raw::I(_) => ts.add(Tm::IType),
            Raw::I0(_) => ts.add(Tm::I0),
            Raw::I1(_) => ts.add(Tm::I1),
            Raw::InS(t, _) => {
            Raw::Inst(x, past, levels, span) => self.inst(x, *past, levels, *span)?,
            Raw::Inst(x, past, ls, span)
            Raw::Lam(sort, x, b, _) => {
            Raw::LamP(phi, b, _) => {
            Raw::Let(x, a, t, u, _) => {
            Raw::Lit(it, span) => self.literal(it, *span)?,
            Raw::OutS(t, _) => {
            Raw::Paren(t, _) => self.term(t)?,
            Raw::PathP(x, a, a0, a1, _) => {
            Raw::Pi(x, a, b, _) => {
            Raw::Pis(xs, a, b, _) => {
            Raw::PLam(x, b, _) => {
            Raw::PrfTy(phi, _) => {
            Raw::Proj(inner, c, ls, span) => match &**inner {
            Raw::Proj(t, f, levels, span) => match self.dotted_name(t, f, levels, *span)? {
            Raw::Rec(fields, _) => {
            Raw::RecTy(fields, _) => {
            Raw::Sigma(comps, _) => {
            Raw::Star(_) => ts.add(Tm::Prf),
            Raw::SubTy(a, phi, u, _) => {
            Raw::Sys(comps, _) => self.sys(comps)?,
            Raw::TCoe(r, s, x, a, es, t, _) => {
            Raw::The(a, t, _) => {
            Raw::Type(l, _) => {
            Raw::V(r, a, b, e, _) => {
            Raw::Var(x, past, span)
            Raw::Var(x, past, span) => self.resolve(x, *past, *span, &[])?,
            Raw::VIn(parts, _) => {
            Raw::VProj(parts, _) => {
            RawLevel::Max(l, r) => self.level(l)?.max(&self.level(r)?),
            RawLevel::Num(_) => return Span { start: 0, end: 0 },
            RawLevel::Num(n) => Level::constant(*n),
            RawLevel::Plus(a, _) | RawLevel::Max(a, _) => l = a,
            RawLevel::Plus(inner, n) => match self.level(inner)?.plus(*n) {
            RawLevel::Var(_, s) => return *s,
            RawLevel::Var(a, span) => match self.level_params.iter().position(|p| p == a) {
            read_again: 0,
            read_again: 0,
            RefKind::Proj,
            refs: None,
            refs: None,
            resource: Steps,
            return Err(self.err(
            return Err(self.err(
            return Err(self.err(
            return Err(self.err(
            return Err(self.err(
            return Err(self.err(FrontErrorKind::UnboundName, span, why));
            return Err(self.too_deep(level_span(l)));
            return Err(self.too_deep(r.span()));
            return match self.provisional_cons.and_then(|p| p.named(c)) {
            return None;
            return Ok(Some(ts.add(Tm::Def(d, args))));
            return Ok(ts.add(Tm::Def(d, args)));
            return Ok(ts.add(Tm::Var(Ix(i))));
            return self
            return self.con_term(k, written, *span, ls, &args);
            self.index.remove(&x);
            self.locals.len(),
            self.locals.push(x);
            self.locals.push(x);
            self.locals.push_label(f);
            self.locals.push_label(sort);
            self.note_as(span, RefKind::Con, Some(c), Some(&k.qualified()));
            self.note_as(span, RefKind::Def, Some(x), Some(&format!("Prim.{x}")));
            self.note_exact(xspan, RefKind::Sort, Some(x));
            self.note_qualified_con(x, *xspan, f, span, &k);
            self.pop();
            self.read_again += self.spans.len() - from;
            sink.borrow_mut().push(Ref {
            sink.borrow_mut().push(Ref {
            Some((it, _)) if it.len() <= 80 => format!("write this literal `\\{name} {it}`"),
            Some((printed, bytes)) if printed == text => {
            Some(_) => None,
            Some(_) => {
            Some(DataName::Record(_)) | None => None,
            Some(DataName::Sort(s)) => match self.env.con_of_sort(s, c) {
            Some(DeclaredName::Def(_)) => None,
            Some(DeclaredName::Def(_)) => Some("a definition".to_owned()),
            Some(DeclaredName::Def(d)) => Some(d),
            Some(DeclaredName::Record(_)) => Some("a record".to_owned()),
            Some(DeclaredName::Record(r)) => Some(DataName::Record(r)),
            Some(DeclaredName::Sort(_)) => Some("a data type".to_owned()),
            Some(DeclaredName::Sort(s)) => Some(DataName::Sort(s)),
            Some(held) => self.globals.duplicate_held_by(x, &held),
            Some(k) => Ok((self.names.len() - 1 - depths[k] as usize) as u32),
            Some(n) => self.con((k.cref, n), written, span, levels, args),
            sort_markers: Vec::new(),
            sort_markers: Vec::new(),
            Span {
            span,
            span: Some((span.start, span.end)),
            spans: BTreeMap::new(),
            spans: BTreeMap::new(),
            spine.push(&**u);
            src,
            src,
            steps: limit,
            was.is_none(),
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
            } else {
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
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (c, want): (ConRef, usize),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // (a sort or a label `_` is found, past a binder `_`, which is not counted)
        // (past the top-level item stands no sort: the text is a projection, from whatever that is)
        // `Prim.X`: a built-in definition by its module, whatever a nearer `X` denotes —
        // `X.c`: a constructor written by its sort (`docs/kernel/signatures.md`, "Names")
        // a record, a constructor), which hides the module as in the surface language
        // flatten the spine so that `c t₁ … tₙ` with c a constructor becomes one node
        // outermost: the kernel's built-in prelude, the implicitly open module `Prim`
        // the field name is the span's tail: `t.f`
        // unless `Prim` itself is a local or any declaration here (a definition, a sort,
        0 => x.into(),
        _ => format!("{x}@{past}").into(),
        args: &[TmId],
        args: &[TmId],
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(l.index_of("x", 0), scan(&names, "x", 0));
        assert_eq!(l.len(), 3);
        assert_eq!(named.index_of("_", 0), Err(0));
        by_their_labels: bool,
        c: &str,
        debug_assert!(
        debug_assert!(
        debug_assert!(
        debug_assert!(was.is_none(), "Declared::insert: `{x}` registered twice");
        env: NameEnv<'g>,
        Err(self.err(FrontErrorKind::Parse, span, why))
        Err(self.err(FrontErrorKind::UnboundName, span, message))
        f: &str,
        f: impl FnOnce(&mut Self) -> Result<T, FrontError>,
        f: impl FnOnce(&mut Self) -> Result<T, FrontError>,
        fields: impl Iterator<Item = (Cow<'r, str>, &'r str, &'r Raw)>,
        for (k, x) in script.iter().enumerate() {
        for (phi, t) in comps {
        for f in fields {
        for q in ["x", "y", "z", "_", "w"] {
        for sort in names {
        for u in spine {
        for x in names {
        for x in parameters {
        for x in xs {
        format!("{}.{}", self.sort_name, self.name)
        found
        found.extend(self.env.cons_named(x));
        FrontError {
        FrontError {
        FrontError { limit, ..refusal }
        g.lookup(&format!("Prim.{x}")).filter(|&d| g.is_prelude(d))
        if !levels.is_empty() {
        if !levels.is_empty() {
        if (left == 0 || (left == 1 && item()))
        if args.len() != want {
        if found != Err(0) || self.env.lookup_def(x).is_some() {
        if left == 0 {
        if let Ok(i) = found {
        if let Raw::Var(p, 0, pspan) = t
        if let Raw::Var(x, past, xspan) = t
        if let Some(con) = self.point_constructor(head)? {
        if let Some(sink) = &self.refs {
        if let Some(sink) = &self.refs {
        if let Some(Some(x)) = self.names.pop()
        if levels.is_empty()
        if outermost && let Some((from, _)) = self.again_from.take() {
        if self.env.globals.limits().stack.exhausted() {
        if self.env.globals.limits().stack.exhausted() {
        if self.locals.index_of(x, past).is_ok() {
        if self.refs.is_some() {
        if self.refs.is_some() {
        if self.sort_markers.iter().any(|m| m == x)
        k: &KnownCon,
        l
        l.pop();
        l.truncate(4);
        let (depth, outermost) = (self.locals.len(), self.again_from.is_none());
        let (name, text) = written.split_once(' ').expect("the lexer found a space");
        let (ts, depth) = (self.terms(), self.locals.len());
        let a = ts.args(args);
        let args = ts.args(&parts);
        let args = ts.level_args(&ls);
        let body = self.under(x, |s| s.term(t))?;
        let bound = g.natives().iter().find_map(|(ext, it)| {
        let con = match head {
        let depth = self.locals.len();
        let depth = self.names.len() as u32;
        let depths = self.index.get(x).map_or(&[][..], Vec::as_slice);
        let found = self.locals.index_of(x, past);
        let found = self.locals.index_of(x, past);
        let from = Locals::from_names(vec!["a".into(), "_".into(), "a".into()]);
        let g = self.env.globals;
        let g = self.globals;
        let head = || stated(x, past);
        let held = match self.declared.get(x) {
        let hint = if self.level_params.iter().any(|p| p == x) {
        let item = || {
        let left = found.err().unwrap_or(0);
        let levels = levels
        let limit = self.env.globals.limits().max_steps;
        let limit = Some(antt_terms::store::Resource::Stack);
        let ls: Vec<_> = levels.iter().map(|l| ts.level(l.clone())).collect();
        let message = format!(
        let message = match past {
        let mut doms = Vec::with_capacity(n);
        let mut f = self.term(head)?;
        let mut found: Vec<KnownCon> = self
        let mut head = r;
        let mut l = Locals::default();
        let mut l = Locals::default();
        let mut named = Locals::default();
        let mut names: Vec<&str> = Vec::new();
        let mut out = self.declared.cons_named(x).to_vec();
        let mut out = Vec::new();
        let mut parts = Vec::with_capacity(2 * comps.len());
        let mut spine = Vec::new();
        let no_such = |what: String| Some(Err(self.err(FrontErrorKind::UnboundName, span, what)));
        let parsed = scalar.parse(text).filter(|it| scalar.is_canonical(it));
        let provisional = self.provisional_cons.and_then(|p| p.named(x));
        let r = f(self);
        let r = f(self);
        let refusal = self.err(
        let resolved = (|| {
        let result = (|| {
        let scan = |names: &[&str], x: &str, past: u32| -> Result<u32, u32> {
        let script = ["x", "y", "_", "x", "", "z", "y"];
        let Some((ext, scalar)) = bound else {
        let start = span.end.saturating_sub(f.len());
        let stopped = crate::words::for_the_command(&ResourceLimitExceeded {
        let t = match r {
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let ts = self.terms();
        let was = self.by_name.insert(name.to_owned(), con);
        let was = self.names.insert(x.to_owned(), d);
        let why = match parsed.map(|it| (scalar.print(&it), it)) {
        let x: Rc<str> = Rc::from(x);
        level_params: Vec<String>,
        levels: &[Level],
        levels: &[Level],
        levels: &[Level],
        levels: &[RawLevel],
        levels: &[RawLevel],
        locals: Vec<String>,
        ls.iter().map(|l| self.level(l)).collect()
        match depths.len().checked_sub(1 + past as usize) {
        match held {
        match k.arity {
        match l {
        match self.declared.get(x) {
        match self.declared.get(x) {
        match self.env.lookup_data(x) {
        match usize::from(provisional.is_some()) + self.env.con_count(x) {
        match x {
        named.pop();
        named.pop();
        named.push("_");
        named.push_label("_");
        names.pop();
        names.truncate(4);
        Ok(con.map(Box::new))
        Ok(f)
        Ok(match l {
        Ok(match r {
        Ok(None)
        Ok(t)
        Ok(ts.add(Tm::Bind(ts.name(x), body)))
        Ok(ts.add(Tm::Con(c, a)))
        Ok(ts.add(Tm::RecTy(ts.fields(&out))))
        Ok(ts.add(Tm::Sys(args)))
        out
        out.extend(self.globals.cons_named(x).iter().map(|&c| {
        past: u32,
        past: u32,
        past: u32,
        r
        r
        resolved.map(|()| doms)
        result?;
        Scope {
        Scope {
        self
        self
        self
        self
        self.by_name.get(name)
        self.cons.entry(x.to_owned()).or_default().push(con);
        self.cons.get(x).map_or(&[], Vec::as_slice)
        self.cons_named(x).into_iter().find(|k| k.sort == s)
        self.declared.cons_named(x).len() + self.globals.cons_named(x).len()
        self.declared.contains(x) || self.globals.name_taken(x)
        self.declared.get(x).is_some() || self.globals.name_taken_for_con(x)
        self.env.globals.terms()
        self.index.entry(x.clone()).or_default().push(depth);
        self.locals.index_of(x, 0).ok()
        self.locals.index_of(x, past) == Err(0)
        self.locals.pop();
        self.locals.push(x);
        self.locals.truncate(depth);
        self.locals.truncate(depth);
        self.locals.truncate(depth);
        self.names.contains_key(x) || self.cons.contains_key(x)
        self.names.get(x).copied()
        self.names.len()
        self.names.push(Some(x));
        self.note(
        self.note_as(span, kind, target, target);
        self.provisional_cons = Some(cons);
        self.refs = sink.cloned();
        self.resolve(x, past, span, &levels)
        self.sort_markers = names.to_vec();
        self.spans
        self.spans.insert(t, r.span());
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        span: Span,
        spine.reverse();
        src: &'g str,
        t: &Raw,
        use antt_terms::store::{Resource::Steps, ResourceLimitExceeded};
        while let Raw::App(f, u, _) = head {
        while self.names.len() > depth {
        written: &str,
        x: &str,
        x: &str,
        x: &str,
        x: &str,
        x: &str,
        xs: impl IntoIterator<Item = &'x String>,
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
        } else {
        })
        })
        })();
        })();
        }));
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
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[must_use]
    #[test]
    ) -> Option<Result<KnownCon, FrontError>> {
    ) -> Result<Option<TmId>, FrontError> {
    ) -> Result<T, FrontError> {
    ) -> Result<T, FrontError> {
    ) -> Result<TmId, FrontError> {
    ) -> Result<TmId, FrontError> {
    ) -> Result<TmId, FrontError> {
    ) -> Result<TmId, FrontError> {
    ) -> Result<TmId, FrontError> {
    ) -> Scope<'g> {
    // down the left spine by a loop: asked for on the error path, where no stack may be left
    ///
    /// ([`FrontErrorKind::AmbiguousName`]; `docs/kernel/signatures.md`, "Names" — the core format
    /// ([`NameEnv::taken_for_con`], and not another name of its declaration).
    /// ([`NameEnv::taken`]).
    /// (`sort_markers`); its constructors are the provisional ones read so far.
    /// (another sort's constructor may bear the name; the kernel's rule,
    /// (docs/listing.md, "What a name means in core text").
    /// (which the kernel's own tables cannot describe yet) or an installed one — in the same
    /// [`antt_terms::data::DataSig::first_unavailable_name`]).
    /// `[φ₁ ↦ t₁ | …]` as a kernel `Sys` node.
    /// `c t̄`: a constructor applied to exactly its fields (no level arguments — the type supplies
    /// `docs/kernel/universe.md`) — the outermost scope of every file, as if it began by opening
    /// `None`: an anonymous binder, `_`, to which nothing refers
    /// `Prim.x` wherever `Prim` itself is not bound nearer (builtins live in
    /// `Prim`, open by default, shadowable).
    /// `X {ᾱ}`), and at any other levels the signature is invalid.
    /// `x {ℓ̄}`, with x's mark. (Out of line for `term_inner`'s frame: see [`Self::group_domains`].)
    /// `x. t`: a kernel `Bind` node.
    /// `x.c` read as a constructor written by its sort (`X.c`): `None` when `x` does not name a
    /// `X.c` — the key the editor's tables know it by, unique where the bare name is not.
    /// `X`, the constructor at the `.c` token — whole, dot included, as the editor's lexer sees
    /// A label of a record type, a declared record's field, or a sort of the declaration that is being read: it binds whatever its spelling, `_` too
    /// A native literal, in the one spelling that its extension prints.
    /// A scope with the given locals already bound (outermost first) — for resolving the pieces
    /// A sort or record by name, as the kernel's table answers it.
    /// after the parser stopped refusing.
    /// An application. `term` calls it directly, so that a nest of applications does not pay `term_inner`'s frame.
    /// and the text is a projection after all; otherwise sort `x`'s constructor `c`, or the error
    /// and this recursion's frame is as large, so it would reach the end of the stack a breath
    /// as `written` — a constructor, keyed `X.c`, written `c`.
    /// binding whatever it is; then the built-in `Prim.x`.
    /// building them (name resolution asks this of every name that is not a local or a
    /// Collect every identifier occurrence this scope resolves into `sink` (for the editor).
    /// constructor applied to exactly its fields (no level arguments — the type supplies them,
    /// Constructors by name: several when constructors of different declarations share one.
    /// constructors of several sorts bear it, the error saying to write it by its sort
    /// declaration's own parameter at that place is then the same as `X` (the printer writes
    /// definition; the answer is nearly always 0 or 1).
    /// Earlier constructors of the declaration being read, usable in boundary terms.
    /// Every constructor named `x` in view, innermost first: the declaration being read's, this
    /// Every constructor named `x` — this load's, then the published ones.
    /// fewer, and `n` more are to be passed over outside them.
    /// fields are the spine. (Boxed and out of line for [`Self::app`]'s frame.)
    /// follow — the parser ahead of it probes too, but reads some shapes in less stack per level
    /// How many constructors are named `x` — this load's plus the published ones — without
    /// How many terms the finished second and later readings of groups' types have resolved ([`Self::group_domains`]).
    /// Innermost local named `x`, as a de Bruijn index. A `_` that is no label is anonymous: nothing refers to it.
    /// Inside a data declaration the sorts being declared are bound as local placeholders (so
    /// is resolved with k−1 ANONYMOUS placeholders in scope (weakening), never with the xᵢ visible.
    /// It binds the sorts `names`, and inside them the declaration's `parameters`, in a scope that has no locals yet. A sort binds whatever its
    /// it, found after the head.
    /// level arguments `levels` and, packed by the application arm, fields `args`: a point
    /// line, likewise. It does not recurse: a projection's own recursion starts from `term_inner`.)
    /// load's and the installed ones: `None` if none bears the name, the one that does, or, when
    /// load's, the installed ones.
    /// located [`FrontErrorKind::ResourceLimit`] error, a term nested deeper than the thread can
    /// name means in core text"): the locals, innermost first; then the top-level item of the name, one
    /// narrowed out of `c {ℓ̄}`; or the `.c` of `X.c`), its target the constructor by its sort,
    /// Nested groups multiply these readings and no task of the kernel counts them. So the terms of the second and later readings count against the step limit, for each `Scope`.
    /// of a data signature, each in exactly the context `signatures.md` R1 allows it.
    /// ordinary application).
    /// Out of line, like [`Self::rec_ty`]: the results they hold while they unbind their names would
    /// parameters and levels, R3).
    /// passes over exactly the locals.
    /// Probed like [`Scope::term`]: a `⊔` chain is read by the parser one probed frame per level
    /// probes the session's stack budget (`Globals::limits`) once per term and refuses, with a
    /// R3), or a path constructor, the constant `c{ℓ̄}` (no packed fields: it is applied by
    /// Record `X.c` (the node at `span`, its head `X` at `xspan`) for the editor: the sort at
    /// Record a constructor occurrence for the editor: the span of the name as WRITTEN (bare `c`,
    /// Record an occurrence at exactly `span` (no narrowing).
    /// Record an occurrence whose target (the key the editor knows it by) differs from the name
    /// Register the constructor `x`. The caller has checked it is free
    /// Register the definition, sort or record `x`. The caller has checked it is free
    /// Resolve a list of written level arguments.
    /// Resolve a term in the current scope. The descent is as deep as the term's nesting, so it
    /// resolves nothing by type).
    /// Run `f` with `x` bound innermost.
    /// Run `f` with the binders `xs` bound (outermost first).
    /// Sort `s`'s constructor named `x` — what `X.x` denotes for `X` the sort's name.
    /// sort here — an ordinary local (which shadows any sort), a definition, a record, nothing —
    /// sort or record may not be named.
    /// spelling, `_` too; a parameter `_` binds nothing (docs/listing.md, "What a name means in core text").
    /// stack but never here.
    /// term is no guarantee this pass could (`antt_terms::stack`).
    /// than this pass lowers them in (a nest of projections, `((x).a).a`, measured), so its passing a
    /// that it has none. A sort of the declaration being read is in scope as a placeholder local
    /// that shadowing and scoping are the ordinary ones); `X {ℓ̄}` with each level equal to the
    /// The binding of `x` after `past` nearer ones, as a de Bruijn index. `Err(n)`: the locals have
    /// the built-in module `Prim`: a bare `x` reaches it only when nothing nearer bears the name,
    /// The constructor a BARE name denotes — among those of the declaration being read, this
    /// The constructor written by its sort: `X.c`.
    /// The declaration's first sort — how a duplicate error names the declaration.
    /// The depths at which each bound name is bound, innermost last. Anonymous binders are on the
    /// The domains of (x₁ … xₙ : A) → B: binder k's is A under x₁…xₖ₋₁, none of which it may mention — so it
    /// The earlier constructors of a data declaration being read ([`ProvisionalCons`]).
    /// The index agrees with the innermost-first scan it replaces: shadowing, anonymous binders,
    /// The kernel's built-in definition `Prim.x` (`Fiber`, `IsContr`, `Equiv`:
    /// The kernel's duplicate error for `x`, naming what holds it — an item of this load
    /// The outermost such reading in progress: how many terms were resolved before it, and the place of the type that it reads.
    /// The POINT constructor that `head` names: bare, with (refused) level arguments, or by its sort, `X.c`. Its
    /// The record type of these fields: (label, the name under which the later fields' types mean it, type). `by_their_labels`: that name is the label, which binds
    /// The source span of every term produced so far.
    /// The term for a resolved constructor reference written `written` (bare or `X.c`) with
    /// unbinding by `pop`/`truncate`, and a mark that passes over so many.
    /// What `t.f` is if it is no projection: `Prim.X`, or `X.c`, which alone take level arguments. (Out of
    /// What `x` means after `past` nearer bindings of its spelling are passed over (docs/listing.md, "What a
    /// whatever its spelling.
    /// Where each produced term came from, for positioning kernel errors.
    /// Whether `x@past` means what a bare `x` would mean with no local of that spelling in scope: the mark
    /// Whether `x` already denotes something — constructors included: what a new definition,
    /// Whether a definition, sort or record is named `x`: what a new CONSTRUCTOR may not be named
    /// Whether a definition, sort, record OR constructor of this load is named `x`.
    /// widen the frame of `term_inner`, which every level of every term pays for.
    /// With the earlier fields of a declared record bound inside those, outermost first. A field binds whatever its spelling.
    /// words the kernel's doors use (`Globals::duplicate`).
    again_from: Option<(usize, Span)>,
    by_name: TextMap<String, KnownCon>,
    Con,
    cons: TextMap<String, Vec<KnownCon>>,
    Def(DefId),
    Def,
    env: NameEnv<'g>,
    fn app(&mut self, r: &Raw) -> Result<TmId, FrontError> {
    fn bind(&mut self, x: &str, t: &Raw) -> Result<TmId, FrontError> {
    fn con(
    fn con_candidates(&self, x: &str) -> Vec<KnownCon> {
    fn con_ref(&self, x: &str, span: Span) -> Result<Option<KnownCon>, FrontError> {
    fn con_term(
    fn dotted_name(
    fn err(&self, kind: FrontErrorKind, span: Span, message: String) -> FrontError {
    fn from_names(names: Vec<String>) -> Locals {
    fn group_domains(&mut self, n: usize, a: &Raw) -> Result<Vec<TmId>, FrontError> {
    fn index_of(&self, x: &str, past: u32) -> Result<u32, u32> {
    fn inst(
    fn len(&self) -> usize {
    fn level(&self, l: &RawLevel) -> Result<Level, FrontError> {
    fn levels(&self, ls: &[RawLevel]) -> Result<Vec<Level>, FrontError> {
    fn literal(&self, written: &str, span: Span) -> Result<TmId, FrontError> {
    fn local_index(&self, x: &str) -> Option<u32> {
    fn locals_index_matches_a_scan() {
    fn note(&self, span: Span, kind: RefKind, target: Option<&str>) {
    fn note_as(&self, span: Span, kind: RefKind, written: Option<&str>, target: Option<&str>) {
    fn note_con(&self, span: Span, k: &KnownCon, c: &str) {
    fn note_exact(&self, span: Span, kind: RefKind, target: Option<&str>) {
    fn note_qualified_con(&self, x: &str, xspan: Span, c: &str, span: Span, k: &KnownCon) {
    fn past_the_locals(&self, x: &str, past: u32) -> bool {
    fn point_constructor(&self, head: &Raw) -> Result<Option<Box<WrittenCon>>, FrontError> {
    fn pop(&mut self) {
    fn push(&mut self, x: &str) {
    fn push_label(&mut self, x: &str) {
    fn qualified_con(
    fn read_too_often(&self, span: Span) -> FrontError {
    fn rec_ty<'r>(
    fn resolve(
    fn sys(&mut self, comps: &[(Raw, Raw)]) -> Result<TmId, FrontError> {
    fn term_inner(&mut self, r: &Raw) -> Result<TmId, FrontError> {
    fn terms(&self) -> &'g Terms {
    fn too_deep(&self, span: Span) -> FrontError {
    fn truncate(&mut self, depth: usize) {
    fn under<T>(
    fn under_all<'x, T>(
    Hole,
    index: TextMap<Rc<str>, Vec<u32>>,
    level_params: Vec<String>,
    LevelParam,
    Local,
    locals: Locals,
    loop {
    match past {
    names: TextMap<String, DeclaredName>,
    names: Vec<Option<Rc<str>>>,
    next_meta: u32,
    Proj,
    provisional_cons: Option<&'g ProvisionalCons>,
    pub arity: Option<usize>,
    pub cref: ConRef,
    pub decl_name: std::sync::Arc<str>,
    pub declared: &'g Declared,
    pub fn con_count(&self, x: &str) -> usize {
    pub fn con_of_sort(&self, s: SortRef, x: &str) -> Option<KnownCon> {
    pub fn cons_named(&self, x: &str) -> &[KnownCon] {
    pub fn cons_named(&self, x: &str) -> Vec<KnownCon> {
    pub fn contains(&self, x: &str) -> bool {
    pub fn duplicate(&self, x: &str) -> antt_terms::Error {
    pub fn get(&self, x: &str) -> Option<DeclaredName> {
    pub fn insert(&mut self, name: &str, con: KnownCon) {
    pub fn insert(&mut self, x: &str, d: DeclaredName) {
    pub fn insert_con(&mut self, x: &str, con: KnownCon) {
    pub fn into_spans(self) -> BTreeMap<TmId, Span> {
    pub fn lookup_builtin(&self, x: &str) -> Option<DefId> {
    pub fn lookup_data(&self, x: &str) -> Option<DataName> {
    pub fn lookup_def(&self, x: &str) -> Option<DefId> {
    pub fn named(&self, name: &str) -> Option<&KnownCon> {
    pub fn new(src: &'g str, env: NameEnv<'g>, level_params: Vec<String>) -> Scope<'g> {
    pub fn qualified(&self) -> String {
    pub fn taken(&self, x: &str) -> bool {
    pub fn taken_for_con(&self, x: &str) -> bool {
    pub fn term(&mut self, r: &Raw) -> Result<TmId, FrontError> {
    pub fn with_fields(mut self, fields: &[String]) -> Scope<'g> {
    pub fn with_locals(
    pub fn with_provisional_cons(mut self, cons: &'g ProvisionalCons) -> Scope<'g> {
    pub fn with_refs(mut self, sink: Option<&RefSink>) -> Scope<'g> {
    pub fn with_sort_markers(mut self, names: &[String], parameters: &[String]) -> Scope<'g> {
    pub globals: &'g Globals,
    pub kind: RefKind,
    pub name: std::sync::Arc<str>,
    pub sort: SortRef,
    pub sort_name: std::sync::Arc<str>,
    pub span: Span,
    pub target: Option<String>,
    read_again: usize,
    Record(RecordId),
    Record,
    refs: Option<RefSink>,
    Sort(SortRef),
    Sort,
    sort_markers: Vec<String>,
    spans: BTreeMap<TmId, Span>,
    src: &'g str,
    use super::Locals;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Default)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! ([`Declared`]: prepared, not yet checked) or already published in [`Globals`]; anything else
//! is [`FrontErrorKind::UnboundName`]. This is where "a definition mentioning itself or a later
//! name" fails: neither is declared yet.
//! names to positions, and remaining names to the items declared earlier in the file
//! Nothing here is trusted: the kernel re-checks scoping (indices, `DefId`s, level arity) on
//! Resolves local binders and record-telescope fields to de Bruijn indices, level parameter
//! Scope checking: named syntax ([`crate::ast`]) to kernel terms ([`antt_terms::syntax`]).
//! the terms this produces.
/// (`Session::load` builds the whole file before checking any of it: `docs/parallelism.md`, stage
/// `X.c` — the constructor written by its sort, as it must be where constructors of several
/// A definition, sort or record name is in at most one of the two — duplicates are refused at
/// a later constructor's boundary can apply an earlier one (`loop`'s faces are `base`). A map,
/// A name as a message states it, with its mark if it has one.
/// A point constructor at the head of an application, its spelling, its place and the level arguments written on it.
/// are when a bare name is ambiguous.
/// constant applied by ordinary application); and its sort, by reference and by name, for
/// constructor's written arity is only known once its type has been built and split, and building
/// Constructors of a data declaration still being read (not yet installed), by name — so that
/// instead.)
/// its later component types under n binders, and a scan made that quadratic).
/// lookup rather than a scan of every enclosing binder (a record type or Σ with n components resolves
/// name made reading a wide declaration quadratic. One per name: a declaration's constructors
/// name to the depths of its bindings — so that resolving a name, with a mark or without, is one hash
/// needs the earlier names. (A parallel Phase A would have to take the arity from the raw syntax
/// not a list: every constructor's type is resolved against all the earlier ones, and a scan per
/// One constructor as name resolution knows it: its reference; for a POINT constructor its
/// One resolved identifier occurrence, for the editor (`crate::ide`): where it is, what kind of
/// PREPARED — its terms built and frozen and its kernel id fixed — though not yet checked
/// projections carry none yet — their binding sites come with the elaborator's tables).
/// published (the built-in prelude's three under `Prim`; the items of an earlier load on the same session).
/// published tables before. Constructors are declared beside these ([`Declared::insert_con`]).
/// Registered as each item finishes being prepared — not by a separate syntactic pass, because a
/// registration; a constructor name may be in both (constructors of different declarations may
/// share a name).
/// sorts bear one name (`docs/kernel/signatures.md`, "Names") — and for saying which sorts those
/// take distinct names, which the session checks on the raw names before reading any type.
/// The names bound around the term being resolved, innermost last, with an index from each
/// The names this load has declared so far, in file order (see [`DeclaredName`], [`KnownCon`]).
/// thing it names, and the name of the top-level item it refers to when it has one (locals and
/// two, Phase A). Exactly what resolving a later item's reference needs, and what it read from the
/// What a top-level TYPE or definition name of the file being loaded denotes once its item is
/// What names resolve against: this load's declared items first, then what the kernel's table has
/// Where resolved occurrences are collected; shared by every scope a session creates.
/// written arity — the number of fields `c t̄` applies it to (`None` for a path constructor, a
fn level_span(mut l: &RawLevel) -> Span {
fn stated(x: &str, past: u32) -> Cow<'_, str> {
impl Declared {
impl KnownCon {
impl Locals {
impl ProvisionalCons {
impl<'g> NameEnv<'g> {
impl<'g> Scope<'g> {
mod tests {
pub enum DeclaredName {
pub enum RefKind {
pub struct Declared {
pub struct KnownCon {
pub struct NameEnv<'g> {
pub struct ProvisionalCons {
pub struct Ref {
pub struct Scope<'g> {
pub type RefSink = std::rc::Rc<std::cell::RefCell<Vec<Ref>>>;
struct Locals {
type WrittenCon = (KnownCon, String, Span, Vec<Level>);
use antt_terms::globals::DataName;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DefId, Ix, Lit, MetaId, RecordId, SortRef, Terms, Tm, TmId};
use crate::ast::{BinderSort, Raw, RawLevel, Span};
use crate::hashed::TextMap;
use crate::lexer::line_col;
use crate::{FrontError, FrontErrorKind};
use std::borrow::Cow;
use std::collections::BTreeMap;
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
