




















































                                        format!("a λ binder is annotated only with its sort, `𝕀` or `𝔽` (the type of a term binder comes from the ascription); found {}", t.describe()),
                                        s.start,
                                        self.error_at(self.end, "expected `𝕀` or `𝔽`".into())
                                    "an annotated λ binder names at least one variable: `(i : 𝕀)`, `(φ ψ : 𝔽)`".into(),
                                    ));
                                    );
                                    return Err(
                                    return Err(self.error_at(
                                    self.here(),
                                "in an annotated λ binder `(i : 𝕀)` / `(φ : 𝔽)`",
                                &Tok::Colon,
                                ));
                                binders.push((sort, x, s));
                                None => {
                                return Err(self.error_at(
                                Some((t, s)) => {
                                Some((Tok::KwCof, _)) => BinderSort::Cof,
                                Some((Tok::KwI, _)) => BinderSort::Interval,
                                xs.push(self.name("as a λ binder")?);
                                }
                                }
                            "after a field name in a record literal `record {f = t; …}`",
                            "after a field name in a record type `{f : A; …}`",
                            "each component of a `×` type is its own parenthesized binder of one name, with `×` between components: write `(a : A) × (b : B) × C`, not `(a b : A) × C` or `(a : A) (b : B) × C`".into(),
                            "expected a number after `+` in a level, found {}",
                            "unexpected {} after constructor `{cname}`'s type",
                            &Tok::Colon,
                            &Tok::Eq,
                            )?;
                            // (an empty group would bind nothing: a dropped name would pass unseen)
                            binders.push((BinderSort::Term, x, s));
                            break;
                            break;
                            end,
                            end,
                            end: self.prev_end(),
                            es.push(p.term()?);
                            for (x, s) in xs {
                            if xs.is_empty() {
                            let (x, s) = self.name("as a λ binder")?;
                            let mut xs = Vec::new();
                            let sort = match self.next() {
                            self.expect(
                            self.expect(&Tok::RParen, "closing an annotated λ binder")?;
                            self.pos += 1;
                            start,
                            start,
                            start: s.start,
                            start: s.start,
                            t.describe()
                            t.describe()
                            while let Some(Tok::Ident(_)) = self.peek() {
                            }
                            }
                            }
                            };
                        "`Ext` binds at least one dimension: `Ext (i. A) […]`".into(),
                        "each component of a `×` type binds one name: write `(a : A) × (b : A) × C`, not `(a b : A) × C`".into(),
                        "expected `where` after `{kw} {name} … : … Type ℓ`, found {}",
                        ));
                        ),
                        ),
                        )?;
                        )?;
                        _ => break,
                        Box::new(body),
                        Box::new(body),
                        Box::new(body),
                        Box::new(phi),
                        Box::new(t),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        end: self.prev_end(),
                        es.push(p.term()?);
                        f,
                        fields.push((f, self.bracketed(|p| p.term())?));
                        fields.push((f, self.term()?));
                        format!(
                        format!(
                        format!("the level parameter `{p}` is declared twice"),
                        if !self.eat(&Tok::Semi) {
                        if !self.eat(&Tok::Semi) {
                        let (f, _) = self.field_name()?;
                        let (f, _) = self.field_name()?;
                        let (x, _) = xs.into_iter().next().expect("one binder");
                        let end = self.prev_end();
                        levels,
                        ls.push(self.level()?);
                        Raw::Pi(x, Box::new(a), Box::new(cod), Span { start, end })
                        Raw::Pis(xs, Box::new(a), Box::new(cod), Span { start, end })
                        return Err(self.error_at(
                        s.start,
                        s.start,
                        self.error_at(self.end, "expected a number after `+` in a level".into())
                        self.expect(
                        self.expect(
                        self.here(),
                        self.level_args()?
                        Some(Tok::Ident(_)) => {
                        Some(Tok::LParen) => {
                        sort,
                        Span {
                        Span {
                        Span {
                        Span { start, end },
                        start,
                        start,
                        start,
                        start,
                        start,
                        start,
                        start,
                        start,
                        t = Raw::Paren(Box::new(t), Span { start, end });
                        t.describe()
                        Vec::new()
                        while p.eat(&Tok::Comma) {
                        x,
                        x,
                        xs[0].1.start,
                        }
                        }
                        }
                        }
                        }
                        },
                        },
                        },
                    "_".into(),
                    "a face `φ ↦ t` is expected after `|`: a system has no trailing bar".into(),
                    "after `box r s A`: the sides `[φ ↦ (i. B) u | …]`",
                    "after `cap r s A`: the type's tubes `[φ ↦ i. B | …]`",
                    "after `Ext (ī. A)`: the boundary `[φ ↦ u | …]`",
                    "after `hcom r s A`: the tubes `[φ ↦ i. t | …]`",
                    "after `tcoe r s (z. X ps)`: the argument's index tuple `⟨e₁, …⟩`",
                    "after binders `(x : A)` (`→` for a Π type, `×` for a positional record type)",
                    "after the `let`-bound name (a `let` needs a type: `let x : A = t in u`)",
                    "after the λ binders (written `λ x y. body`, with a space after the dot)",
                    "empty level-parameter list; omit the braces".into(),
                    "expected {} {context}, found the end of the declaration",
                    "expected {} {context}, found {}",
                    "group each data parameter separately: `(x : A) (y : A)`".into(),
                    "put each constructor on its own line under `where`".into(),
                    &format!("after the constructor name `{cname}`"),
                    &Tok::Arrow,
                    &Tok::Colon,
                    &Tok::Colon,
                    &Tok::Dot,
                    &Tok::LAngle,
                    &Tok::LBrack,
                    &Tok::LBrack,
                    &Tok::LBrack,
                    &Tok::LBrack,
                    ));
                    ));
                    ));
                    ));
                    ));
                    ));
                    ),
                    );
                    );
                    );
                    );
                    .collect();
                    .find(|t| matches!(t, Tok::Marked(..)))
                    .into_iter()
                    .map(|(phi, (x, b, u))| (phi, x, b, u))
                    .take(if group { run } else { 1 })
                    // (`(x).f` is a projection, whatever `x` means)
                    // `X.c {ℓ̄}`: a path constructor written by its sort takes its declaration's
                    // level arguments (the scope checker refuses them on a real projection)
                    bar,
                    binders.push(self.name("as a path binder")?);
                    body = Raw::Lam(
                    body = Raw::PLam(
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a),
                    Box::new(a0),
                    Box::new(a0),
                    Box::new(a1),
                    Box::new(a1),
                    Box::new(cap),
                    Box::new(cap_ty),
                    Box::new(cap_ty),
                    Box::new(phi),
                    Box::new(r),
                    Box::new(r),
                    Box::new(r),
                    Box::new(r),
                    Box::new(r),
                    Box::new(r),
                    Box::new(s),
                    Box::new(s),
                    Box::new(s),
                    Box::new(s),
                    Box::new(s),
                    Box::new(s),
                    Box::new(t),
                    Box::new(t),
                    Box::new(t),
                    Box::new(t),
                    Box::new(t),
                    Box::new(t),
                    Box::new(u),
                    Box::new(u),
                    cod = if xs.len() == 1 {
                    continue;
                    end: a.span().end,
                    end: all[w[1] - 1].1.end,
                    end: d.span().end,
                    end: parts[4].span().end,
                    end: parts[5].span().end,
                    end: self.here(),
                    end: self.prev_end(),
                    end: self.prev_end(),
                    end: t.span().end,
                    es,
                    faces,
                    fields,
                    fields,
                    first,
                    format!(
                    format!("`data {name} … : T | …` mixes the two forms of a mutual declaration: either name every sort before the parameters and give ONE type after the colon (`data A | B (ps) : T where`), or give each sort its own (`data A (ps) : T₁ | B : T₂ where`)"),
                    format!("expected `where` after `{kw} {name} … : … Type ℓ`"),
                    groups.push(self.binder_group()?);
                    if groups.len() > 1 || groups[0].0.len() != 1 {
                    if p.peek() != Some(&Tok::RAngle) {
                    if std::mem::take(&mut in_parentheses) {
                    l,
                    let (x, _) = p.name("as a tube's bound interval variable (`φ ↦ i. B`)")?;
                    let (x, _) = p.name("as a tube's bound interval variable (`φ ↦ i. t`)")?;
                    let (x, _) = self.name("as a bound dimension of `Ext (i j. A)`")?;
                    let (x, _) = xs.into_iter().next().expect("one binder");
                    let (x, b) = p.paren_binder("in a box's side `φ ↦ (i. B) u`: its tube")?;
                    let (xs, a) = groups.pop().expect("is_pi_binder held");
                    let body = self.term()?;
                    let end = body.span().end;
                    let f = f.clone();
                    let levels = if std::mem::take(&mut after_a_name) && self.level_args_follow() {
                    let mut es = Vec::new();
                    let phi = p.cof()?;
                    let phi = self.bracketed(|p| p.cof())?;
                    let start = xs[0].1.start;
                    let t = p.term()?;
                    let u = p.proj()?;
                    lines: self.lines,
                    loop {
                    loop {
                    ls,
                    ls.push(self.level()?);
                    match self.peek() {
                    no_eq: false,
                    Ok((phi, p.term()?))
                    Ok((x, b, u))
                    Ok((x, p.term()?))
                    Ok((x, t))
                    Ok(es)
                    p.expect(&Tok::Dot, "after a tube's binder (`φ ↦ i. B`)")?;
                    p.expect(&Tok::Dot, "after a tube's binder (`φ ↦ i. t`)")?;
                    p.expect(&Tok::MapsTo, "in `Sub A [φ ↦ u]`")?;
                    parts.push(self.proj()?);
                    parts.push(self.proj()?);
                    pos: 0,
                    return Err(
                    return Err(self.error_at(
                    return Err(self.error_at(
                    return Err(self.error_at(
                    return Err(self.error_at(
                    return Err(self.error_at(here, "constructor lines must share one indentation; a continuation line is indented deeper".into()));
                    return Err(self.error_at(self.here(), "λ needs at least one binder".into()));
                    return Err(self.error_at(self.here(), "⟨⟩ needs at least one binder".into()));
                    return Err(sub.error_at(
                    return Ok(Raw::LamP(
                    return self.sigma_rest((x, a), start);
                    s.start,
                    self.end,
                    self.expect(&Tok::Dot, "after `λ [φ]`")?;
                    self.expect(&Tok::RBrace, "closing the eliminator's level arguments")?;
                    self.expect(&Tok::RBrack, "closing `λ [φ]`")?;
                    self.here(),
                    self.here(),
                    self.here(),
                    self.pos += 1;
                    sides,
                    Span {
                    Span {
                    Span {
                    Span {
                    Span {
                    Span {
                    Span {
                    Span { start, end },
                    Span { start, end },
                    Span { start, end },
                    Span { start, end },
                    Span { start, end },
                    Span { start, end },
                    Span { start, end },
                    span,
                    span,
                    src: self.src,
                    stack: self.stack,
                    start,
                    start,
                    start,
                    start,
                    start,
                    start,
                    start,
                    start,
                    starts.push(k);
                    t = Raw::Proj(
                    t.describe()
                    t.describe(),
                    toks: all[w[0]..w[1]].to_vec(),
                    tubes,
                    tubes,
                    u.describe()
                    while self.eat(&Tok::Comma) {
                    x,
                    x,
                    x,
                    x,
                    x,
                    x,
                    xs,
                    xs.push(x);
                    | Tok::Bot
                    | Tok::Hole
                    | Tok::KwCof
                    | Tok::KwI
                    | Tok::KwRecord
                    | Tok::LBrace
                    | Tok::LBrack
                    | Tok::LParen
                    | Tok::Marked(..)
                    | Tok::Num(_)
                    | Tok::Star
                    | Tok::Top
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    } else {
                    },
                    },
                    },
                    },
                    },
                    },
                    },
                    };
                    };
                 of the checker, not a judgment about the input; inputs close to it may pass on \
                 one build and not another)",
                 runs with — it is nested deeper than the reader can follow (a limit of this build \
                " ({it} stands where a name is used as a term, not where one is bound, nor for a label, a level or the sort after `elim`)"
                "_".into(),
                "`Type ℓ` in argument position needs parentheses: `(Type ℓ)`".into(),
                "after a further sort's name (`| B : (δ : Δ) → Type ℓ`)",
                "deep nesting: reading this term needs more than the {} MiB of stack the checker \
                "expected a term, found the end of the declaration".into(),
                && self.peek_at(2) == Some(&Tok::Colon))
                &Tok::Colon,
                (before.iter().rev().map(|(t, _)| t))
                )
                )
                )
                )
                )
                )
                )
                ))
                ))
                ))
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
                ));
                ));
                ));
                ),
                ),
                )?;
                )?;
                )?;
                )?;
                )?;
                )?;
                )?;
                )?;
                )?;
                // (the `[` is eaten, so `bracketed` by hand: inside it an equation is a
                // (x y : A) (z : B) → C, or (x : A) × B — a named first component of a Σ
                // `record {}` is the empty tuple, the zero-field record type's element
                // `{}` is the zero-field record type (a unit type with η, core.md)
                // binders: x, or (i j : 𝕀), or (φ : 𝔽)
                // cofibration again: an `Ext` in a `let`'s type, as the elaborator's artifacts
                // have them, would else read `j = 0` as the let's `=`)
                // λ [φ]. t — over a proof of φ
                _ => return Ok(t),
                _ => unreachable!("peeked above"),
                body,
                bound,
                Box::new(a),
                Box::new(b),
                Box::new(phi),
                break;
                comps.push(("_".into(), self.cof()?));
                comps.push((x, a));
                cons.push((cname, cspan, cty));
                continue;
                end: self.end,
                end: self.here(),
                end: self.prev_end(),
                Err(self.error_at(s.start, format!("expected a term, found {}", t.describe())))
                f = applied(f, x, start);
                f = self.at_dimensions(f, start);
                false => format!("`{x}@{k}` is a marked name: it"),
                for (sort, x, s) in binders.into_iter().rev() {
                for (x, s) in binders.into_iter().rev() {
                for (xs, a) in groups.into_iter().rev() {
                for _ in 0..5 {
                for _ in 0..6 {
                format!(
                format!(
                format!("`{y}` would not be in scope after this `→`: `×` binds tighter than `→`, so this reads as a function out of the whole product; parenthesize the function type, `(a : A) × ((y : B) → C)`"),
                format!("after `sealed {name}`: a sealed constant is `sealed {name} : type`")
                format!("expected a name {context}, found the end of the declaration"),
                format!("expected a name {context}, found {}", u.describe()),
                format!("expected a universe level, found {}", t.describe()),
                format!("the number {n} is not a term (only the interval's endpoints 0 and 1 are)"),
                format!("unexpected {} after the end of the clause", t.describe()),
                if binders.is_empty() {
                if binders.is_empty() {
                if c == col {
                if let Some((t, s)) = sub.toks.get(sub.pos) {
                if level_params[..i].contains(p) {
                if line_of(here) == line_of(prev) {
                if self.eat(&Tok::LBrace) {
                if self.eat(&Tok::LBrack) {
                if self.peek() != Some(&Tok::RBrace) {
                if self.peek() != Some(&Tok::RBrace) {
                if self.peek() == Some(&Tok::Times) {
                if xs.is_empty() {
                if xs.len() != 1 {
                last_named = Some((x.clone(), s));
                let (a, b, c, d) = (Box::new(a), Box::new(b), Box::new(c), Box::new(d));
                let (a, b, c, d) = (self.proj()?, self.proj()?, self.proj()?, self.proj()?);
                let (c, at) = self.name("after `Υ` (the definition whose symbol it is)")?;
                let (cname, cspan) = sub.name("as a constructor name")?;
                let (phi, u) = self.bracketed(|p| {
                let (prev, here) = (self.toks[k - 1].1.start, self.toks[k].1.start);
                let (r, s, cap_ty) = (self.proj()?, self.proj()?, self.proj()?);
                let (r, s, cap_ty) = (self.proj()?, self.proj()?, self.proj()?);
                let (x, _) = self.name("after `elim` (the sort to eliminate)")?;
                let (x, _) = self.name("after `let`")?;
                let (x, a) = self.paren_binder("after `coe r s`")?;
                let (x, a) = self.paren_binder("after `fcoe r s`")?;
                let (x, a) = self.paren_binder("after `PathP`")?;
                let (x, a) = self.paren_binder("after `tcoe r s`")?;
                let (x, s) = xs.into_iter().next().expect("one binder");
                let (xs, a) = self.binder_group()?;
                let a = self.proj()?;
                let a = self.proj()?;
                let a = self.proj()?;
                let a = self.proj()?;
                let a = self.proj()?;
                let a = self.term()?;
                let a = self.with_no_eq(|p| p.term())?;
                let a0 = self.proj()?;
                let a0 = self.proj()?;
                let a1 = self.proj()?;
                let a1 = self.proj()?;
                let before = &self.toks[..at.unwrap_or(0)];
                let c = col_of(here);
                let cap = self.proj()?;
                let cty = sub.term()?;
                let end = a1.span().end;
                let end = a1.span().end;
                let end = at.end;
                let end = body.span().end;
                let end = body.span().end;
                let end = cap.span().end;
                let end = cod.span().end;
                let end = self.prev_end();
                let end = t.span().end;
                let end = t.span().end;
                let end = t.span().end;
                let end = t.span().end;
                let end = t.span().end;
                let end = u.span().end;
                let es = self.bracketed(|p| {
                let faces = self.bracketed(|p| p.faces_inner(|p| p.term()))?;
                let group = matches!(before.iter().rev().nth(run), Some((Tok::LParen, _)));
                let l = self.level()?;
                let l = self.level_atom()?;
                let mut binders = Vec::new();
                let mut binders: Vec<(BinderSort, String, Span)> = Vec::new();
                let mut body = self.term()?;
                let mut body = self.term()?;
                let mut cod = self.term()?;
                let mut fields = Vec::new();
                let mut fields = Vec::new();
                let mut groups: Vec<(Vec<(String, Span)>, Raw)> = Vec::new();
                let mut ls = Vec::new();
                let mut parts = Vec::with_capacity(5);
                let mut parts = Vec::with_capacity(6);
                let mut sub = Parser {
                let mut xs = Vec::new();
                let name = |t: &&(Tok, Span)| matches!(t.0, Tok::Ident(_) | Tok::Marked(..));
                let r = self.proj()?;
                let r = self.proj()?;
                let r = self.proj()?;
                let r = self.proj()?;
                let run = before.iter().rev().take_while(name).count();
                let s = self.proj()?;
                let s = self.proj()?;
                let s = self.proj()?;
                let s = self.proj()?;
                let sides = self.faces(|p| {
                let sides = sides
                let span = Span {
                let span = Span {
                let span = Span {
                let span = Span {
                let span = Span {
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.proj()?;
                let t = self.term()?;
                let tubes = self.faces(|p| {
                let tubes = self.faces(|p| {
                let tubes = tubes.into_iter().map(|(phi, (x, t))| (phi, x, t)).collect();
                let tubes = tubes.into_iter().map(|(phi, (x, t))| (phi, x, t)).collect();
                let u = self.term()?;
                let x = self.proj();
                level_params,
                level_params,
                level_params.push(self.name("as a level parameter")?.0);
                loop {
                name,
                name,
                name,
                name,
                name_span,
                name_span,
                name_span,
                None => {
                Ok(body)
                Ok(body)
                Ok(cod)
                Ok(l)
                Ok(Raw::Elim(
                Ok(Raw::Let(
                Ok(Raw::Rec(
                Ok(Raw::RecTy(
                params.push((x, a));
                Raw::Box(
                Raw::Cap(
                Raw::Coe(
                Raw::FCoe(
                Raw::HCom(
                Raw::InS(Box::new(t), Span { start, end })
                Raw::OutS(
                Raw::Paren(Box::new(head), Span { start, end })
                Raw::TCoe(
                Raw::The(Box::new(a), Box::new(t), Span { start, end })
                Raw::V(a, b, c, d, span)
                Raw::VIn(parts, span)
                Raw::VProj(parts, span)
                return Err(self.error_at(
                return Err(self.error_at(
                return Err(self.error_at(
                return Err(self.error_at(
                return Err(self.error_at(
                return Err(self.error_at(
                return Err(self.error_at(
                return Ok(Raw::CofSym(c, at, Span { start, end }));
                return Ok(Raw::Ext(
                return Ok(Raw::PathP(
                return Ok(Raw::PathP(
                return Ok(Raw::SubTy(
                return Ok(Raw::Type(
                s.start,
                s.start,
                s.start,
                s.start,
                s.start,
                s.start,
                s.start,
                self.end,
                self.end,
                self.end,
                self.expect(
                self.expect(
                self.expect(
                self.expect(
                self.expect(
                self.expect(
                self.expect(
                self.expect(
                self.expect(&Tok::Eq, "in `let x : A = t in u`")?;
                self.expect(&Tok::KwIn, "in `let x : A = t in u`")?;
                self.expect(&Tok::LBrace, "after `record`")?;
                self.expect(&Tok::LBrack, "after `Sub A`: the boundary `[φ ↦ u]`")?;
                self.expect(&Tok::LParen, "after `Ext`: `(i j. A)`")?;
                self.expect(&Tok::RAngle, "closing the index tuple of `tcoe`")?;
                self.expect(&Tok::RAngle, "closing the path binders `⟨i⟩`")?;
                self.expect(&Tok::RBrace, "closing a record literal")?;
                self.expect(&Tok::RBrace, "closing a record type")?;
                self.expect(&Tok::RBrack, "closing `Sub A [φ ↦ u]`")?;
                self.expect(&Tok::RParen, "closing `Ext (i j. A)`")?;
                self.expect(&Tok::RParen, "closing a parenthesized level")?;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.stack.bytes() >> 20
                Some((t, s)) => {
                Some((Tok::Lit(it), span)) => Raw::Lit(it, span),
                Some((Tok::Num(n), _)) => l = RawLevel::Plus(Box::new(l), n),
                Some(Tok::Proj(f)) => {
                Span {
                Span {
                Span { start, end },
                span: Span {
                start,
                start,
                start,
                sub.expect(
                Tok::Ident(_)
                true => "it".to_string(),
                ty,
                ty,
                Vec::new(),
                while !self.eat(&Tok::Dot) {
                while let Some(Tok::Ident(_)) = self.peek() {
                while self.is_pi_binder() {
                xs.push(self.name("as a parameter")?.0);
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if c < col {
                })?;
                })?;
                })?;
                })?;
                })?;
                },
                },
                },
                };
                };
                };
                };
                };
                };
            && !(matches!(self.peek_at(1), Some(Tok::Ident(_) | Tok::Num(_)))
            && self.peek() == Some(&Tok::Arrow)
            && self.peek_at(1) != Some(&Tok::RBrace)
            && w == "data"
            &format!("after the parameters of `{kw} {name}`"),
            &format!("{context}: a binder is written `(i. A)`"),
            &format!("{context}: a binder is written `(i. A)`"),
            &Tok::Colon,
            &Tok::Dot,
            &Tok::LParen,
            (_, true) => format!("after `axiom {name}`: an axiom is `axiom {name} : type`"),
            (true, _) => {
            )
            ))
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            ));
            ));
            ));
            ));
            ),
            );
            )?;
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .get(self.pos.wrapping_sub(1))
            .iter()
            .iter()
            .join(" | ");
            .join(" | ");
            .map(|(n, _)| n.as_str())
            .map(|(n, _)| n.as_str())
            .map_or(self.end, |(_, s)| s.end)
            // (`faces` takes an empty list, for `[ ]`; after a bar a face must stand)
            // (most messages at the token have just said "found marked name `x@k`")
            // (no term begins here, and `atom` says so)
            // (the name right before the `:`; any name of the run that ends there if a `(` opens it, a group)
            // [ φ ] — the proof type — or [ φ ↦ t | … ] — a partial element by cases
            // `the A t` may head an application: `the (A → B) f x` applies the ascribed f to x
            // `Type ℓ` is never a function, so it ends the application
            // `Υ c` is never a function either
            // box r s A [φ ↦ (i. B) u | …] a   |   cap r s A [φ ↦ i. B | …] t
            // coe r s (i. A) t
            // Ext (i j. A) [φ ↦ u | …] — the binders scope over A and over the faces
            // fcoe r s (z. X ps ē) t — like coe
            // hcom r s A [φ ↦ i. t | …] b
            // out_s t. Nothing is written after t.
            // PathP (i. A) a₀ a₁   |   Path A a₀ a₁
            // Sub A [φ ↦ u]
            // tcoe r s (z. X ps) ⟨e₁, …, eₙ⟩ t
            // the universe (docs/kernel/universe.md): V r A B e | vin r A B e u v | vproj r A B e t
            // ⟨i j⟩ t — path abstraction
            _ => format!("after `{name}`: a declaration is `{name} : type` or `{name} = term`"),
            _ => None,
            _ => self.atom()?,
            _ => {
            a = Raw::CofAnd(Box::new(a), Box::new(b), Span { start, end });
            a = Raw::CofOr(Box::new(a), Box::new(b), Span { start, end });
            comps,
            comps.extend(self.faces(|p| p.term())?);
            cons,
            definition: None,
            definition: None,
            dims.push(self.atom()?);
            end,
            false
            false => head,
            for (i, p) in level_params.iter().enumerate() {
            for k in self.pos + 1..self.toks.len() {
            for w in starts.windows(2) {
            if bounded {
            if let Some(x) = xs.pop() {
            if level_params.is_empty() {
            if line_of(first) == line_of(start) {
            if self.eat(&Tok::Bar) {
            if self.is_pi_binder() {
            if self.peek() == Some(&Tok::RBrack) {
            if self.starts_atom() {
            if shared_form {
            if xs.len() > 1 {
            k += 1;
            kind: FrontErrorKind::Parse,
            kind: FrontErrorKind::ResourceLimit,
            l = RawLevel::Max(Box::new(l), Box::new(r));
            last_named = None;
            let (name, name_span) = self.name("after `symbol`")?;
            let a = self.term()?;
            let all = std::mem::take(&mut self.toks);
            let b = self.app()?;
            let b = self.app()?;
            let b = self.app()?;
            let b = self.conj_rest(b, start_of_b)?;
            let b = self.eqn_rest(b, start_of_b)?;
            let b = self.term()?;
            let bar = self.here();
            let body = self.term()?;
            let bound = bounded.then(|| self.term()).transpose()?;
            let bounded = matches!(self.peek(), Some(Tok::Ident(w)) if w == "≤");
            let col = col_of(first);
            let col_of = |off: usize| lines.line_col(off).1;
            let end = b.span().end;
            let end = b.span().end;
            let end = b.span().end;
            let end = b.span().end;
            let first = self.toks[self.pos].1.start;
            let it = match message.contains("marked name") {
            let line_of = |off: usize| lines.line(off);
            let lines = self.lines;
            let mut starts = vec![self.pos];
            let mut xs = Vec::new();
            let phi = self.cof()?;
            let r = self.level()?;
            let start_of_b = self.here();
            let start_of_b = self.here();
            let t = body(self)?;
            level_params,
            level_params,
            limit: None,
            limit: Some(antt_terms::store::Resource::Stack),
            lines,
            ls.push(self.level()?);
            match self.next() {
            match self.peek() {
            message += &format!(
            message,
            message: format!(
            name,
            names,
            names.push(self.name("after `|` (another sort of the same declaration)")?);
            names.push(self.name("after `|` (another sort of the same declaration)")?);
            no_eq: false,
            None => Err(self.error_at(
            None => Err(self.error_at(
            None => Err(self.error_at(
            None => Err(self.error_at(self.end, "expected a universe level".into())),
            None => {
            Ok(a)
            Ok(Raw::Pi(
            out.push((phi, t));
            params,
            pos: 0,
            pos: Some(self.lines.line_col(off)),
            pos: Some(self.lines.line_col(off)),
            return Err(p.error_at(
            return Err(self.error_at(
            return Err(self.too_deep(self.here()));
            return Err(self.too_deep(start));
            return Err(self.too_deep(start));
            return Err(self.too_deep(start));
            return false;
            return Ok((n.to_string(), s));
            return Ok(Clause::Axiom {
            return Ok(Clause::Def {
            return Ok(Clause::Sealed {
            return Ok(Clause::Symbol {
            return Ok(out);
            return Ok(out);
            return Ok(Raw::CofEq(Box::new(a), Box::new(b), Span { start, end }));
            return Ok(Raw::PrfTy(
            return Ok(Raw::Sys(
            return Ok(Raw::Var(x, past, s));
            return self.app_of_a_keyword(start);
            return self.atom_with_no_parenthesis(start);
            return self.data_clause(start, "data").map(Clause::Data);
            return self.data_clause(start, "record").map(Clause::Record);
            return self.sigma_rest(("_".into(), a), start);
            return self.term_that_binds(start);
            self.expect(
            self.expect(&Tok::Colon, "in a parameter binder `(x : A)`")?;
            self.expect(&Tok::MapsTo, "after a face's cofibration (`φ ↦ …`)")?;
            self.expect(&Tok::RBrace, "closing the level parameters")?;
            self.expect(&Tok::RBrack, "closing a system `[ … ]`")?;
            self.expect(&Tok::RBrack, "closing a system `[ … ]`")?;
            self.expect(&Tok::RParen, "closing a parameter binder")?;
            self.peek(),
            self.pos += 1;
            self.pos += 1;
            self.pos += 1;
            self.pos += 1;
            self.pos += 1;
            self.pos += 1;
            self.pos += 1; // (
            self.pos = self.toks.len();
            self.toks = all;
            self.toks.get(self.pos.wrapping_sub(1)),
            Some(
            Some((t, s)) => Err(self.error_at(
            Some((t, s)) => {
            Some((t, s)) => {
            Some((Tok::Bot, s)) => Ok(Raw::CofBot(s)),
            Some((Tok::Hole, s)) => Ok(Raw::Hole(s)),
            Some((Tok::Ident(x), s)) => Ok((x, s)),
            Some((Tok::Ident(x), s)) => Ok(RawLevel::Var(x, s)),
            Some((Tok::Ident(x), s)) => self.named(x, 0, s),
            Some((Tok::KwCof, s)) => Ok(Raw::CofTy(s)),
            Some((Tok::KwI, s)) => Ok(Raw::I(s)),
            Some((Tok::KwRecord, _)) => {
            Some((Tok::KwType, s)) => Err(self.error_at(
            Some((Tok::LBrace, _)) => {
            Some((Tok::LBrack, _)) => self.bracketed(|p| p.bracket_atom(start)),
            Some((Tok::LParen, _)) => {
            Some((Tok::Marked(x, k), s)) => self.named(x, k, s),
            Some((Tok::Num(0), s)) => Ok(Raw::I0(s)),
            Some((Tok::Num(1), s)) => Ok(Raw::I1(s)),
            Some((Tok::Num(n), _)) => Ok(RawLevel::Num(n)),
            Some((Tok::Num(n), s)) => Err(self.error_at(
            Some((Tok::Reserved(w), _)) if w == "elim" => {
            Some((Tok::Reserved(w), _)) if w == "where" => {}
            Some((Tok::RParen, _))
            Some((Tok::Star, s)) => Ok(Raw::Star(s)),
            Some((Tok::Top, s)) => Ok(Raw::CofTop(s)),
            Some((u, s)) => Err(self.error_at(
            Some((u, s)) => Err(self.error_at(
            Some((u, s)) if &u == t => Ok(s),
            Some(here @ Tok::Marked(..)) => Some(here),
            Some(Tok::Colon) => {
            Some(Tok::KwBox) => {
            Some(Tok::KwCap) => {
            Some(Tok::KwCoe) => {
            Some(Tok::KwExt) => {
            Some(Tok::KwFCoe) => {
            Some(Tok::KwHCom) => {
            Some(Tok::KwInS) => {
            Some(Tok::KwLet) => {
            Some(Tok::KwOutS) => {
            Some(Tok::KwPath) => {
            Some(Tok::KwPathP) => {
            Some(Tok::KwSub) => {
            Some(Tok::KwSym) => {
            Some(Tok::KwTCoe) => {
            Some(Tok::KwThe) => {
            Some(Tok::KwType) => {
            Some(Tok::KwV) => {
            Some(Tok::KwVIn) => {
            Some(Tok::KwVProj) => {
            Some(Tok::Lambda) => {
            Some(Tok::LAngle) => {
            Some(Tok::Lit(..)) => match self.next() {
            Some(Tok::LParen | Tok::KwRecord) => tok(at.map(|k| k + 1)),
            sort_tys,
            sort_tys.push(self.term()?);
            Span {
            span: Some((off, off + 1)),
            span: Some((off, off + 1)),
            span: Span {
            span: Span {
            src,
            stack,
            starts.push(self.toks.len());
            toks,
            true
            true => {
            ty,
            while let Some(Tok::Ident(_)) = self.peek() {
            while let Some(Tok::Ident(_)) = self.peek() {
            xs.push(self.name("as a binder")?);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if self.eat(&Tok::At) {
            } else {
            } else {
            });
            });
            });
            });
            },
            },
            },
            },
            };
        &mut self,
        &mut self,
        ) || matches!(self.peek(), Some(Tok::Reserved(w)) if w == "elim")
        ))
        );
        )?;
        )?;
        )?;
        // (level arguments stand after the one label that follows a name, `X.c {ℓ̄}`. Elsewhere a `{` begins an argument, a record type)
        // (parentheses end an application: in `(c t) u` the constructor `c` has the one field)
        // `(a : A) × (y : B) → C` reads as a function OUT OF THE PAIR whose last component
        // `data A (ps) : T₁ | B : T₂ where`, further sorts each with their own declared type (the
        // `record Name … where` — a declared (nominal) record; `record {…}` is the literal and
        // a marked name at the fault or beside it is likely what went wrong: say what it is
        // a parenthesized level nests level → level_atom → level
        // cannot start a clause
        // component is a function), and `y` would silently bind nothing. Refuse it.
        // constructors: split the remaining tokens at line starts with the first one's column
        // happens to be named — almost certainly not what was meant (a pair whose second
        // in a universe (`split_sort_type`) and says so if it is not. Then, in the per-sort form
        // parameters: (x y : A) groups until ':'
        // probed here too: `[ φ ]` nests atom → cof → atom without passing `term`
        // shared form `data A | B (ps) : T where` named them all before the parameters).
        // the declared type: any term here; `data.rs` requires it to be an index telescope ending
        end: usize,
        f
        FrontError {
        FrontError {
        if !sealed && !axiom && self.eat(&Tok::Eq) {
        if !self.eat(&Tok::LParen) {
        if !self.level_args_follow() {
        if !self.no_eq && self.eat(&Tok::Eq) {
        if !self.starts_atom() {
        if axiom {
        if binds || self.is_pi_binder() {
        if let Some((t, s)) = p.toks.get(p.pos) {
        if let Some((Tok::Num(n), s)) = self.toks.get(self.pos).cloned() {
        if let Some((y, s)) = last_named
        if let Some(Tok::Marked(x, k)) = bound {
        if let Some(Tok::Reserved(w)) = self.peek()
        if sealed {
        if self.eat(&Tok::Arrow) {
        if self.eat(&Tok::Bar) {
        if self.eat(&Tok::KwSymbol) {
        if self.eat(&Tok::LBrace) {
        if self.eat(&Tok::Max) {
        if self.eat(&Tok::Plus) {
        if self.eat(&Tok::RBrack) {
        if self.eat(&Tok::RBrack) {
        if self.eat(&Tok::RBrack) {
        if self.peek() != Some(&Tok::LParen) {
        if self.peek() == Some(&Tok::KwRecord) && matches!(self.peek_at(1), Some(Tok::Ident(_))) {
        if self.peek() == Some(&Tok::Times) {
        if self.peek() == Some(t) {
        if self.pos < self.toks.len() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if self.stack.exhausted() {
        if t.is_some() {
        k > 1 && self.peek_at(k) == Some(&Tok::Colon)
        let (ls, start) = (self.level_args()?, s.start);
        let (name, name_span) = self.name("starting a declaration")?;
        let (x, _) = self.name(&format!("as the bound interval variable {context}"))?;
        let a = self.app();
        let a = self.app()?;
        let a = self.bracketed(|p| p.term())?;
        let a = self.cof_rest(a?, start)?;
        let at = self.toks.iter().position(|(_, s)| s.start == off);
        let axiom = !sealed && self.eat(&Tok::KwAxiom);
        let binds = matches!(self.peek(), Some(Tok::Lambda | Tok::LAngle | Tok::KwLet));
        let bound = match tok(at) {
        let c = p.parse_clause()?;
        let closes = matches!(
        let e = e?;
        let end = comps.last().expect("at least two").1.span().end;
        let end = self.prev_end();
        let end = self.prev_end();
        let f = match self.peek() {
        let first = self.term()?;
        let forms = match (sealed, axiom) {
        let head = self.head(start);
        let head = self.proj()?;
        let in_parentheses = self.peek() == Some(&Tok::LParen);
        let level_params = self.level_params(start)?;
        let level_params = self.level_params(start)?;
        let mut a = self.conj_rest(a, start)?;
        let mut a = self.eqn_rest(a, start)?;
        let mut after_a_name = !in_parentheses && matches!(t, Raw::Var(..));
        let mut comps = vec![(phi, first)];
        let mut comps = vec![first];
        let mut cons = Vec::new();
        let mut dims = vec![self.atom()?];
        let mut k = 1;
        let mut l = self.level_atom()?;
        let mut last_named = None;
        let mut level_params = Vec::new();
        let mut ls = vec![self.level()?];
        let mut names = vec![self.name(&format!("after `{kw}`"))?];
        let mut out = Vec::new();
        let mut p = Parser {
        let mut params: Vec<(String, Raw)> = Vec::new();
        let mut sort_tys = vec![self.term()?];
        let mut t = t?;
        let mut xs = Vec::new();
        let name = names
        let name = names
        let opens = self.peek() == Some(&Tok::LParen);
        let phi = self.cof()?;
        let r = f(self);
        let r = f(self);
        let saved = std::mem::replace(&mut self.no_eq, false);
        let saved = std::mem::replace(&mut self.no_eq, true);
        let sealed = self.eat(&Tok::KwSealed);
        let shared_form = names.len() > 1;
        let sigma = Raw::Sigma(comps, Span { start, end });
        let start = self.here();
        let start = self.here();
        let start = self.here();
        let start = self.here();
        let start = self.here();
        let start = self.here();
        let t = self.atom();
        let t = self.bracketed(|p| p.term());
        let t = self.term()?;
        let t = self.toks.get(self.pos).cloned();
        let t = t?;
        let tok = |k: Option<usize>| Some(&self.toks.get(k?)?.0);
        let toks = lex(src, start, end)?;
        let ty = self.term()?;
        lines: &'s LineMap<'s>,
        loop {
        loop {
        match self.next() {
        match self.next() {
        match self.next() {
        match self.next() {
        match self.next() {
        match self.peek() {
        matches!(
        mut body: impl FnMut(&mut Self) -> PResult<T>,
        mut in_parentheses: bool,
        Ok((x, t))
        Ok((xs, a))
        Ok(a)
        Ok(a)
        Ok(a)
        Ok(c)
        Ok(Clause::Sig {
        Ok(DataClause {
        Ok(l)
        Ok(level_params)
        Ok(ls)
        Ok(match opens && closes && self.starts_atom() {
        Ok(Raw::ExtApp(Box::new(e), dims, Span { start, end }))
        Ok(Raw::Inst(x, past, ls, Span { start, end }))
        Ok(Raw::Sys(
        Ok(t)
        r
        r
        self.app_rest(head, start)
        self.app_rest(Ok(f), start)
        self.arrow_rest(a, start)
        self.arrow_rest(sigma, start)
        self.bracketed(|p| p.faces_inner(body))
        self.cof_rest(a, start)
        self.expect(
        self.expect(
        self.expect(
        self.expect(&Tok::Colon, "in a binder `(x : A)`")?;
        self.expect(&Tok::Colon, &forms)?;
        self.expect(&Tok::MapsTo, "in `[φ]` or `[φ ↦ t | …]`")?;
        self.expect(&Tok::RBrace, "closing the level arguments")?;
        self.expect(&Tok::RParen, "closing a binder `(x : A)`")?;
        self.expect(&Tok::RParen, "closing a parenthesis")?;
        self.expect(&Tok::RParen, &format!("closing the binder {context}"))?;
        self.name("as a record field")
        self.no_eq = saved;
        self.no_eq = saved;
        self.parenthesis_closed(t)
        self.peek() == Some(&Tok::LBrace)
        self.pos += 1;
        self.pos += 1; // (
        self.proj_rest(t, in_parentheses, start)
        self.term_rest(a, start)
        self.toks
        self.toks.get(self.pos + k).map(|(t, _)| t)
        self.toks.get(self.pos).map(|(t, _)| t)
        self.toks.get(self.pos).map_or(self.end, |(_, s)| s.start)
        src: &'s str,
        stack: StackBudget,
        start: usize,
        start: usize,
        t
        t: PResult<Raw>,
        while f.is_ok() {
        while kw == "data" && matches!(self.peek(), Some(Tok::Bar)) {
        while kw == "data" && self.eat(&Tok::Bar) {
        while let Some(Tok::Ident(_)) = self.peek() {
        while let Some(Tok::Ident(_)) = self.peek_at(k) {
        while self.eat(&Tok::And) {
        while self.eat(&Tok::Comma) {
        while self.eat(&Tok::Or) {
        while self.eat(&Tok::Times) {
        while self.is_pi_binder() {
        while self.starts_atom() {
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
        } else {
        } else {
        } else {
        })
        })
        })
        };
        };
        };
        };
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> PResult<Clause> {
    ) -> PResult<Raw> {
    ) -> PResult<Vec<(Raw, T)>> {
    /// `( x y : A )` — one parenthesized binder group (the caller checked [`Parser::is_pi_binder`]).
    /// `(i. t)` — a term under one interval binder (a `coe` line, a `PathP` line).
    /// `0 … n-1` (`docs/surface-syntax.md` §1.5), a parenthesized `(B × C)`
    /// `[ φ₁ ↦ body₁ | φ₂ ↦ body₂ | … ]` after the `[`; `body` parses one component's right side.
    /// `app_rest`, `proj` and `atom` on the stack at each level. To keep their frames small, what follows the
    /// `data X {ᾱ} (p : A) … : Δ → Type ℓ where` then constructors `c : T`, each starting a line at
    /// `e @ r …`, after the `@`. It binds looser than application, as in cubical Agda's `p x i`. Every atom after `@` is
    /// `let`'s type: the `=` that ends the type can only stand at the type's own bracket depth.
    /// `stack` field). Cold: the probe's hot path is one compare in the caller.
    /// `{ℓ, …}`, the `{` having been seen to follow ([`Parser::level_args_follow`]).
    /// `φ ∨ ψ` over `φ ∧ ψ` over `r = s` over application. An equation is only read where a
    /// a dimension, and nothing is written after them.
    /// A name in a term's place, with its mark: alone, or with level arguments.
    /// A record field name: an identifier, or a numeral (the elaborator's anonymous Σ-types are
    /// A term that begins with `λ`, `⟨`, `let` or a binder `(x : A)`.
    /// abort the process (`antt_terms::stack`; a 1 GiB thread reads about a million
    /// After `[`: `[]`, `[ φ ]` or `[ φ ↦ t | … ]` (the bracket was consumed; `start` is its offset).
    /// After a term `a` that may be an arrow's domain: `a → B`, or just `a`.
    /// After the application `a` that begins a `cof`.
    /// After the application `a` that begins a `conj`.
    /// After the application `a` that begins a term. A nest of applications, `f (g (h …))`, has `term`, `app`,
    /// After the application `a` that begins an `eqn`.
    /// An application that begins with a keyword.
    /// any bracket inside switches them back on ([`Parser::bracketed`]).
    /// At `(`: is this `( name+ : ` — a Π binder or a named `×` component — rather than a
    /// calling thread (the session's), against which the descent is probed.
    /// cofibration can stand — at this level — so a definition's or a `let`'s `=` is never taken
    /// component a nested one. A following `→` takes the whole product as its domain.
    /// deeper than the stack can follow, where an unprobed descent would overflow the stack and
    /// descent is out of line and takes the descent's `PResult` as it is.
    /// End of this block, for "unexpected end" positions.
    /// for one: `let` parses its type with equations switched off ([`Parser::with_no_eq`]), and
    /// Inside `let x : A = …`'s type: `=` ends the type rather than forming an equation.
    /// Inside any bracket — `( )`, `[ ]`, `⟨ ⟩` — an equation is a cofibration again even within a
    /// is `LineMap::new(src)`, shared by every clause of the text; `stack` is the budget of the
    /// later component `(b : B)` (naming its field for the components after it) or a plain
    /// nested parentheses). `StackBudget::UNLIMITED` probes nothing.
    /// nesting, so `term`, `atom` and `level` — between them on every cycle of the grammar —
    /// nor by `}` (`{}` is the zero-field record type; level arguments are at least one).
    /// offsets are absolute, and positioning them by counting from the start of the text per
    /// one common indentation; deeper-indented lines continue the constructor above. The declared
    /// parenthesized term?
    /// Parse the clause (signature or defining equation) occupying `src[start..end]`; `lines`
    /// probe it and refuse, with a located [`FrontErrorKind::ResourceLimit`] error, a term nested
    /// query made reading a file quadratic in its size.
    /// records with fields `0`, `1`, …; `t.0` projects them).
    /// term. `×` binds tighter than `→` and is flat: the chain is ONE record type with fields
    /// The arguments after the head `f`.
    /// The budget of the thread this parser runs on. The descent is as deep as the term's
    /// The head of an application that begins with an atom.
    /// The level parameters `{α β …}` after the name of the declaration that starts at `start`, if
    /// The line starts of the whole of `src`, built once by the caller for all its blocks: token
    /// The projections after the atom `t`.
    /// The refusal of a term nested deeper than the thread's stack can follow, at `off` (see the
    /// The rest of a `×` type after its first component, at a `×`: `first × c₂ × … × cₙ`, each
    /// they are written. A declaration without any has one spelling, so empty braces are refused.
    /// type is parsed as a term; `data.rs` splits it into the index telescope and the universe.
    /// Whether level arguments `{ℓ, …}` follow: a `{` not followed by `name :` (a record type)
    end: usize,
    fn app(&mut self) -> PResult<Raw> {
    fn app_of_a_keyword(&mut self, start: usize) -> PResult<Raw> {
    fn app_rest(&mut self, mut f: PResult<Raw>, start: usize) -> PResult<Raw> {
    fn arrow_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
    fn at_dimensions(&mut self, e: PResult<Raw>, start: usize) -> PResult<Raw> {
    fn atom(&mut self) -> PResult<Raw> {
    fn atom_with_no_parenthesis(&mut self, start: usize) -> PResult<Raw> {
    fn binder_group(&mut self) -> PResult<(Vec<(String, Span)>, Raw)> {
    fn bracket_atom(&mut self, start: usize) -> PResult<Raw> {
    fn bracketed<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
    fn cof(&mut self) -> PResult<Raw> {
    fn cof_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
    fn conj_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
    fn data_clause(&mut self, start: usize, kw: &str) -> PResult<DataClause> {
    fn eat(&mut self, t: &Tok) -> bool {
    fn eqn_rest(&mut self, a: Raw, start: usize) -> PResult<Raw> {
    fn error_at(&self, off: usize, mut message: String) -> FrontError {
    fn expect(&mut self, t: &Tok, context: &str) -> PResult<Span> {
    fn faces<T>(&mut self, body: impl FnMut(&mut Self) -> PResult<T>) -> PResult<Vec<(Raw, T)>> {
    fn faces_inner<T>(
    fn field_name(&mut self) -> PResult<(String, Span)> {
    fn head(&mut self, start: usize) -> PResult<Raw> {
    fn here(&self) -> usize {
    fn is_pi_binder(&self) -> bool {
    fn level(&mut self) -> PResult<RawLevel> {
    fn level_args(&mut self) -> PResult<Vec<RawLevel>> {
    fn level_args_follow(&self) -> bool {
    fn level_atom(&mut self) -> PResult<RawLevel> {
    fn level_params(&mut self, start: usize) -> PResult<Vec<String>> {
    fn name(&mut self, context: &str) -> PResult<(String, Span)> {
    fn named(&mut self, x: String, past: u32, s: Span) -> PResult<Raw> {
    fn next(&mut self) -> Option<(Tok, Span)> {
    fn paren_binder(&mut self, context: &str) -> PResult<(String, Raw)> {
    fn parenthesis_closed(&mut self, t: PResult<Raw>) -> PResult<Raw> {
    fn parse_clause(&mut self) -> PResult<Clause> {
    fn peek(&self) -> Option<&Tok> {
    fn peek_at(&self, k: usize) -> Option<&Tok> {
    fn prev_end(&self) -> usize {
    fn proj(&mut self) -> PResult<Raw> {
    fn proj_rest(
    fn sigma_rest(&mut self, first: (String, Raw), start: usize) -> PResult<Raw> {
    fn starts_atom(&self) -> bool {
    fn term(&mut self) -> PResult<Raw> {
    fn term_rest(&mut self, a: PResult<Raw>, start: usize) -> PResult<Raw> {
    fn term_that_binds(&mut self, start: usize) -> PResult<Raw> {
    fn too_deep(&self, off: usize) -> FrontError {
    fn with_no_eq<T>(&mut self, f: impl FnOnce(&mut Self) -> PResult<T>) -> PResult<T> {
    let (f, x) = (f?, x?);
    let end = x.span().end;
    lines: &'s LineMap<'s>,
    no_eq: bool,
    Ok(Raw::App(Box::new(f), Box::new(x), Span { start, end }))
    pos: usize,
    pub fn clause(
    src: &'s str,
    stack: StackBudget,
    toks: Vec<(Tok, Span)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!                                                        eqn ::= app ['=' app]   (not inside a let's type)
//!                                                      -- (an index telescope, then the universe)
//!                                                      -- the declared type is  pibind* '→' 'Type' latom
//!                                                    comp   ::= '(' name ':' term ')' | cof
//!                (⏎ name ':' term)*                     -- constructors, one per line, one indentation;
//!            | 'box' proj proj '[' [cof '↦' '(' name '.' term ')' proj ('|' …)*] ']' proj
//!            | 'cap' proj proj '[' faces ']' proj) proj*
//!            | 'in_s' proj | 'out_s' proj
//!            | 'V' proj proj proj proj | 'vin' proj proj proj proj | 'vproj' proj proj proj
//!          | 'data' name ('|' name)* ['{' name+ '}'] ('(' name ':' term ')')* ':' term 'where'
//!          | 'Ext' '(' name+ '.' term ')' '[' faces ']'        (the binders scope over the faces too)
//!          | 'let' name ':' term '=' term 'in' term
//!          | 'PathP' '(' name '.' term ')' proj proj | 'Path' proj proj proj | 'Sub' proj '[' cof '↦' term ']'
//!          | 'record' '{' [name '=' term (';' name '=' term)*] '}'
//!          | '{' [name ':' term (';' name ':' term)*] '}'
//!          | 'λ' '[' cof ']' '.' term                    | '⟨' name+ '⟩' term
//!          | '𝕀' | '0' | '1' | '𝔽' | '⊤' | '⊥' | '*' | '[' cof ']' | '[' (cof '↦' term) ('|' cof '↦' term)* ']' | '[' ']'
//!          | ('coe' proj proj '(' name '.' term ')' proj | 'hcom' proj proj proj '[' faces ']' proj
//!          | app
//!          | app '@' atom+                                   (extension application; looser than application)
//!          | app '→' term
//!          | cof '→' term | cof                          cof ::= conj ('∨' conj)*  conj ::= eqn ('∧' eqn)*
//!          | name '=' term                           -- its defining equation (the next block)
//!          | pibind+ '→' term                        pibind ::= '(' name+ ':' term ')'
//!          | sigma ['→' term]                        sigma  ::= comp ('×' comp)+
//! ```
//! ```text
//! `{` after a name begins level arguments unless the next two tokens are `name :` (a record type
//! app    ::= ('the' proj proj | proj) proj* | 'Type' latom     (left-associative application)
//! atom   ::= name | name '{' level (',' level)* '}' | '?' | '(' term ')' | 'elim' name ['{' levels '}']
//! being passed as an argument), which two tokens of lookahead decide.
//! clause ::= name ['{' name+ '}'] ':' term          -- a type signature (one layout block)
//! level  ::= latom ('+' n)? ('⊔' level)?                      latom ::= n | name | '(' level ')'
//! Parentheses leave a node in the tree at two places, where what is read goes by them ([`Raw::Paren`]): before a projection's dot, and round the head of an application.
//! proj   ::= atom ('.f')*
//! Recursive-descent parser for one declaration block, producing [`crate::ast`].
//! term   ::= 'λ' binder+ '.' term                      binder ::= name | '(' name+ ':' ('𝕀'|'𝔽') ')'
/// `f x`, where `f` begins at `start`.
fn applied(f: PResult<Raw>, x: PResult<Raw>, start: usize) -> PResult<Raw> {
impl<'s> Parser<'s> {
pub struct Parser<'s> {
type PResult<T> = Result<T, FrontError>;
use antt_terms::StackBudget;
use crate::ast::{BinderSort, Clause, DataClause, Raw, RawLevel, Span};
use crate::lexer::{LineMap, Tok, lex};
use crate::{FrontError, FrontErrorKind};
}
}
}
