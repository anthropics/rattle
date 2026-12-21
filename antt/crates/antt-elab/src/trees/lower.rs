









































































                            self.bind(x, false);
                        "a pattern's unwritten instance field has no number",
                        "a pattern's unwritten instance field has no number",
                        (a::PatHead::Rest, [a::ArgPat::Explicit(p)]) => s.pat(p, false)?,
                        (con, pats) => s.con_pat(con, case.con_span, pats)?,
                        .map(|(at, row)| (place(at), row.map(item))),
                        a::Coercion::Coe => Coercion::Coe,
                        a::Coercion::Formal => Coercion::Formal,
                        a::Coercion::Total => Coercion::Total,
                        for x in group.iter().filter_map(a::LamBinder::bound) {
                        LamBinder::Pattern(self.tuple_pats(labels.as_ref(), parts)?, Some(ty))
                        LamBinder::Pattern(self.tuple_pats(Some(labels), ps)?, None)
                        LamBinder::Typed(self.bound_since(from), ty)
                        LamBinder::Var(self.bind(*x, false))
                        let (ty, from) = (self.tm(*ty)?, self.scope.len());
                        let l = l.as_ref().map(a::Level::of_the_kernels);
                        let ty = self.tm(*ty)?;
                        more = Marks::ARGUMENTS;
                        name: self.label(*name),
                        return defines.or(names.first().map(|it| it.name));
                        return Some(*name);
                        self.arg_label(*field),
                        self.bind(*name, field.instance),
                        self.var_pat(*x, false)
                        these.push(l.map(|l| self.level(&l)).transpose()?);
                        ty,
                        ty: its, repeats, ..
                        }
                    "a name that an `open` line brought was not resolved",
                    "a pattern has a head that no pattern may have",
                    ));
                    ));
                    ),
                    ..Stopped::default()
                    .collect();
                    .field_public
                    .iter()
                    .map(line)
                    .zip(&it.field_opened)
                    a::Derived::Ap(c) => Derived::Ap(item(c)),
                    a::Derived::Below => Derived::Below,
                    a::Derived::BelowTy => Derived::BelowTy,
                    a::Derived::Diag => Derived::Diag,
                    a::Derived::Discrete => Derived::Discrete,
                    a::Derived::IsSet => Derived::IsSet,
                    a::Derived::NoConfusion => Derived::NoConfusion,
                    a::Derived::NoConfusionFn => Derived::NoConfusionFn,
                    a::Derived::RecBelow => Derived::RecBelow,
                    a::Derived::Tail(c, d) => Derived::Tail(item(c), d),
                    a::LamBinder::Annotated { labels, parts, ty } => {
                    a::LamBinder::Implicit { field, name } => LamBinder::Implicit(
                    a::LamBinder::Name(x) | a::LamBinder::Anon(x) => {
                    a::LamBinder::Record(labels, ps) => {
                    a::LamBinder::Tuple(ps) => LamBinder::Pattern(self.tuple_pats(None, ps)?, None),
                    a::LamBinder::Typed {
                    a::LamBinder::Typed { ty, .. } => {
                    a::LamBinder::Typed { ty, .. },
                    a::LetPat::Arguments(x) => {
                    a::LetPat::Instance(x) => self.var_pat(*x, true),
                    a::LetPat::Name(x) => self.var_pat(*x, false),
                    a::LetPat::Record(labels, ps) => self.tuple_pats(Some(labels), ps)?,
                    a::LetPat::Tuple(ps) => self.tuple_pats(None, ps)?,
                    ArgPat::Named(self.arg_label(*x), self.pat(p, x.instance)?)
                    args: self.arguments_of_a_call(args)?,
                    at: Place::default(),
                    at: Some(place(at)),
                    body: self.tm(*body)?,
                    cap: self.tm(*cap)?,
                    cases,
                    cons.extend(c.names.iter().map(|name| Con {
                    dim,
                    dim,
                    fields,
                    for l in levels {
                    kind: match kind {
                    let (con, field, var) = (Item(con), field as u32, self.bind(*x, true));
                    let body = s.tm(case.body)?;
                    let mut these = Vec::with_capacity(levels.len());
                    let pat = match (&case.con, &case.pats[..]) {
                    let section = Tm::Section(op, self.list(args, |s, x| s.perhaps(*x))?);
                    let ty = self.tm(c.ty)?;
                    let x = Tm::Var(self.var(BinderId::unpacked(*x))?);
                    line,
                    line,
                    lines: self.tree.add_list(lines),
                    more = Marks::PRINTED;
                    more = Marks::WHOLE_PATH;
                    motives,
                    name: self.name("_"),
                    name_at: place(*name_at),
                    Ok(Case { pat, body })
                    op
                    opened: line.as_ref().map(|it| (it.public, self.opened(&it.names))),
                    operands = args;
                    options: self.tree.add_list(options.iter().copied()),
                    out.push(self.tree, ArgPat::PassedOver { con, field, var });
                    own: self.perhaps(*own)?,
                    params,
                    parts: self.tree.add_list(all),
                    public: *public,
                    r,
                    r,
                    rest: labels.rest,
                    return Err(NoTree::Malformed(
                    return Err(NoTree::Malformed(
                    s,
                    s,
                    s.scope.truncate(slots);
                    ScopedKind::Data(it) => return Some(it.name),
                    ScopedKind::Function { name, .. } | ScopedKind::Ruleset { name, .. } => {
                    ScopedKind::Mutual(members) => members.first()?,
                    ScopedKind::Open { names, defines, .. } => {
                    ScopedKind::Record(it) => return Some(it.name),
                    self.add(section, under, whole, Marks::OPERATOR)
                    self.back.labels.push(*t);
                    self.members.push((*c, Member::Con(d, k)));
                    self.tree.add_pat(Pat::Blank, place(self.tk.span(*t)))
                    shape: *shape,
                    slots: slots as u32,
                    star: (line.as_ref().and_then(|it| it.ahead))
                    Step::Let(self.add(x, of, at, 0), Item(*row))
                    Step::Levels(self.tree.add_list(these))
                    subject,
                    tactic: item(*tactic),
                    tubes: self.tubes(tubes)?,
                    ty,
                    |(b, label): (&a::Binder, &TokIx)| (*label, b.name.unwrap_or(*label), b.ty);
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }));
                    },
                    },
                    };
                (
                (Some(Member::Con(d, k)), Head::Sibling(_)) => Tm::OwnCon(d, k),
                (Some(Member::Decl(d)), _) => Tm::Sibling(d),
                (Some(Member::Decl(d)), Head::Where(_)) => Tm::Where(d),
                ) => *repeats && ty == its,
                ));
                ));
                ..Back::default()
                .enumerate()
                .into_iter()
                _ => false,
                _ => return Err(NoTree::NoMember(self.tk.span(*c))),
                _ => return Err(NoTree::NoMember(self.tk.span(*t))),
                _ => true,
                a::Arg::Explicit(x) => ArgKind::Explicit(self.tm(*x)?),
                a::Arg::Levels(all) => ArgKind::Levels(self.list(all, Self::level)?),
                a::Arg::Named(label, x) => ArgKind::Named(self.arg_label(*label), self.tm(*x)?),
                a::BinderKind::Cof => BinderKind::Cof,
                a::BinderKind::Explicit => BinderKind::Explicit,
                a::BinderKind::Implicit => BinderKind::Implicit,
                a::BinderKind::Instance => BinderKind::Instance,
                a::TuplePat::Anon(t) => {
                a::TuplePat::Name(x) => self.var_pat(*x, false),
                a::TuplePat::Record(labels, ps) => self.tuple_pats(Some(labels), ps)?,
                a::TuplePat::Tuple(ps) => self.tuple_pats(None, ps)?,
                above_blocks: self.list(&all.above_blocks, Lowering::in_scope)?,
                args,
                at,
                at,
                at: place(it.cof_span),
                body,
                body: s.tm(it.body)?,
                bounds: List::EMPTY,
                cap,
                cap: self.tm(*cap)?,
                cases,
                clauses.iter().flat_map(|c| &c.where_).collect()
                cof: s.cof(&it.cof, it.cof_span)?,
                Cof::Forall(i, x)
                contents: self.perhaps(*contents)?,
                DeclKind::Data { params, ty, cons }
                DeclKind::Function { ty, clauses }
                DeclKind::Record {
                defines,
                defines: defines.is_some(),
                dim,
                dim,
                dims.iter().for_each(|i| _ = self.bind(*i, false));
                for (c, k) in data.cons.iter().flat_map(|c| &c.names).zip(0..) {
                for c in &it.cons {
                from_outside: it.from_outside,
                g = match &g.kind {
                here: self.in_scope(&all.here)?,
                if args.contains(&None) {
                if at.holds_in(src) && crate::token::is_a_printed_blank(at.text(src)) {
                if before.min(written.len()) == k {
                if is_apart_from_its_blocks((self.ast, &self.marks), of, self.built) {
                instance,
                instance,
                Internal::ElaborationStoppedOnAnInternalCheck { what, at: None }.at(name)
                it
                KernelRejected::ElaborationMetALimit { met, stopped }.at(name)
                kind,
                kind: DeclKind::Mutual(List::EMPTY),
                let (met, stopped) = (Limit::Stack, Box::new(stopped));
                let (of, before) = (tokens.field_of(label.tok), tokens.written_before(label.tok));
                let (params, ty) = (self.binders(&it.params)?, self.tm(it.ty)?);
                let (params, ty) = (self.binders(&it.params)?, self.tm(it.ty)?);
                let (r, s, (dim, line)) = (self.tm(*r)?, self.tm(*s)?, self.line(*dim, *line)?);
                let (r, s, (dim, line)) = (self.tm(*r)?, self.tm(*s)?, self.line(*dim, *line)?);
                let (subject, motives) = (self.perhaps(*scrut)?, self.tms(motives)?);
                let (ty, val) = (self.perhaps(*ty)?, self.tm(*val)?);
                let a::ArgPat::Named(label, a::Pat::Var(x)) = it else {
                let all: Vec<_> = labels.iter().map(|t| self.label(*t)).zip(parts).collect();
                let at = place(self.tk.span(*x).join(self.tk.span(*h)));
                let body = self.tm(*body)?;
                let call = Call {
                let cases = self.list(cases, |s, case| {
                let clauses = self.list(clauses, Self::clause)?;
                let cons = self.tree.add_list(cons);
                let dims = self.bound_since(slots);
                let each = it.fields.iter().zip(&it.field_binders);
                let fields = self.fields(each.map(|((label, ty), x)| (*label, *x, *ty)))?;
                let i = self.bind(*i, false);
                let it = match &group[0] {
                let it = self.tree.add_name(&text);
                let label = label.0.map_or(at, |t| self.tk.span(t));
                let line = |(public, line): (&bool, &Option<s::FieldLine>)| FieldLine {
                let lines: Vec<_> = it
                let member = Thing::Written(place(at));
                let mut cons = Vec::with_capacity(it.cons.len());
                let one =
                let op = self.head(op, under, parts.first().copied().unwrap_or(whole))?;
                let parts: R<Vec<_>> = ps.iter().map(|p| self.pat(p, false)).collect();
                let parts: R<Vec<_>> = ps.iter().map(|p| self.pat(p, false)).collect();
                let pat = match pat {
                let pat = Pat::Hyp(self.bind(*x, false), self.bind(*h, false));
                let Some(((con, field), before)) = of.zip(before) else {
                let src = self.tk.src();
                let stopped = Stopped {
                let tokens = self.tk.tokens();
                let ty = self.tm(*ty)?;
                let x = self.cof(x, at)?;
                levels: List::EMPTY,
                line,
                line,
                more = Marks::DIMENSION;
                more = Marks::OPENED * u8::from(self.mark(*of) & MADE != 0);
                more = Marks::OPENED;
                motives,
                name,
                name,
                name: label,
                name: name.map(|t| self.label(t).name),
                name_at,
                names,
                names: self.opened(names),
                nodes: Vec::with_capacity(ast.len() + FEW),
                None => break,
                None => Label {
                None => return Ok(Tm::Lam(out.done(), self.tm(body)?)),
                openee,
                options,
                origin,
                origin,
                origin: name.map_or(Origin::Blank, |it| self.origin(it)),
                out.push(self.tree, it);
                own,
                passes: self.passes(&it.passes, (of, at))?,
                Pat::Record {
                private: g.private,
                public: all.public,
                r,
                r,
                r: self.tm(*r)?,
                record,
                record: record.map(item),
                return Err(NoTree::Malformed(
                return Err(NoTree::Malformed(
                return Err(NoTree::Malformed("a pattern stands where a term is read"));
                s,
                s,
                s: self.tm(*s)?,
                ScopedKind::Mutual(_) => false,
                ScopedKind::Open { defines, .. } => defines.is_some(),
                scrut,
                sealing: Sealing::default(),
                self.back.labels.push(*t);
                self.back.refused.push(why);
                self.bind(x, kind == BinderKind::Instance);
                self.field(*t)
                self.label(*t)
                self.members.push((name, Member::Decl(d)));
                self.names.insert(text, it);
                self.parts(None, parts?, None)
                self.parts(Some(labels), parts?, Some(*at))
                self.scope.pop();
                self.tree.add_pat(pat, at)
                self.tree.add_pat(Pat::Blank, place(self.tk.span(*t)))
                self.tree.set(list, k, it);
                shape,
                show::Step::Let(x, row) => {
                show::Step::Levels(levels) => {
                show::Step::Same => Step::Same,
                show::Step::Terms(row) => Step::Terms(Item(*row)),
                slot,
                slot,
                slots: 0,
                Some(a::ArgPat::Explicit(p)) => ArgPat::Explicit(self.pat(p, false)?),
                Some(a::ArgPat::Named(x, p)) => {
                Some(Member::Con(d, k)) => PatHead::Own(d, k),
                Some(name) => self.label(name),
                Some(rest) => (binders, body) = rest,
                sort: item(it.sort),
                tactic,
                Tm::Blank
                Tm::Call(self.tree.add_call(call))
                Tm::Coe {
                Tm::Com {
                Tm::Con(self.items(all))
                Tm::Elim {
                Tm::Ext(dims, self.tm(*family)?, self.faces(faces)?)
                Tm::Let { pat, ty, val, body }
                Tm::Proj(self.tm(*of)?, self.field(*f))
                Tm::Proj(self.tm(*of)?, self.field(*field))
                Tm::ProjN(self.tm(*of)?, *k, place(label))
                Tm::RecTy(self.fields(all.iter().zip(labels).map(one))?)
                Tm::Refused(self.back.refused.len() as u32 - 1)
                Tm::Var(self.var(*i)?)
                tubes,
                tubes: self.tubes(tubes)?,
                unreachable!("a link")
                Unsupported::RefersToItsOwnDeclarationGroup { member }.at(place(at))
                value: self.tm(*openee)?,
                vars: Vec::with_capacity(FEW),
                which: match it.which {
                }
                }
                }
                }
                }
                }
                }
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
            "the text names a variable that is not in scope",
            && let Tm::Tuple(list) = self.tree[first]
            (self.ast, self.marks) = (ast, marks);
            0 => self.room = tree.add_room(self.most, it),
            _ => group,
            _ => it.text,
            _ => None,
            _ => self.tk.binder_id(t),
            _ => self.tm(under)?,
            _ => Vec::new(),
            _ if t.is_inserted() => Origin::Inserted,
            _ if tokens.kind(t) == TokKind::Rw(Rw::Underscore) => Origin::Blank,
            a::Cof::And(x, y) => Cof::And(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Eq(r, s) => Cof::Eq(self.dim(*r)?, self.dim(*s)?),
            a::Cof::Forall(i, x) => {
            a::Cof::Or(x, y) => Cof::Or(self.cof(x, at)?, self.cof(y, at)?),
            a::Cof::Var(x) => Cof::Var(self.var(*x)?),
            a::Dim::One => Dim::One,
            a::Dim::Var(i) => Dim::Var(self.var(i)?),
            a::Dim::Zero => Dim::Zero,
            a::Level::Blank => Level::Blank,
            a::Level::Max(l, r) => Level::Max(self.level(l)?, self.level(r)?),
            a::Level::Num(n) => Level::Num(*n),
            a::Level::Param(k) => Level::Param(*k),
            a::Level::Plus(l, n) => Level::Plus(self.level(l)?, *n),
            a::Pat::Anon(t) => {
            a::Pat::Con { con, span, pats } => self.con_pat(con, *span, pats)?,
            a::Pat::Hyp(x, h) => {
            a::Pat::Record(at, labels, ps) => {
            a::Pat::Tuple(ps) => {
            a::Pat::Var(x) => self.var_pat(*x, instance),
            a::PatHead::As(..) | a::PatHead::Rest => {
            a::PatHead::Con(all) => PatHead::Con(self.items(all)),
            a::PatHead::Def(g) => PatHead::Def(item(*g)),
            a::PatHead::Sibling(c) => match self.member(*c) {
            a::Tm::App(..) | a::Tm::OpApp { .. } => return self.application(t),
            a::Tm::Back(it) => Tm::Back(self.tm(*it)?),
            a::Tm::Brought { by, members } => Tm::Brought(self.tm(*by)?, self.tms(members)?),
            a::Tm::Coe {
            a::Tm::Cof(c) => Tm::Cof(self.cof(c, at)?),
            a::Tm::Com {
            a::Tm::Dim(a::Dim::Var(i)) => {
            a::Tm::Dim(end) => Tm::End(*end == a::Dim::One),
            a::Tm::Elim {
            a::Tm::Ext(dims, family, faces) => {
            a::Tm::F => Tm::F,
            a::Tm::Hcom { r, s, cap, tubes } => Tm::Hcom {
            a::Tm::Head(h) => return self.head(h, t, at),
            a::Tm::I => Tm::I,
            a::Tm::InS(it) => Tm::InS(self.tm(*it)?),
            a::Tm::Lam(binders, body) => self.lambda(binders, *body)?,
            a::Tm::Lam(more, under) if self.mark(t) & MADE != 0 => Some((more, *under)),
            a::Tm::Let { pat, ty, val, body } => {
            a::Tm::Numeral(digits) => Tm::Numeral(self.name(&**digits)),
            a::Tm::OpApp { op, parts, args } => {
            a::Tm::OutS(it) => Tm::OutS(self.tm(*it)?),
            a::Tm::PatVar(_)
            a::Tm::Pi(binders, cod) => Tm::Pi(self.binders(binders)?, self.tm(*cod)?),
            a::Tm::Prf(c) => Tm::Prf(self.cof(c, at)?),
            a::Tm::Proj(of, f) => {
            a::Tm::ProjN(of, k, label) => {
            a::Tm::RecordLit(all) => Tm::RecordLit(self.labeled(all)?),
            a::Tm::RecordUpdate(of, all) => Tm::RecordUpdate(self.tm(*of)?, self.labeled(all)?),
            a::Tm::RecTy(all, labels) => {
            a::Tm::Refused(why) => {
            a::Tm::Sub(ty, faces) => Tm::Sub(self.tm(*ty)?, self.faces(faces)?),
            a::Tm::Sys(faces) => Tm::Sys(self.faces(faces)?),
            a::Tm::Tactic {
            a::Tm::Text(text) => Tm::Text(self.name(&**text)),
            a::Tm::Times(all) => Tm::Times(self.binders(all)?),
            a::Tm::Tuple(all) => Tm::Tuple(self.tms(all)?),
            a::Tm::Type(l) => Tm::Type(self.level(l)?),
            a::Tm::Unfold(names, body) => Tm::Unfold(self.named(names), self.tm(*body)?),
            a::Tm::V(all) => Tm::V(self.these(all)?),
            a::Tm::Vin(all) => Tm::Vin(self.these(all)?),
            a::Tm::Vproj(all) => Tm::Vproj(self.these(all)?),
            ahead: (it.ahead).map(|(row, its)| (row.map(item), its.map(super::rows::fixity))),
            ast,
            at: place(*at),
            at: place(c.span),
            at: place(self.tk.span(t)),
            at: place(self.tk.span(t)),
            at: place(self.tk.span(t)),
            axiom: g.sealing.axiom,
            back: Back {
            body,
            bound: Map::default(),
            built: false,
            bundle: g.sealing.bundle,
            ClauseLhs::Alias => None,
            ClauseLhs::Patterns { pats, .. } => Some(self.arg_pats(pats)?),
            clauses: List::EMPTY,
            decls,
            derives_nothing: g.ast.derives_nothing(),
            end: all.last().map_or(0, |p| self.tree.pat_at(*p).end),
            false => Ok(()),
            false => self.steps(it.fewest(), of)?,
            field: self.field(it.field),
            for (k, it) in turned(Flip::Lists, self.tree[list].to_vec())
            for group in binders.chunk_by(one_type) {
            for it in passed {
            for x in group.iter().filter_map(|b| b.name) {
            Head::Con(all) => {
            Head::Derived(it) => Tm::Derived {
            Head::FromOutside(g) => Tm::FromOutside(item(*g)),
            Head::Global(g, passes) => Tm::Global(item(*g), self.passes(passes, (of, at))?),
            Head::Hole { name, contents } => Tm::Hole {
            Head::Local(x) => Tm::Var(self.var(*x)?),
            Head::Opened { .. } => {
            Head::Placeholder => {
            Head::ProjOf { of, field } => {
            Head::Sibling(t) | Head::Where(t) => match (self.member(*t), h) {
            id,
            id,
            if let ScopedKind::Data(data) = &g.kind {
            if let Some(name) = name.filter(|_| declares) {
            instance || origin == Origin::Inserted,
            instance: g.sealing.instance,
            instance: it.instance,
            item: item(*g),
            its.for_each(|it| *it = other);
            k => tree.set(self.room, k, it),
            label: self.label(it.tok),
            labels: self.labels.clone(),
            let (cof, at) = (s.cof(&it.cof, it.cof_span)?, place(it.cof_span));
            let (dim, body) = s.line(it.dim, it.body)?;
            let (id, params, levels) = (id.0, it.binders(params)?, *levels);
            let (label, ty) = (self.label(label), self.tm(ty)?);
            let (ty, from) = (self.tm(group[0].ty)?, self.scope.len());
            let a::Tm::App(_, arg) = ast.get(link) else {
            let d = DeclId::new(self.back.decls.len());
            let declares = match &g.kind {
            let first_name = |mut g: &Scoped| loop {
            let it = if fields {
            let it = match written.get(k) {
            let it = one(self, x)?;
            let its = decls.iter_mut().filter(|it| std::ptr::eq(**it, one));
            let kind = ArgKind::Explicit(self.tm(*x)?);
            let kind = match arg {
            let kind = match group[0].kind {
            let label = match name {
            let link = self.links.pop().expect("counted above");
            let name = first_name(g);
            let one_type = |x: &a::LamBinder, y: &a::LamBinder| match (x, y) {
            let upto = place(ast.span(link));
            let var = self.bind(x, false);
            let vars = self.bound_since(from);
            links: Vec::with_capacity(FEW),
            list.push(self.tree, it);
            list.push(self.tree, it);
            marks: Vec::new(),
            match self.rest_of_a_lambda(body) {
            members: Vec::new(),
            name: self.label(it.name),
            name: self.name(all.join(".")),
            name: self.name(self.tk.text(t)),
            name: self.name(self.tk.text(t).trim_start_matches('.')),
            names: self.tms(&names)?,
            names: TextMap::default(),
            next: 0,
            nodes: self.nodes.clone(),
            None => Origin::Written,
            None => Pat::Tuple(self.tree.add_list(parts)),
            None => {
            None if let Some(it) = self.names.get(&*text) => *it,
            None if self.tree.names() < FEW => self.tree.add_name(&text),
            not_admitted: self.tms(&it.not_admitted)?,
            NoTree::Malformed(what) => {
            NoTree::NoMember(at) => {
            NoTree::TooDeep(at) => {
            Ok((p.0, s.level(&a::Level::of_the_kernels(l))?))
            Ok(Block { id, params, levels })
            Ok(Face {
            Ok(Tube { cof, at, dim, body })
            opaque: g.sealing.opaque,
            Origin::Blank => BinderId::NONE,
            out.push(match step {
            out.push(self.tree, Binder { kind, vars, ty });
            out.push(self.tree, Field { label, var, ty });
            out.push(self.tree, it);
            parts.push(match p {
            pats,
            pattern: g.sealing.pattern,
            refused: self.refused.clone(),
            return Ok(head);
            return Ok(Passes::default());
            return self.label(t);
            scope: Vec::with_capacity(FEW),
            ScopedKind::Data(it) => {
            ScopedKind::Function { clauses, .. } => {
            ScopedKind::Function { ty, clauses, .. } => {
            ScopedKind::Mutual(members) => DeclKind::Mutual(self.decls(members)?),
            ScopedKind::Mutual(members) => members.first().unwrap_or(group),
            ScopedKind::Mutual(members) => Vec::from_iter(members),
            ScopedKind::Open {
            ScopedKind::Record(it) => {
            ScopedKind::Ruleset { list, .. } => DeclKind::Ruleset(self.tm(*list)?),
            self.back.decls.push(g);
            self.bound.insert(id, self.scope.len() as u32);
            self.links.push(under);
            self.scope.len() as u32,
            self.tree.add_decl(Decl {
            self.tree.instances = Some(Instances {
            self.tree.set(args, k, Arg { kind, upto });
            self.tree.set(args, k, Arg { kind, upto });
            Some((_, g)) if g.given => Origin::Given,
            Some(_) => Origin::Generated,
            Some(it) => it,
            Some(labels) => {
            stack,
            start: all.first().map_or(0, |p| self.tree.pat_at(*p).start),
            tk,
            todo.extend(g.below().rev());
            todo.extend(inner(one).into_iter().zip(inner(other)));
            TokKind::Numeral(k) => k.to_string().into(),
            tree,
            true => Err(NoTree::TooDeep(at)),
            true => steps,
            ty: it.tm(ty)?,
            under = *f;
            under: self.labels(&it.under, true),
            unfoldable: g.sealing.unfoldable,
            unfolding: self.named(&g.sealing.unfolding),
            use crate::second_reading::{Flip, turned};
            VarInfo {
            VarInfo {
            vars: self.vars.clone(),
            wheres,
            y.repeats && x.ty == y.ty && x.kind == y.kind && x.name.is_some() && y.name.is_some()
            {
            | a::Tm::PatAnon(_)
            | a::Tm::PatHyp(..)
            | a::Tm::PatNest(_) => {
            | a::Tm::PatTuple(_)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => DeclKind::Open {
            } => {
            } => {
            } => {
            } => {
            } else {
            })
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
            };
            };
            };
            };
            };
            };
            };
            };
            };
        #[cfg(antt_second_reading)]
        &mut self,
        &mut self,
        (found.map(|it| it.1)).ok_or(NoTree::Malformed(
        (it.kind, it.sealing, it.levels, it.bounds) = (kind, sealing, levels, bounds);
        (self.back.refused).extend(first.ast.refused_for_a_form().map(|it| &it.0));
        (self.members.get(at)).and_then(|it| (it.0 == t).then_some(it.1))
        (std::mem::replace(&mut self.ast, ast), marks)
        )
        ))
        );
        );
        // (a signature that stands alone has no `where` block)
        // (number 0: `Looks::refusal_for_a_form`)
        all: &'x [X],
        all: impl ExactSizeIterator<Item = (TokIx, TokIx, TmRef)>,
        ArgLabel {
        assert!(std::ptr::eq(self.back.decls[self.next], g));
        Back {
        bounds: it.list(bounds, |s, (p, l)| {
        end: at.end,
        for (k, x) in operands.iter().flatten().enumerate() {
        for (label, x, ty) in all {
        for group in all.chunk_by(one_type) {
        for k in 0..=written.len() {
        for k in operands.len()..all {
        for p in all {
        for step in all {
        for t in all {
        for x in all {
        Growing { most, room, len }
        if all == 0 {
        if it.is_empty() {
        if let Some(&first) = self.tree[args].first()
        if let Some((ast, marks)) = around {
        if let Some(all) = self.ast.instances() {
        if self.scope.len() >= FEW {
        if self.tk.tokens().kind(t) != TokKind::QName {
        it.bound_as(
        it.slots = slots as u32;
        kind: DeclKind::Function {
        Label {
        Label {
        Label {
        let (all, upto) = (operands.len() + links, place(whole));
        let (ast, below, mut under) = (self.ast, self.links.len(), t);
        let (at, slots) = (self.ast.span(t), self.scope.len());
        let (d, slots) = (DeclId::new(self.next), self.scope.len());
        let (Label { name, at }, origin) = (self.label(t), self.origin(t));
        let (mut todo, mut decls) = (vec![(group, copy)], self.decls.clone());
        let (room, len) = (List::EMPTY, 0);
        let (slot, instance) = (
        let (wheres, body) = (self.decls(&c.where_)?, self.tm(c.body)?);
        let (whole, mut operands) = (ast.span(under), &[][..]);
        let (written, passed) = a::ArgPat::written_and_passed_over(all);
        let all = Vec::from_iter(crate::token::segments(self.tk.src(), self.tk.span(t)).map(one));
        let all: R<Vec<_>> = all.iter().map(|t| self.tm(*t)).collect();
        let all: Vec<_> = all.iter().map(one).collect();
        let args = self.tms(all)?;
        let args = self.tree.add_room(all, Arg { kind, upto });
        let around = (!std::ptr::eq(self.ast, &g.ast)).then(|| self.enter(&g.ast));
        let around = |all: &[PatId]| Place {
        let at = at.map_or_else(|| around(&parts), place);
        let at = self.members.partition_point(|it| it.0 < t);
        let blocks = &first.modules[..first.modules.len() * usize::from(!first.sealing.bundle)];
        let body = self.tm(body)?;
        let bounds = self.list(g.ast.level_bounds(), |s, (k, l)| Ok((*k, s.level(l)?)))?;
        let c = match c {
        let dim = self.bind(dim, false);
        let fewest = match std::ptr::eq(it.steps(), it.fewest()) {
        let first = match &group.kind {
        let found = (self.scope.iter().take(FEW).find(|it| it.0 == id)).or_else(later);
        let found = found.filter(|it| it.0 == id && id != BinderId::NONE);
        let gone = |t: &TmRef| matches!(self.ast.get(*t), a::Tm::Head(Head::Where(t)) if self.member(*t).is_none());
        let head = match ast.get(under) {
        let head = match con {
        let id = match origin {
        let inner = |g: &'a Scoped| match &g.kind {
        let instance = (ast.instances()).is_some_and(|it| it.binders.contains(&id));
        let it = self.tree.decl_mut(d);
        let kind = ArgKind::Levels(List::EMPTY);
        let kind = match &g.kind {
        let l = match l {
        let later = || self.scope.get(*self.bound.get(&id)? as usize);
        let levels = self.labels(&g.levels, false);
        let links = self.links.len() - below;
        let marks = Marks(self.mark(of) & !MADE | more);
        let marks = std::mem::replace(&mut self.marks, ast.marks(MADE));
        let mut first = (0..self.tree.names().min(FEW)).map(Name::new);
        let mut list = Growing::of(all.len());
        let mut list = Growing::of(all.len());
        let mut more = 0;
        let mut more = 0;
        let mut out = Growing::of(all.len());
        let mut out = Growing::of(all.len());
        let mut out = Growing::of(all.len());
        let mut out = Growing::of(rest.map(|it| it.0.len()).sum());
        let mut out = Vec::with_capacity(all.len());
        let mut parts = Vec::with_capacity(all.len());
        let mut todo = vec![group];
        let name = it.name(l.to_string());
        let names = Vec::from_iter(it.names.iter().copied().filter(|t| !gone(t)));
        let one = |it: &s::OpenedName| Opened {
        let one = |it: crate::token::Segment<'a>| match it.kind {
        let one_type = |x: &a::Binder, y: &a::Binder| {
        let operator = Marks::OPERATOR * u8::from(!operands.is_empty());
        let pat = match labels {
        let pat = Pat::Con(head, self.arg_pats(pats)?);
        let pats = match &c.lhs {
        let rest = std::iter::successors(Some((binders, body)), |it| self.rest_of_a_lambda(it.1));
        let sealing = Sealing {
        let slots = self.scope.len();
        let steps = self.steps(it.steps(), of)?;
        let text = text.into();
        let tm = match h {
        let tm = match self.ast.get(t) {
        let tokens = self.tk.tokens();
        let var = self.bind(x, instance);
        let var = self.tree.add_var(it);
        levels: it.list(levels, label)?,
        list.done()
        loop {
        Lowering {
        match first.find(|it| self.tree.name(*it) == text) {
        match self {
        match self.ast.get(t) {
        match self.len {
        match self.stack.exhausted() {
        match tokens.generated(t) {
        mut one: impl FnMut(&mut Self, &'x X) -> R<T>,
        name: Label { name, at },
        Ok(())
        Ok((dim, body))
        Ok(all?.try_into().expect("as many"))
        Ok(args)
        Ok(Clause {
        Ok(d)
        Ok(InScope {
        Ok(Label { name, at })
        Ok(list.done())
        Ok(match p {
        Ok(match r {
        Ok(out.done())
        Ok(out.done())
        Ok(out.done())
        Ok(Passes { steps, fewest })
        Ok(self.add(tm, of, at, more))
        Ok(self.add(tm, t, at, more))
        Ok(self.add(Tm::App(head, args), t, ast.span(t), operator))
        Ok(self.parts(labels, parts, None))
        Ok(self.tree.add_cof(c))
        Ok(self.tree.add_level(l))
        Ok(self.tree.add_list(out))
        Ok(self.tree.add_pat(pat, place(at)))
        origin,
        private: true,
        sealing: Sealing::default(),
        self.back.labels.push(t);
        self.back.labels.push(t);
        self.back.labels.push(t);
        self.back.nodes.push((self.ast.tree(), of));
        self.back.vars.push(t);
        self.bound_as(
        self.decl(group).map(drop)
        self.declare(group);
        self.descend(at)?;
        self.descend(at)?;
        self.descend(Span::default())?;
        self.descend(Span::default())?;
        self.descend(Span::default())?;
        self.descend(Span::default())?;
        self.enter(&first.ast);
        self.instances()?;
        self.len += 1;
        self.list(all, Self::decl)
        self.list(all, |s, (f, t)| Ok((s.way(*f), s.tm(*t)?)))
        self.list(all, |s, it| {
        self.list(all, |s, it| {
        self.list(all, |s, t| s.tm(*t))
        self.marks.get(t.0 as usize).copied().unwrap_or(0)
        self.members.sort_by_key(|it| it.0);
        self.next += 1;
        self.room.take(self.len)
        self.scope.pop();
        self.scope.push((id, var));
        self.scope.truncate(slots);
        self.scope.truncate(slots);
        self.scope.truncate(slots);
        self.tree.add_list(all)
        self.tree.add_list(all.iter().map(|(at, g)| Named {
        self.tree.add_list(all.iter().map(|g| item(*g)))
        self.tree.add_list(self.scope[from..].iter().map(|it| it.1))
        self.tree.add_pat(pat, at)
        self.tree.add_pat(Pat::Var(var), self.tree[var].at)
        self.tree.add_tm(tm, place(at), marks)
        self.tree.blocks = self.list(blocks, |it, (id, params, levels)| {
        slots,
        start: at.start,
        t.map(|t| self.tm(t)).transpose()
        tree.clear();
        use antt_tree::finding::{Internal, KernelRejected, Limit, Stopped, Thing, Unsupported};
        var
        while let a::Tm::App(f, _) = ast.get(under) {
        while let Some((one, other)) = todo.pop().filter(|_| !std::ptr::eq(group, copy)) {
        while let Some(g) = todo.pop() {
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
        })
        })
        })
        })
        })
        })
        }))
        })?,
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
        };
        };
        };
        };
        };
        };
    (around, slots): (&[BinderId], u32),
    (it.back, done)
    (levels, bounds): (&[std::sync::Arc<str>], &antt_text::copy::LevelBounds),
    (tk, ast, ty): (Toks<'_>, &Ast, TmRef),
    ) -> R<List<Field>> {
    ) -> R<List<T>> {
    /// (antt's own token of a projection holds the dot)
    /// A label, or in an update a path of them, each number in plain decimal.
    /// a name of the group where no member is meant
    /// As the refusal of the group whose name stands at `name`.
    /// by a front end: the constructors that it builds take nothing of the blocks
    /// by declaration
    /// by term: its arena's number and its node
    /// by the number in [`Tm::Refused`]
    /// by variable: its binder's token
    /// in the order of the tokens
    /// Numbers the declarations in the order in which [`Self::decl`] comes to them.
    /// the applications whose arguments are still to come, the next last
    /// The binders and the body of `t`, if it is the rest of a λ.
    /// The first that the token declares.
    /// the names after the first [`FEW`]
    /// the next declaration to be completed
    /// The same of `copy`, which has the declarations of `group` in their places.
    /// the slot at which each binder was bound last, if that is not among the first [`FEW`]
    /// the tokens of labels, and of `_` in patterns
    /// the variables in scope, by slot
    /// The variables stay in scope.
    /// The variables stay in scope.
    ast: &'a Ast,
    back: Back<'a>,
    bound: Map<BinderId, u32>,
    built && (by_a_plugin || !read) || ast.is_meant_from_outside(t)
    built: bool,
    Con(DeclId, u32),
    Decl(DeclId),
    fn add(&mut self, tm: Tm, of: TmRef, at: Span, more: u8) -> TmId {
    fn application(&mut self, t: TmRef) -> R<TmId> {
    fn arg_label(&mut self, it: a::ArgLabel) -> ArgLabel {
    fn arg_pats(&mut self, all: &[a::ArgPat]) -> R<List<ArgPat>> {
    fn arguments_of_a_call(&mut self, all: &[TmRef]) -> R<List<TmId>> {
    fn bind(&mut self, t: TokIx, instance: bool) -> Var {
    fn binders(&mut self, all: &[a::Binder]) -> R<List<Binder>> {
    fn bound_as(&mut self, id: BinderId, it: VarInfo) -> Var {
    fn bound_since(&mut self, from: usize) -> List<Var> {
    fn clause(&mut self, c: &'a s::Clause) -> R<Clause> {
    fn cof(&mut self, c: &a::Cof, at: Span) -> R<CofId> {
    fn con_pat(&mut self, con: &a::PatHead, at: Span, pats: &[a::ArgPat]) -> R<PatId> {
    fn decl(&mut self, g: &'a Scoped) -> R<DeclId> {
    fn declare(&mut self, group: &'a Scoped) {
    fn decls(&mut self, all: &'a [Scoped]) -> R<List<DeclId>> {
    fn descend(&self, at: Span) -> R<()> {
    fn dim(&self, r: a::Dim) -> R<Dim> {
    fn done(self) -> List<T> {
    fn enter(&mut self, ast: &'a Ast) -> (&'a Ast, Vec<u8>) {
    fn faces(&mut self, all: &[a::Face]) -> R<List<Face>> {
    fn field(&mut self, t: TokIx) -> Label {
    fn fields(
    fn group(&mut self, group: &'a Scoped) -> R<()> {
    fn head(&mut self, h: &'a Head, of: TmRef, at: Span) -> R<TmId> {
    fn in_scope(&mut self, it: &a::InScope) -> R<InScope> {
    fn instances(&mut self) -> R<()> {
    fn items(&mut self, all: &[GlobalId]) -> List<Item> {
    fn label(&mut self, t: TokIx) -> Label {
    fn labeled(&mut self, all: &[(TokIx, TmRef)]) -> R<List<(Label, TmId)>> {
    fn labels(&mut self, all: &[TokIx], fields: bool) -> List<Label> {
    fn lambda(&mut self, mut binders: &'a [a::LamBinder], mut body: TmRef) -> R<Tm> {
    fn level(&mut self, l: &a::Level) -> R<LevelId> {
    fn line(&mut self, dim: TokIx, body: TmRef) -> R<(Var, TmId)> {
    fn list<'x, X, T: Listed + Copy>(
    fn mark(&self, t: TmRef) -> u8 {
    fn member(&self, t: TokIx) -> Option<Member> {
    fn name(&mut self, text: impl Into<Cow<'a, str>>) -> Name {
    fn named(&mut self, all: &[(Span, GlobalId)]) -> List<Named> {
    fn new(tk: Toks<'a>, ast: &'a Ast, stack: StackBudget, tree: &'t mut Tree) -> Self {
    fn of(most: usize) -> Growing<T> {
    fn opened(&mut self, all: &[s::OpenedName]) -> List<Opened> {
    fn origin(&self, t: TokIx) -> Origin {
    fn parts(&mut self, labels: Option<&a::Labels>, parts: Vec<PatId>, at: Option<Span>) -> PatId {
    fn passes(&mut self, it: &a::Passes, of: (TmRef, Span)) -> R<Passes> {
    fn pat(&mut self, p: &a::Pat, instance: bool) -> R<PatId> {
    fn perhaps(&mut self, t: Option<TmRef>) -> R<Option<TmId>> {
    fn push(&mut self, tree: &mut Tree, it: T) {
    fn rest_of_a_lambda(&self, t: TmRef) -> Option<(&'a [a::LamBinder], TmRef)> {
    fn steps(&mut self, all: &[show::Step], (of, at): (TmRef, Span)) -> R<List<Step>> {
    fn these<const N: usize>(&mut self, all: &[TmRef; N]) -> R<[TmId; N]> {
    fn tm(&mut self, t: TmRef) -> R<TmId> {
    fn tms(&mut self, all: &[TmRef]) -> R<List<TmId>> {
    fn tubes(&mut self, all: &[a::Tube]) -> R<List<Tube>> {
    fn tuple_pats(&mut self, labels: Option<&a::Labels>, all: &[a::TuplePat]) -> R<PatId> {
    fn var(&self, id: BinderId) -> R<Var> {
    fn var_pat(&mut self, x: TokIx, instance: bool) -> PatId {
    fn way(&mut self, t: TokIx) -> Label {
    for (&id, slot) in around.iter().zip(0..) {
    group: &'a Scoped,
    it.built = tk.tokens().minted;
    it.enter(ast);
    it.instances()?;
    it.tree.add_decl(root);
    Item(g.0)
    len: usize,
    let (name, at, origin) = (it.name("_"), Place::default(), Origin::Generated);
    let by_a_plugin = mark.has(Marks::UNWRITTEN) && !mark.has(MADE | Marks::BROUGHT);
    let done = it.group(group);
    let label = |it: &mut Lowering<'_, '_>, l: &std::sync::Arc<str>| {
    let mark = Marks(marks.get(t.0 as usize).copied().unwrap_or(0));
    let mut it = Lowering::new(tk, &group.ast, stack, tree);
    let mut it = Lowering::new(tk, ast, stack, &mut tree);
    let mut tree = Tree::default();
    let read = mark.has(Marks::GUEST | Marks::BROUGHT);
    let root = Decl {
    links: Vec<TmRef>,
    Malformed(&'static str),
    marks: Vec<u8>,
    members: Vec<(TokIx, Member)>,
    most: usize,
    names: TextMap<Cow<'a, str>, Name>,
    next: usize,
    NoMember(Span),
    Ok(tree)
    Place {
    pub decls: Vec<&'a Scoped>,
    pub labels: Vec<TokIx>,
    pub nodes: Vec<(u32, TmRef)>,
    pub refused: Vec<&'a s::ScopeError>,
    pub vars: Vec<TokIx>,
    pub(crate) fn of_the_copy(&self, group: &'a Scoped, copy: &'a Scoped) -> Back<'a> {
    pub(crate) fn refusal(self, name: Place) -> antt_tree::Finding {
    room: List<T>,
    scope: Vec<(BinderId, Var)>,
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    tk: Toks<'a>,
    tk: Toks<'a>,
    TooDeep(Span),
    tree: &'t mut Tree,
    tree: &mut Tree,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Copy, Clone)]
#[derive(Debug)]
#[derive(Default)]
) -> (Back<'a>, R<()>) {
) -> R<Tree> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A scoped group as the core's tree ([`antt_tree::syntax`]).
/// `ty` as the type of the root, beneath the variables `around`, which are the tree's first; the first `slots` are the blocks'.
/// A list that is written while other lists are: its room is taken when its first item comes.
/// From the tree's handles to what they were made of.
/// So many names and variables are found by going through them.
/// text. `marks`: the arena's, with [`MADE`].
/// The arena's own mark on a node that antt made for no text; the tree does not keep it.
/// The constructor at `t` takes nothing of its blocks: it is written by its whole path, or built in a front end's group (`built`), be it by a plug-in in an author's
/// Writes over `tree`, as far as it comes.
const FEW: usize = 16;
enum Member {
fn item(g: GlobalId) -> Item {
impl NoTree {
impl<'a, 't> Lowering<'a, 't> {
impl<'a> Back<'a> {
impl<T: Listed + Copy> Growing<T> {
pub(crate) const MADE: u8 = 128;
pub(crate) enum NoTree {
pub(crate) fn is_apart_from_its_blocks((ast, marks): (&Ast, &[u8]), t: TmRef, built: bool) -> bool {
pub(crate) fn lower<'a>(
pub(crate) fn lower_a_type(
pub(crate) fn place(at: Span) -> Place {
pub(crate) struct Back<'a> {
struct Growing<T> {
struct Lowering<'a, 't> {
type R<T> = Result<T, NoTree>;
use antt_terms::StackBudget;
use antt_text::show;
use antt_tree::syntax::*;
use crate::ast::{self as a, Ast, BinderId, GlobalId, Head, TmRef};
use crate::hash::{Map, TextMap};
use crate::scope::{self as s, ClauseLhs, Scoped, ScopedKind, Toks};
use crate::span::Span;
use crate::token::{Rw, TokIx, TokKind};
use std::borrow::Cow;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
