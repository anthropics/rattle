
























































                        .push(parts.any(|(&t, d)| terms.mentions(self.meter, t, d, d + earlier)));
                        doms: nd,
                        hypothesis: self.b.lams(nd, body),
                        indices: self.all_moved(indices, &under).into(),
                        sort: *sort,
                    "ConstructorArity",
                    "ConstructorArity",
                    && k < length
                    (body, k) = (inner, k + 1);
                    .and_then(|k| self.con.fields.get(k as usize));
                    .checked_sub(np)
                    .collect::<Res<Vec<_>>>()?;
                    .collect::<Res<Vec<_>>>()?;
                    .iter()
                    .iter()
                    .map(|&a| self.external(a, at))
                    .map(|&r| self.dim(r, at))
                    // under its own face the filler is the tube
                    args.push(self.b.lams(doms.len() as u32, body));
                    at.depth += 1;
                    at.of.push(np + k);
                    beside.of.push(np + ns + k);
                    con.dims == 0 && con.fields.len() == fields.len(),
                    con.dims > 0 && args.len() == dims + con.dims as usize,
                    dependent
                    dependent.push(terms.mentions(self.meter, t, 0, earlier));
                    doms,
                    doms,
                    doms.push(self.b.pis(&ys, end));
                    doms: ys,
                    indices,
                    indices,
                    indices,
                    info.shared.get_or_init(|| made);
                    let (_, body) = self.over(doms, indices, &beside, np + sort, np + ns + k);
                    let (_, body) = self.over(doms, indices, &beside, shared + sort, k);
                    let (ys, end) = self.over(ys, indices, &at, np + sort, at.depth - 1);
                    let along = self.motive_at(ty, &at.deeper(2), itself)?;
                    let end = self.dim(to, &at.deeper(1))?;
                    let inner = self.under(true, 1, |r| r.read(body, &at.bound(1), 0))?;
                    let itself = self.d.moved(body, &at.deeper(1).bound(1));
                    let made = Deriver::new(self.g, &mut self.pen, meter, d).shared();
                    let meter = &mut self.meter.beside(ON_DEMAND);
                    let moved = self.d.b.mk(Node::Coe([z, end, along, inner]));
                    let mut parts = (doms.iter().zip(0..)).chain(indices.iter().map(|e| (e, nd)));
                    let nd = doms.len() as u32;
                    let under = at.deeper(nf - k).bound(nd);
                    levels == self.d.levels && self.at_the_parameters(&args),
                    out.extend([self.d.moved(a, at), self.read(a, at, doms.len())?])
                    out.push([self.d.moved(psi, at), moved]);
                    recs.push(None);
                    recs.push(Some(RecInfo {
                    resume_unwind(payload)
                    return Err(No(SIGNATURE));
                    self.dim(from, at)?,
                    self.dim(to, at)?,
                    self.read(inner, at, 0)?,
                    self.under(false, k, |r| r.read(body, &at.bound(k as u32), length - k))?;
                    SIGNATURE,
                    sort,
                    sort,
                    sort,
                    want(counted(*sort, indices.len()), SIGNATURE)?;
                    want(terms.flags(psi) & SYM == 0, SIGNATURE)?;
                    }));
                &Field::Ext(t) => {
                (b.identity(data.levels), b.mk(Node::Type(kappa)))
                );
                )?;
                )?;
                )?;
                .b
                .b
                .collect();
                .get(sort as usize)
                .is_some_and(|s| s.indices.len() == n)
                .map(|k| k >= whole.len() - con.dims)
                .pis(&[&data.params[..], &sort.indices].concat(), universe);
                .pis(&[&self.data.params, &fields[..], &dims].concat(), end);
                // (so that the list lasts, which the check of what is derived names)
                b.identity(data.levels + 1);
                c,
                con,
                d: self,
                Deriver::new(self.g, &mut self.pen, meter, d).elim_type(info.shared.wait(), sort)
                dims,
                doms,
                Err(payload) if payload.downcast_ref() != Some(&Limit::Steps) => {
                Field::Ext(_) => [&mut at, &mut beside].map(|place| place.of.push(k))[0],
                Field::Ext(_) => at.of.push(at.depth - 1),
                Field::Ext(_) => out.push(self.external(a, at)?),
                Field::Rec {
                Field::Rec {
                Field::Rec {
                Field::Rec { doms, .. } => {
                for &[psi, body] in tubes {
                if info.shared.get().is_none() {
                if let Field::Rec { sort, indices, .. } = field {
                indices,
                let (c, con) = self.earlier(c)?;
                let (c, con) = self.earlier(c)?;
                let (doms, inner) = self.tele(doms, at);
                let (far, z) = (self.d.b.var(n), self.d.b.var(0));
                let (first, dims) = (np as usize, np as usize + con.fields.len());
                let (mut body, mut k) = (m, 0);
                let (r, s) = (self.dim(from, at)?, self.dim(to, at)?);
                let (r, s, inner) = (
                let (whole, z) = (self.d.moved_with(filler, at, Some(s)), self.d.b.var(0));
                let args = args
                let body =
                let cap = self.d.b.mk(Node::Coe([r, s, line, cap]));
                let cap = self.read(cap, at, 0)?;
                let dims = args[dims..]
                let end = self.sort_at(*sort, inner.depth, &indices);
                let far = self.d.b.var(n);
                let field = (n - 1 - ix)
                let filled = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let filler = self.d.b.mk(Node::FCoe([from, far, line, inner]));
                let filler = self.d.b.mk(Node::HCom([from, far, ty, cap], tubes));
                let hypothesis = self.d.var(at.depth, at.position(n - 1 - ix) + 1);
                let indices = self.all_moved(indices, &inner);
                let kappa = b.level_param(data.levels);
                let landing = self.motive_at(ty, at, whole)?;
                let line = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let line = self.motive_at(ty, &at.deeper(1), line)?;
                let meter = &mut self.meter.beside(ON_DEMAND);
                let method = self.method_at(c, &args[first..dims], at)?;
                let motive = self.under(true, 1, |r| r.motive_at(line, &at.bound(1), filled))?;
                let mut out = Vec::new();
                let Some(Field::Rec { doms, .. }) = field else {
                made => made.unwrap_or(Tm(0)),
                Ok(self.d.b.app(hypothesis, &args))
                Ok(self.d.b.lams(k as u32, body))
                Ok(self.d.b.mk(Node::Coe([r, s, motive, inner])))
                Ok(self.d.b.mk(Node::ExtApp(method, &dims)))
                Ok(self.d.b.mk(Node::HCom([r, s, landing, cap], &out)))
                outside,
                r != s && r.min(s) < nd && seen.insert((r.min(s), r.max(s))),
                read,
                return Err(No(SIGNATURE));
                scope: 0,
                scopes,
                self.b.pis(&doms, end)
                self.method(con, c)?;
                self.method_at(c, fields, at)
                SIGNATURE,
                sort,
                want(
                want(
                want(
                want(doms.len() == length + args.len(), SIGNATURE)?;
                want(spine(terms, line).1.len() > np as usize, SIGNATURE)?;
                while let Node::Lam(Binder::Term, inner) = terms.node(body)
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
                } => {
                } => {
                } => {
                };
            !field && !any_node(&g.terms, t, &mut self.outside, declared),
            && let Some(copy) = self.copied(t, 0, at, &mut (n as usize / 4))
            && n <= at.len()
            &Field::Ext(t) => self.moved(t, at),
            )?;
            ..self.clone()
            .collect::<Res<Vec<_>>>()?;
            .iter()
            .map(index)
            .map_or(k, |j| self.of[j as usize])
            // coe in the motive along the coercion's own filler
            // com in the motive along the composite's own filler
            // No task is charged for what the first one makes, and none waits for another with a builder in hand.
            _ => Err(No(SIGNATURE)),
            _ => Err(No(SIGNATURE)),
            _ => Err(No(SIGNATURE)),
            _ => false,
            _ => self.b.mk(Node::Moved(t, &env)),
            _ => true,
            _ if !used(ix) => self.b.mk(Node::Nat(0)),
            _ if length > 0 => Err(No(SIGNATURE)),
            all.of.push(at.depth);
            args.push(self.var(beside.depth, k));
            at.depth += 1;
            at.depth += 1;
            at.depth += 1;
            at.depth += 1;
            at.of.push(at.depth);
            b,
            cell.get_or_init(|| made);
            closed: !indexed && np == 0,
            cons.push(self.con(con));
            cons: cons.into(),
            data,
            data.derived.get_or_init(|| info);
            data.sorts
            dependent: dependent.into(),
            depth,
            doms.push(self.field_type(field, &at));
            end = self.b.mk(Node::Ext(con.dims, end, &faces));
            Field::Rec {
            fields.push(self.field_type(field, &at));
            fields.push(self.field_type(field, &at));
            fields: fields.into(),
            for field in &con.fields {
            g,
            if !con.boundary.is_empty() {
            known => known,
            let (r, s) = (end(r)?, end(s)?);
            let (read, scopes, outside) = Default::default();
            let at = at.deeper(con.dims);
            let dims = (0..whole.len())
            let dims = vec![self.b.mk(Node::Interval); con.dims as usize];
            let doms = self.family(sort, self.np() + sort);
            let earlier = at.len() - np;
            let elim_ty = OnceLock::new();
            let end = self.sort_at(con.sort, at.depth, &indices);
            let face = |&[xi, m]: &[Tm; 2]| Ok([xi, reader.read(m, &whole, 0)?]);
            let faces = con.boundary.iter().map(face).collect::<Res<Vec<_>>>()?;
            let former_ty = b.pis(&record.params, universe);
            let former_ty = self
            let indices = self.all_moved(&con.indices, &at);
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive()?;
            let made = catch_unwind(AssertUnwindSafe(|| {
            let made = match made {
            let mut b = g.terms.build(pen);
            let mut reader = Reader {
            let next = self.scopes.len() as u32 + 1;
            let Node::Eq(r, s) = terms.node(xi) else {
            let rec = matches!(f, Field::Rec { .. });
            let ty = self
            let universe = b.mk(Node::Type(record.universe));
            levels,
            levels: (self.levels, self.motives),
            match field {
            match field {
            match field {
            match field {
            meter,
            motives,
            named: crate::check::named_later(terms, &fields, after).into(),
            Node::Con(c, _) | Node::PathCon(c, _) => g.con(c).data == own,
            Node::Con(c, fields) if args.is_empty() => {
            Node::Data(d, ..) | Node::Elim(d, ..) => d == own,
            Node::FCoe([from, to, line, inner]) if args.is_empty() => {
            Node::HCom([from, to, ty, cap], tubes) if args.is_empty() => {
            Node::Lam(Binder::Term, _) if args.is_empty() && length > 0 => {
            Node::One => Ok(nd + 1),
            Node::PathCon(c, levels) => {
            Node::Var(_) => env[0],
            Node::Var(ix) => {
            Node::Var(ix) if ix < nd => Ok(ix),
            Node::Var(ix) if self.is_dim(ix) => Ok(self.d.moved(t, at)),
            Node::Zero => Ok(nd),
            Node::Zero | Node::One => Ok(t),
            None => outer.expect("a variable of the text"),
            Ok(())
            Ok(())
            out.push(self.moved(t, &at));
            own,
            path,
            PathInfo { ty, target: end }
            plain: !indexed && data.cons.iter().all(|c| c.dims == 0),
            rec && g.terms.mentions(self.d.meter, t, first - 1 - k, first - k)
            record.derived.get_or_init(|| RecordInfo { former_ty });
            recs: recs.into(),
            return copy;
            return Err(No(SIGNATURE));
            return Ok(known);
            return self.b.mk(Node::Con(id, &own));
            return Some(self.var(at.depth + d, at.position(at.len() - 1 - (ix - d))));
            return Some(t);
            return t;
            return t;
            return true;
            self.b.mk_flagged(head, self.sym),
            self.d.meter.tick(16 * u64::from(rec));
            self.dims.push(dim);
            self.meter.tick(np.into());
            self.meter.tick(np.into());
            self.scope = *self.scopes.entry((self.scope, dim)).or_insert(next);
            self.var(depth, self.np() + sort),
            self.var(inner.depth, x),
            self.vars(depth, first..depth),
            self.vars(inner.depth, at.depth..inner.depth),
            self.vars(shared + sort, 0..shared),
            shared.push(self.b.pis(&doms, self.motives));
            shared.push(self.method(con, c).expect("a boundary that was read"));
            shared: OnceLock::new(),
            SIGNATURE,
            Some(k) => self.var(at.depth, at.position(k)),
            sorts.push(SortInfo { former_ty, elim_ty });
            sorts: sorts.into(),
            sym,
            target: target.into(),
            Tm(0) => limit(Limit::Rows),
            Var(ix) => !self.is_dim(ix),
            want(
            want(counted(con.sort, con.indices.len()), SIGNATURE)?;
            Zero | One | Star | Top | Bot | Sym(_) | Eq(..) | And(..) | Or(..) => false,
            |info| info.levels,
            || {
            }
            }
            }
            }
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
            }));
            },
            };
            };
            };
        (doms, self.b.app(h, &args))
        (heads, rules.collect())
        (out, at)
        )
        );
        );
        );
        );
        *fuel = fuel.checked_sub(terms.kids(t).count())?;
        // the parameters and the external fields so far: among the earlier fields, and among eliminators and all fields
        all
        all.depth = at.depth;
        args.len() >= np as usize && args.iter().zip(0..np).all(param)
        args.push(built);
        args.push(self.b.app(x, &ys));
        args.push(x);
        ConInfo {
        Decl::Data(data) => {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
        Deriver {
        doms
        doms.push(self.sort_at(sort, at.depth, &indices));
        for &[xi, _] in &con.boundary {
        for &t in tele {
        for (&a, field) in args.iter().zip(&self.d.data.cons[c as usize].fields) {
        for (con, c) in data.cons.iter().zip(0..) {
        for (con, c) in self.data.cons.iter().zip(0..) {
        for (field, k) in con.fields.iter().zip(0..) {
        for (field, k) in con.fields.iter().zip(first..) {
        for _ in 0..n {
        for field in &con.fields {
        for sort in &data.sorts {
        for sort in 0..self.ns() {
        if (0..n).all(|ix| !used(ix) || stays(ix)) {
        if at.depth == at.len() && n <= at.depth {
        if cell.get().is_none() {
        if con.dims == 0 {
        if con.dims > 0 {
        if let Node::Var(ix) = terms.node(t) {
        if let Some(&known) = self.read.get(&key) {
        if n > 64
        if terms.loose(t) <= d {
        if test(terms.node(t)) {
        it
        it.of.extend(self.depth..it.depth);
        k.checked_sub(self.params)
        let (data, np) = (self.data, self.np());
        let (doms, inner) = self.tele(doms, at);
        let (first, nf) = (shared + ns, con.fields.len() as u32);
        let (g, own) = (self.d.g, self.d.own);
        let (head, args) = (
        let (head, args) = spine(&self.d.g.terms, ty);
        let (head, args) = spine(terms, m);
        let (id, own) = (ConId(self.data.first_con.0 + c), self.vars(depth, at));
        let (levels, motives) = data.derived.get().map_or_else(
        let (motive, args) = (
        let (mut at, mut beside) = (Place::new(first, np), Place::new(first + nf, np));
        let (mut at, mut beside) = (Place::new(np, np), Place::new(np + ns + nf, np));
        let (mut b, data, sym) = (g.terms.build(pen), g.data(own), g.sym(own.0));
        let (mut doms, at) = self.tele(indices, &Place::new(depth, self.np()));
        let (mut doms, mut at) = (Vec::new(), Place::new(np + ns + c, np));
        let (mut fields, mut args) = (Vec::new(), Vec::new());
        let (mut fields, mut recs, mut dependent) = (Vec::new(), Vec::new(), Vec::new());
        let (mut out, mut at) = (Vec::new(), at.clone());
        let (n, mask) = (self.g.terms.loose(t), self.g.terms.mask(t));
        let (np, n) = (self.d.np(), self.dims.len() as u32);
        let (np, ns) = (self.np(), self.ns());
        let (np, ns) = (self.np(), self.ns());
        let (outer, len) = (self.scope, self.dims.len());
        let (terms, nd) = (&self.g.terms, con.dims);
        let (terms, np, n) = (&self.d.g.terms, self.d.np(), at.len());
        let (terms, np, ns, nf) = (&self.g.terms, self.np(), self.ns(), con.fields.len() as u32);
        let (x, ys) = (
        let after = target.iter().fold(0, |mask, &e| mask | terms.mask(e));
        let all = Vec::from_iter(positions.into_iter().map(|p| self.var(depth, p)));
        let args = [&self.vars(depth, 0..self.np())[..], indices].concat();
        let beyond = first.saturating_sub(g.terms.loose(t));
        let built = self.built(con, c, inner, whole.of.clone());
        let built = self.built(con, c, inner.depth, first..inner.depth);
        let c = self.d.g.con(c);
        let cell = &info.sorts[sort as usize].elim_ty;
        let constant = self.b.mk_flagged(Node::PathCon(id, self.levels), self.sym);
        let count = || self.d.data.sorts[sort as usize].indices.len();
        let counted = |sort: u32, n| {
        let declared = |n: Node<'_>| match n {
        let depth = first + doms.len() as u32;
        let depth = self.depth + n;
        let doms = self.family(sort, first);
        let end = self.b.app(motive, &args);
        let end = |t| match terms.node(t) {
        let entry = |ix: u32| match at.len().checked_sub(ix + 1) {
        let env = Vec::from_iter((0..n).rev().map(entry));
        let field = fields.any(|(f, k)| {
        let first = self.dims.len() as u32 - self.d.np();
        let first = shared.len() as u32;
        let former = Node::Data(self.own, sort, self.levels);
        let former = self.b.mk_flagged(former, self.sym);
        let h = self.var(inner.depth, h);
        let head = Node::Elim(self.own, sort, levels, shared, indices);
        let head = self.var(inner.depth, shared + con.sort);
        let heads = Vec::from_iter((0..deriver.ns()).map(|sort| deriver.eliminator(sort)));
        let index = |&e: &Tm| self.external(e, at);
        let indexed = data.sorts.iter().any(|s| !s.indices.is_empty());
        let indices = &self.data.sorts[sort as usize].indices;
        let indices = self.data.sorts[sort as usize].indices.len() as u32;
        let indices = self.vars(at.depth, depth..at.depth);
        let info = self.data_decl(d).info();
        let inner = at.deeper(con.dims);
        let inner = whole.depth;
        let key = (m, self.scope, length);
        let kids = kids.collect::<Option<Vec<_>>>()?;
        let kids = terms.kids(t).map(|(c, k)| self.copied(c, d + k, at, fuel));
        let left = (0..con.dims).fold(left, |t, _| self.b.mk(Node::ExtLam(t)));
        let left = self.b.app(head, &on);
        let levels = self.b.identity(self.data.levels + 1);
        let meter = &mut self.meter.beside(u64::MAX);
        let method = self.d.var(at.depth, self.d.np() + self.d.ns() + c);
        let method = self.var(beside.depth, np + ns + c);
        let motive = self.d.var(at.depth, np + sort);
        let motive = self.var(inner, np + con.sort);
        let mut all = at.clone();
        let mut args = args[np as usize..]
        let mut args = self.all_moved(&con.indices, &at.deeper(con.dims));
        let mut args = self.all_moved(indices, &inner);
        let mut cons = Vec::new();
        let mut deriver = Deriver::new(self.g, &mut self.pen, meter, d);
        let mut end = self.b.app(motive, &args);
        let mut fields = self.con.fields.iter().zip(0..).skip(beyond as usize);
        let mut it = self.deeper(n);
        let mut on = self.all_moved(&con.indices, &inner);
        let mut out = Vec::new();
        let mut seen = Set::default();
        let mut shared = self.data.params.to_vec();
        let mut sorts = Vec::new();
        let Node::Data(d, sort, levels) = self.d.g.terms.node(head) else {
        let np = self.d.np();
        let of = Vec::new();
        let out = f(self);
        let out = self.read_anew(m, at, length)?;
        let own = d == self.d.own && levels == self.d.levels && self.at_the_parameters(&args);
        let param = |(&a, k): (&Tm, u32)| matches!(self.d.g.terms.node(a), Node::Var(ix) if ix == n - 1 - k);
        let params = self.vars(depth, 0..self.np());
        let path = (con.dims > 0).then(|| {
        let rules = (self.g.data(d).cons.iter().zip(0..)).map(|(con, c)| deriver.rule(con, c));
        let shared = np + ns + self.data.cons.len() as u32;
        let shared = self.np() + self.ns() + self.data.cons.len() as u32;
        let sides = [left, self.b.app(method, &args)];
        let stays = |ix: u32| ix < at.len() && at.depth - at.position(at.len() - 1 - ix) == ix + 1;
        let target = self.all_moved(&con.indices, &at);
        let term = match self.d.g.terms.node(t) {
        let terms = &self.g.terms;
        let universe = self.b.mk(Node::Type(data.universe));
        let used = |ix: u32| ix >= 63 || mask >> ix & 1 == 1;
        let whole = all.bound(con.dims);
        match *cell.wait() {
        match field {
        match self.d.g.terms.node(t) {
        match self.g.terms.node(t) {
        match terms.node(head) {
        Ok(())
        Ok((c.at, &self.d.data.cons[c.at as usize]))
        Ok(DataInfo {
        Ok(out)
        Ok(self.b.pis(&doms, end))
        Ok(self.d.b.app(method, &out))
        Ok(self.d.b.app(motive, &args))
        Ok(self.d.moved(t, at))
        on.push(built);
        out
        Place {
        Place { depth, params, of }
        Rule { fields, sides }
        runs.push(args);
        self.b.app(constant, &[params, own].concat())
        self.b.app(former, &args)
        self.b.app(head, &args)
        self.b.pis(&[shared, &doms].concat(), end)
        self.b.var(depth - 1 - position)
        self.d.meter.probe();
        self.d.meter.tick(4 * len as u64);
        self.d.meter.tick(fields.size_hint().0 as u64 / 4);
        self.data.params.len() as u32
        self.data.sorts.len() as u32
        self.dims.truncate(len);
        self.dims[self.dims.len() - 1 - ix as usize]
        self.face_equations(con)?;
        self.keeps_off(t)?;
        self.meter.probe();
        self.meter.tick(all.len() as u64);
        self.meter.tick(at.of.len() as u64 / 16);
        self.meter.tick(first.into());
        self.meter.tick(kids.len() as u64);
        self.meter.tick(n.into());
        self.moved_with(t, at, None)
        self.params + self.of.len() as u32
        self.read.insert(key, out);
        self.scope = outer;
        shared.into()
        Some(self.b.remake(t, &kids))
        t = f;
        ts.iter().map(|&t| self.moved(t, at)).collect()
        use Node::*;
        want(
        want(c.data == self.d.own && c.at < self.c, SIGNATURE)?;
        want(own && args.len() == np as usize + count(), SIGNATURE)?;
        want(self.ns() > 0, SIGNATURE)?;
        want(term, SIGNATURE)?;
        work.extend(terms.kids(t).map(|k| k.0).filter(|&k| seen.insert(k)));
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
        })
        });
        });
        };
        };
        };
        };
        };
        };
    (t, runs.concat())
    /// a number for `dims`
    /// A telescope at its new place, and the place under it.
    /// closed
    /// Constructor number c at the fields and dimensions that stand at these positions.
    /// Each sort's eliminator at the shared arguments, under those and the eliminators before it; and the rules.
    /// for each variable in scope, the outermost first, whether it is a dimension
    /// its end, under the parameters, the fields and the dimensions
    /// its own levels and the motives' universe, as what is derived on demand names them
    /// no dimension and no index: composition goes through constructors
    /// no parameter and no index: coercion is the identity
    /// nodes that name nothing of the declaration
    /// Nothing that the declaration declares occurs in the text, nor a recursive field.
    /// Of a sort of the declaration at the parameters and at indices ē: P ē x.
    /// S6: each face is one equation over the constructor's dimensions, not constant, and none is given twice.
    /// the declaration's level parameters
    /// The domains ȳ of a recursive field x, and `h ē (x ȳ)` under them; h and x are given by position.
    /// The earlier constructor that this is, if it is one.
    /// The indices of a sort and an element of it, as a telescope under `depth` variables.
    /// The method of an earlier constructor at these fields, each recursive one followed by its reading.
    /// The reading of a boundary term that still takes `length` arguments.
    /// The same by writing it anew under `d` binders of its own, unless that takes more than `fuel` nodes.
    /// The sort at the parameters and these indices.
    /// The text at its new place. `outer` stands for one more variable, outside those that the place knows.
    /// The type of the method of constructor number c, under the parameters, the motives and the earlier methods.
    /// the types of the parameters, motives and methods, which all eliminators take first
    /// The variable at a position, counted from outside.
    /// Under `n` more variables.
    /// Under more binders of both contexts.
    /// Under more binders of the new context alone.
    /// under the parameters and all earlier fields
    /// under the parameters and the fields
    /// under the parameters, all fields and the domains
    /// whether a later field's type or the target names the field
    /// whether the field's type names an earlier field
    /// λ ȳ. E ē (x ȳ), under the parameters, each sort's eliminator at its shared arguments, and all fields
    b: Builder<'a>,
    c: u32,
    con: &'r Con,
    d: &'r mut Deriver<'a>,
    data: &'a Data,
    depth: u32,
    dims: Vec<bool>,
    elim_ty: OnceLock<Tm>,
    false
    fn all_moved(&mut self, ts: &[Tm], at: &Place) -> Vec<Tm> {
    fn at_the_parameters(&self, args: &[Tm]) -> bool {
    fn bound(&self, n: u32) -> Place {
    fn built(&mut self, con: &Con, c: u32, depth: u32, at: impl IntoIterator<Item = u32>) -> Tm {
    fn con(&mut self, con: &Con) -> ConInfo {
    fn copied(&mut self, t: Tm, d: u32, at: &Place, fuel: &mut usize) -> Option<Tm> {
    fn deeper(&self, n: u32) -> Place {
    fn derive(mut self) -> Res<DataInfo> {
    fn dim(&mut self, t: Tm, at: &Place) -> Res<Tm> {
    fn earlier(&self, c: ConId) -> Res<(u32, &'_ Con)> {
    fn elim_type(&mut self, shared: &[Tm], sort: u32) -> Tm {
    fn eliminator(&mut self, sort: u32) -> Tm {
    fn external(&mut self, t: Tm, at: &Place) -> Res<Tm> {
    fn face_equations(&self, con: &Con) -> Res {
    fn family(&mut self, sort: u32, depth: u32) -> Vec<Tm> {
    fn field_type(&mut self, field: &Field, at: &Place) -> Tm {
    fn is_dim(&self, ix: u32) -> bool {
    fn keeps_off(&mut self, t: Tm) -> Res {
    fn len(&self) -> u32 {
    fn method(&mut self, con: &Con, c: u32) -> Res<Tm> {
    fn method_at(&mut self, c: u32, args: &[Tm], at: &Place) -> Res<Tm> {
    fn motive_at(&mut self, ty: Tm, at: &Place, x: Tm) -> Res<Tm> {
    fn moved(&mut self, t: Tm, at: &Place) -> Tm {
    fn moved_with(&mut self, t: Tm, at: &Place, outer: Option<Tm>) -> Tm {
    fn new(depth: u32, params: u32) -> Place {
    fn new(g: &'a Globals, pen: &'a mut Pen, meter: &'a mut Meter, own: DataId) -> Deriver<'a> {
    fn np(&self) -> u32 {
    fn ns(&self) -> u32 {
    fn over(&mut self, doms: &[Tm], indices: &[Tm], at: &Place, h: u32, x: u32) -> (Vec<Tm>, Tm) {
    fn position(&self, k: u32) -> u32 {
    fn read(&mut self, m: Tm, at: &Place, length: usize) -> Res<Tm> {
    fn read_anew(&mut self, m: Tm, at: &Place, length: usize) -> Res<Tm> {
    fn rule(&mut self, con: &Con, c: u32) -> Rule {
    fn shared(&mut self) -> Tele {
    fn sort_at(&mut self, sort: u32, depth: u32, indices: &[Tm]) -> Tm {
    fn tele(&mut self, tele: &[Tm], at: &Place) -> (Vec<Tm>, Place) {
    fn under<T>(&mut self, dim: bool, n: usize, f: impl FnOnce(&mut Self) -> T) -> T {
    fn var(&mut self, depth: u32, position: u32) -> Tm {
    fn vars(&mut self, depth: u32, positions: impl IntoIterator<Item = u32>) -> Vec<Tm> {
    g: &'a Globals,
    let mut runs = Vec::new();
    let mut work = Vec::from_iter(seen.insert(t).then_some(t));
    levels: (Levels, Tm),
    levels: Levels,
    match &g.item(item.0).decl {
    meter: &'a mut Meter,
    motives: Tm,
    mut test: impl FnMut(Node) -> bool,
    of: Vec<u32>,
    outside: Set<Tm>,
    own: DataId,
    params: u32,
    pub closed: bool,
    pub cons: Box<[ConInfo]>,
    pub dependent: Box<[bool]>,
    pub doms: u32,
    pub fields: Tele,
    pub fields: Vec<Tm>,
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
    pub fn rules_of(&mut self, d: DataId) -> (Vec<Tm>, Vec<Rule>) {
    pub former_ty: Tm,
    pub former_ty: Tm,
    pub hypothesis: Tm,
    pub indices: Tele,
    pub named: Box<[bool]>,
    pub path: Option<PathInfo>,
    pub plain: bool,
    pub recs: Box<[Option<RecInfo>]>,
    pub sides: [Tm; 2],
    pub sort: u32,
    pub sorts: Box<[SortInfo]>,
    pub target: Tele,
    pub target: Tm,
    pub ty: Tm,
    read: Map<(Tm, u32, usize), Tm>,
    runs.reverse();
    scope: u32,
    scopes: Map<(u32, bool), u32>,
    seen: &mut Set<Tm>,
    shared: OnceLock<Tele>,
    sym: u8,
    t: Tm,
    terms: &Terms,
    while let Node::App(f, args) = terms.node(t) {
    while let Some(t) = work.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
) -> bool {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! All of it reads text that nothing has typed yet.
//! Declarations: the rules that go by shape, and what is derived from a data declaration (theory-data.md, 17 to 19).
/// Closed types. The eliminator's has one more level parameter, and is made when it is asked for.
/// Of a constructor with dimensions.
/// Reads the boundary of constructor number c: S7's grammar (17.3) and the dependent reading (19.2) in one pass.
/// the dimensions. They stand under the shared arguments and each sort's eliminator at those.
/// the outermost first. The parameters stay where they are.
/// The rule by which an eliminator computes on a constructor: the fields' types, and the two sides, which abstract
/// The rules of shape and the derivation, on trust too, as soon as the declaration is in the table.
/// The work that an eliminator's type may take; none is made (0) of a declaration that needs more.
/// Where a text is put: the length of the new context, and the position there of each variable of the old one,
/// Whether some node of the term that has not been `seen` satisfies the test.
const ON_DEMAND: u64 = 1 << 24;
const SIGNATURE: &str = "InvalidSignature";
impl Machine<'_> {
impl Machine<'_> {
impl Place {
impl Reader<'_, '_> {
impl<'a> Deriver<'a> {
pub fn any_node(
pub fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) -> Res {
pub fn spine(terms: &Terms, mut t: Tm) -> (Tm, Vec<Tm>) {
pub struct ConInfo {
pub struct DataInfo {
pub struct PathInfo {
pub struct RecInfo {
pub struct RecordInfo {
pub struct Rule {
pub struct SortInfo {
struct Deriver<'a> {
struct Place {
struct Reader<'r, 'a> {
use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Node, Pen, SYM, Terms, Tm};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::OnceLock;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
