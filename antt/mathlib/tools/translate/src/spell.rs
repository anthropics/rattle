


                    _ => break Holds::Data,
                    _ => { let g = self.put_at(h, xs, d, m); let r = self.apps(g, &ys); self.reduce(r) }
                    Pi(a, b) => { let y = self.local(self.level(u) + 1, a, 0); u = self.kinst(b, &[y]) }
                    Proj(s, i, x) => { let x = self.put_at(x, xs, d, m); let h = self.mk(Proj(s, i, x)); let r = self.apps(h, &ys); self.reduce(r) }
                    Sort(l) => break if self.never_zero(l) { Holds::Data } else { Holds::Pred },
                    Var(_) => { let g = self.put_at(h, xs, d, m); self.at(g, &ys) }
                for _ in 0..n - p.params - 1 { let App(g, _) = self.n(f) else { unreachable!() }; f = g }
                for i in 0..xs.len() { xs[i] = self.spell(xs[i]) }
                for i in 0..ys.len() { ys[i] = self.put_at(ys[i], xs, d, m) }
                for k in 0..params + i { let Pi(a, b) = self.n(t) else { unreachable!() }; if k < params && !matches!(self.n(a), Sort(l) if self.never_zero(l)) { return e } t = b }
                if !(0..params).all(|k| self.names_index(a, (i + k) as u32)) { return e }
                if !self.head_const(h).is_some_and(|c| ci(c).kind == CK::Rec || KEEP.contains(&c)) { for i in 0..xs.len() { if let Lam(..) = self.n(xs[i]) { xs[i] = self.contract(xs[i]) } } }
                if good && self.text_size(t) <= self.text_size(e).saturating_mul(2).saturating_add(4) { r = t }
                if ind(t).indices > 0 || ind(t).all.len() > 1 || !self.of_data(t) || find(&format!("{}.rec_1", show(t))).is_some() || xs.len() < ind(t).params + 3 { return None }
                if let Const(c, _) = self.n(x) { if matches!(decl(c).kind, Kind::Def(v, _) if env().size(v) < 20) && decl(c).levels.is_empty() { x = self.value(x).0 } }
                if let Nat(i) = self.n(x) { if self.nats[i as usize].approx() > 3000.0 { return true } }
                let (h, mut xs) = self.args(e);
                let (h, mut ys) = self.args(e);
                let (k, zs) = self.args(xs[r.major()]);
                let (v, b) = (self.spell(v), self.spell(b));
                let App(_, x) = self.n(f) else { unreachable!() };
                let at = self.ls(ls);
                let good = match self.n(self.head(t)) { Const(d, _) => !matches!(ci(d).kind, CK::Rec | CK::Quot) && !decl(d).matcher && !decl(d).aux_rec, Proj(..) | Var(_) | Local(..) => true, _ => false };
                let h = match self.n(h) { Proj(s, i, x) => { let x = self.spell(x); self.mk(Proj(s, i, x)) } Const(..) => h, _ => self.spell(h) };
                let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { unreachable!() };
                let ls = self.own_params(ind);
                let mut f = e;
                let mut t = self.const_type(c, ls);
                let p = decl(c).proj.filter(|p| n > p.params)?;
                let Pi(a, _) = self.n(t) else { unreachable!() };
                let r = self.apps(h, &xs);
                let rhs = self.import(rule.rhs, &d.levels, &at);
                let rule = r.rules.iter().find(|u| self.head_const(k) == Some(u.ctor)).filter(|u| u.fields <= zs.len())?;
                let t = find(t).filter(|&t| ci(t).kind == CK::Ind)?;
                let t = self.at(v, &xs);
                match self.n(h) {
                match self.n(u) {
                return Some(self.at(rhs, &[&xs[..r.params + r.motives + r.minors], &zs[zs.len() - rule.fields..], &xs[r.major() + 1..]].concat()));
                self.put(b, &[v])
                self.reduce(r)
                Some((ind, p.index as u32, x, n - p.params - 1))
                u = self.quiet(|c| c.in_mode(0, |c| c.whnf(u)));
                }
                }
            && crate::base::all(c).is_empty() && !env().twinned.contains_key(&c) && crate::level::no_zeros(self, c, ls);
            (_, _, Const(c, _), Const(d, _)) if c == d => { let k = if let Kind::Ctor { params, .. } = decl(c).kind { params } else { 0 }; (xs.len().saturating_sub(k), ys.len().saturating_sub(k)) }
            (_, _, Lam(_, x), Lam(_, y)) => return self.one_text(x, y, seen),
            (_, _, Pi(t, x), Pi(u, y)) => return self.one_text(t, u, seen) && self.one_text(x, y, seen),
            (Some((_, i, x, n)), Some((_, j, y, m)), ..) => { if i != j || !self.one_text(x, y, seen) { return false } (n, m) }
            // The highest loose index of t is loose(t) - 1, so only a term with a higher one than i has to be searched.
            // The parameters must be those of the term's type. A bare projection doesn't show them, so the field's type must.
            _ => None,
            _ => return false,
            _ => return None,
            _ => return None,
            _ => {}
            _ if f == g => (xs.len(), ys.len()),
            App(..) => {
            App(..) => {
            Const(..) if self.opens(h) => { let v = self.value(h).0; self.at(v, &xs) }
            Const(..) | Proj(..) | Lam(..) | Let(..) => {}
            Const(c, _) => {
            Const(c, _) if ci(c).kind == CK::Ctor && ci(c).eta && self.head_n(r).1 > 0 || ci(c).kind == CK::Rec || decl(c).matcher || decl(c).aux_rec => return None,
            Const(c, _) if ci(c).kind == CK::Ctor => return Some(x),
            e = match self.n(h) { Lam(..) if !xs.is_empty() => self.at(h, &xs), Let(_, v, r) => { let r = self.put(r, &[v]); self.at(r, &xs) } _ => break self.contract(e) }
            for &y in &xs[xs.len() - n..] { r = r.saturating_add(self.text_size(y)) }
            for &y in xs.iter() { r = r.saturating_add(self.text_size(y)) }
            for i in 0..xs.len() { xs[i] = self.in_place(xs[i], seen) }
            found
            if !ci(c).eta {
            if !seen.insert(e) { continue }
            if c.loose(t) <= i + 1 { return c.loose(t) > i }
            if let (App(_, mut x), false) = (self.n(e), self.head_const(e).is_some_and(|c| ci(c).kind != CK::Def || !show(c).starts_with("Nat.") && !decl(c).open_by_mark())) {
            if let App(f, x) = self.n(b2) { if self.n(x) == Var(0) && !self.names_index(f, 0) { let z = self.mk(Var(0)); return self.inst(f, &[z]) } }
            if let Proj(..) = self.n(x) {
            if let Some(t) = show(c).strip_suffix(".brecOn").or(show(c).strip_suffix(".brecOn.go")) {
            if matches!(self.n(h), Const(c, _) if ci(c).kind == CK::Thm) { return e }
            if r.motives != 1 || r.minors != 1 { return None }
            if seen.insert((t, i)) { c.n(t).map(|x, d| { found = found || go(c, x, i + d, seen); x }); }
            if self.holds(ind, i as u32) == Holds::Proof { continue }
            if self.text_size(b) <= 40 {
            if xs.len() <= r.major() || !self.of_data(r.ind) { return None }
            Lam(..) if !xs.is_empty() => self.at(h, &xs),
            Lam(..) | Let(..) | Pi(..) => return None,
            let (h, mut xs) = self.args(e);
            let (h, xs) = self.args(e);
            let (h, xs) = self.args(e);
            let (major, n) = (xs[r.major()], r.rules[0].fields);
            let (mut t, mut n) = (self.const_type(c, ls), 0);
            let (v, xs) = (self.value(h).0, self.args(e).1);
            let b2 = self.contract(b);
            let f = self.field_of(w, i)?;
            let h = self.in_place(h, seen);
            let ls = self.own_params(c);
            let ls = self.own_params(s);
            let mut b = v;
            let mut found = false;
            let mut u = self.local_type(*xs.last().unwrap());
            let mut ys: Vec<E> = (0..n as u32).map(|i| self.field_of(major, i).unwrap_or_else(|| self.mk(Proj(r.ind, i, major)))).collect();
            let r = self.apps(h, &xs);
            let t = self.at(f, &xs[xs.len() - n..]);
            let t = self.case_step(h, &xs).filter(|&t| whole || self.text_size(t) <= self.text_size(r).saturating_mul(2).saturating_add(30));
            let t = self.const_type(ind(s).ctors[0], ls);
            let v = self.value(h).0;
            let w = self.force(y)?;
            let whole = self.head_const(h).is_some_and(recursion);
            let x = self.contract(xs[params + i]);
            let xs = self.args(e).1;
            let xs = self.open_pis(t, 1, ind(s).params + i as usize + 1).0;
            Let(_, v, b) => { let b = self.put(b, &[v]); self.at(b, &xs) }
            Let(a, v, b) if self.head_const(a).is_some_and(|c| decl(c).class && self.of_data(c)) => {
            loop {
            match self.as_field(x) { Some((s, j, y, 0)) if s == ind && j as usize == i && of.is_none_or(|o| o == y) => of = Some(y), _ => return e }
            matches!(self.n(t), Sort(l) if self.never_zero(l)).then_some(n)
            n => { let n = n.map(|x, _| self.spell(x)); let r = self.remk(e, n); self.reduce(r) }
            n => { let n = n.map(|x, k| self.put_at(x, xs, d + k, m)); let r = self.remk(e, n); self.reduce(r) }
            Proj(s, i, x) => Some((s, i, x, n)),
            r = r.saturating_add(self.text_size(x));
            r = self.text_size(h);
            return if b2 == b { e } else { self.remk(e, Lam(a, b2)) };
            return self.force(t);
            return Some(self.at(v, xs));
            return Some(self.at(xs[r.params + r.motives], &ys));
            self.n(e).map(|x, _| { todo.push(x); x });
            t.map(|t| self.in_place(t, seen)).filter(|&t| !whole || self.text_size(t) <= 4000).unwrap_or(r)
            Var(k) => { let n = xs.len() as u32; if k - d >= n { self.mk(Var(k - n)) } else { self.shift(xs[(n - 1 - (k - d)) as usize], d) } }
            while let Lam(_, x) = self.n(b) { b = x }
            while let Pi(_, b) = self.n(t) { t = b; n += 1 }
            ys.extend(&xs[r.major() + 1..]);
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !xs.iter().any(|&x| self.is_ctor_app(x)) { return None }
            } else if self.args(x).1[..params] != xs[..params] { return e }
        (b <= a || self.on_variable(r) && b <= a + 6).then_some(r)
        (xs.len() >= n).then(|| self.at(v, xs))
        deep();
        deep();
        deep();
        deep();
        false
        fn go(c: &Cx, t: E, i: u32, seen: &mut Set<(E, u32)>) -> bool {
        for i in 0..fields {
        go(self, term, index, &mut Set::default())
        if !(d.matcher || cases || SMALL.contains(&c)) || !matches!(d.kind, Kind::Def(..)) || !crate::base::all(c).is_empty() { return None }
        if !(self.is(b, "Eq") && xs.len() == 3 || self.is(b, "Iff") && xs.len() == 2) || !self.one_text(xs[xs.len() - 2], xs[xs.len() - 1], &mut Set::default()) { return t }
        if !crate::base::all(c).is_empty() || d.proj.is_some() || d.matcher || d.aux_rec || d.no_confusion || d.instance { return e }
        if !crate::level::no_zeros(self, c, ls) { return None }
        if !crate::level::no_zeros(self, c, ls) { return None }
        if !env().names_any(v, |k| env().decls[k as usize].as_ref().is_some_and(|d| d.matcher || d.aux_rec || SMALL.contains(&k) || recursion(k))) || show(c).ends_with(".brecOn.go") || SMALL.contains(&c) { return e }
        if !matches!(decl(c).kind, Kind::Thm(_)) || decl(c).range.is_none() { return t }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return 1 }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if !matches!(self.n(e), App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..)) { return e }
        if a == b || !seen.insert((a, b)) { return true }
        if cases { let t = find(show(c).rsplit_once('.')?.0)?; if !self.of_data(t) || ind(t).indices > 0 { return None } }
        if crate::base::all(c).is_empty() { self.spell(e) } else { e }
        if crate::level::no_zeros(self, c, ls) {
        if k == 0 { let r = self.apps(f, xs); return if xs.is_empty() { r } else { self.reduce(r) } }
        if let (App(f, x), Const(c, _)) = (self.n(e), self.n(self.head(e))) { if WRAP.contains(&c) && self.head_n(f).1 == 1 { return x } }
        if let Const(..) = self.n(e) { return self.expand(e) }
        if let Kind::Rec(r) = &d.kind {
        if let Lam(a, b) = self.n(e) {
        if let Some(&r) = seen.get(&e) { return r }
        if let Some(&r) = self.k.spell.abbreviates.get(&c) { return r }
        if let Some(&r) = self.k.spell.done.get(&e) { return r }
        if let Some(&r) = self.k.spell.forced.get(&x) { return r }
        if let Some(&r) = self.k.spell.holds.get(&(s, i)) { return r }
        if let Some(&r) = self.k.spell.opens.get(&h) { return r }
        if let Some(&r) = self.k.spell.reduced.get(&e) { return r }
        if let Some(&r) = self.k.spell.reduced.get(&e) { return r }
        if let Some(&r) = self.k.spell.sizes.get(&e) { return r }
        if let Some((_, _, x, n)) = self.as_field(e) {
        if let Some((_, i, y, n)) = self.as_field(x) {
        if let Some(r) = m.get(key) { return r }
        if matches!(self.n(self.head(x)), Var(_) | Local(..)) { return e }
        if recursion(c) && matches!(d.kind, Kind::Def(..)) {
        if self.abbreviates(c) != Some(n) { return e }
        if self.holds(s, i) != Holds::Data { return None }
        if self.is_ctor_app(x) && self.text_size(r) <= self.text_size(e) { return Some(r) }
        if self.loose(e) <= d { return e }
        if self.names_large(e) { return e }
        if xs.is_empty() || self.loose(e) == 0 { return e }
        if xs.len() != params + fields || !decl(ind).class || !matches!(self.n(h), Const(_, ls) if crate::level::no_zeros(self, c, ls)) { return e }
        let ((f, xs), (g, ys)) = (self.args(a), self.args(b));
        let (a, b) = (self.text_size(e), self.text_size(r));
        let (h, n) = self.head_n(e);
        let (h, n) = self.head_n(e);
        let (h, xs) = self.args(e);
        let (mut a, mut b, mut pis) = (e, t, vec![]);
        let (mut b, mut k) = (f, 0);
        let (mut b, mut n) = (v, 0);
        let (mut todo, mut seen) = (vec![e], Set::default());
        let (n, m) = match (self.as_field(a), self.as_field(b), self.n(f), self.n(g)) {
        let [a, b] = [a, b].map(|mut e| loop {
        let cases = d.aux_rec && (show(c).ends_with(".casesOn") || show(c).ends_with(".recOn"));
        let Const(c, _) = self.n(h) else { return e };
        let Const(c, ls) = self.n(h) else { return e };
        let Const(c, ls) = self.n(h) else { return None };
        let Const(c, ls) = self.n(h) else { unreachable!() };
        let Const(c, ls) = self.n(self.head(w)) else { unreachable!() };
        let d = decl(c);
        let d = decl(c);
        let d = decl(c);
        let d = decl(c);
        let f = self.field_of(w, i)?;
        let g = self.put(b, &xs[..k]);
        let h = self.head(x);
        let key = (e as u64) << 32 | d as u64;
        let Kind::Ctor { ind, .. } = decl(p.ctor).kind else { unreachable!() };
        let Kind::Ctor { ind, params, fields } = decl(c).kind else { return e };
        let Kind::Def(v, _) = d.kind else { return e };
        let mut arity = self.const_type(family, own);
        let mut m = self.memo();
        let mut of = None;
        let mut r = 1u32;
        let mut r = e;
        let own = self.own_params(family);
        let r = if !ci(s).eta || !self.data_field(s, i) { Holds::Proof } else {
        let r = if !matches!(d.kind, Kind::Def(..)) || !d.open_by_mark() || d.proj.is_some() || d.matcher || d.aux_rec || d.no_confusion || !crate::base::all(c).is_empty() || env().twinned.contains_key(&c) { None } else {
        let r = if let App(..) = self.n(e) {
        let r = match self.n(e) {
        let r = match self.n(e) {
        let r = matches!(d.kind, Kind::Def(..)) && (d.open_by_mark() && !d.matcher && !d.aux_rec && !d.no_confusion || show(c) == "id") && ci(c).op == Op::None
        let r = self.at(f, &xs[xs.len() - n..]);
        let r = self.contract(r);
        let r = self.force_new(x, h);
        let r = self.put_at(e, xs, 0, &mut m);
        let r = self.reduce_new(e, s, i, x, n).unwrap_or(e);
        let Some((s, i, x, n)) = self.as_field(e) else { return self.expand(e) };
        let Some(p) = decl(c).proj else { return false };
        let t = match self.n(h) {
        let t = self.respell(c, e);
        let v = self.value(h).0;
        let w = self.force(x)?;
        let xs = self.args(b).1;
        let xs = self.args(e).1;
        let xs = self.args(x).1;
        loop { match self.n(arity) { Pi(_, rest) => arity = rest, Sort(l) => return self.never_zero(l), _ => return false } }
        m.set(key, r);
        match self.n(h) {
        match self.n(h) {
        match self.n(self.head(r)) {
        matches!(self.n(self.head(e)), Var(_) | Local(..))
        n == m && (1..=n).all(|k| self.one_text(xs[xs.len() - k], ys[ys.len() - k], seen))
        of.unwrap_or(e)
        pis.iter().rev().fold(a, |r, &p| { let Pi(d, _) = self.n(p) else { unreachable!() }; self.remk(p, Pi(d, r)) })
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        r
        seen.insert(e, r);
        seen.insert(r, r);
        self.at(g, &xs[k..])
        self.force(t)
        self.holds(ind, p.index as u32) == Holds::Pred
        self.in_place(e, &mut Map::default())
        self.k.memos.push(m);
        self.k.spell.abbreviates.insert(c, r);
        self.k.spell.done.insert(e, r);
        self.k.spell.forced.insert(x, r);
        self.k.spell.holds.insert((s, i), r);
        self.k.spell.opens.insert(h, r);
        self.k.spell.reduced.insert(e, r);
        self.k.spell.reduced.insert(e, r);
        self.k.spell.sizes.insert(e, r);
        while let (Lam(_, r), true) = (self.n(b), k < xs.len()) { b = r; k += 1 }
        while let (Pi(_, x), Pi(_, y)) = (self.n(a), self.n(b)) { pis.push(b); (a, b) = (x, y) }
        while let Lam(_, r) = self.n(b) { b = r; n += 1 }
        while let Some((_, _, x, _)) = self.as_field(e) { e = x }
        while let Some(e) = todo.pop() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Lam(_, b) = self.n(e) { r = r.saturating_add(self.text_size(b)) } else if let App(..) = self.n(e) {
        } else { let n = self.n(e).map(|x, _| self.in_place(x, seen)); self.remk(e, n) };
        } else { self.n(e).map(|x, _| { r = r.saturating_add(self.text_size(x)); x }); }
        });
        };
        };
        };
        };
        };
        };
    /// About the size of the translation, with nothing shared.
    /// As inst, on terms that are spelled: what the substitution makes reducible is reduced.
    /// As respell, for the type e. The conclusion of a written theorem stays as it is if it is an equation or equivalence whose sides would fall together.
    /// c is a field that holds a predicate.
    /// e is a variable or a chain of fields of one, perhaps applied.
    /// e with η contracted, for functions and for structures.
    /// e, the type or the value of c, spelled unless the base has c.
    /// e, unfolded if it is a short abbreviation of a type.
    /// Field i of x : s at n arguments. An implementation (a λ, a record, a case analysis) is taken only from a constructor's application.
    /// If e is a field at arguments: the structure's name, the field's number, the term and the number of arguments that follow.
    /// In e, a function that may compute is applied to a numeral above 3000, or to the name of one. A case analysis must not start that in unary.
    /// One step of in_place at the head h.
    /// The body e of the definition c, with matchers and case analyses on data unfolded down to the recursors.
    /// The elements of the type `family` are data.
    /// The head h may be unfolded in place.
    /// The number of arguments at which c is an abbreviation of a type.
    /// The spelling of e, whose parts are spelled already.
    /// The translations of a and b may be one text, which has no redexes, and no parameters for fields and constructors.
    /// Whether `index` is loose in `term`.
    /// x as a constructor's application, by unfolding open definitions.
    fn abbreviates(&mut self, c: Name) -> Option<usize> {
    fn as_field(&self, e: E) -> Option<(Name, u32, E, usize)> {
    fn case_step(&mut self, h: E, xs: &[E]) -> Option<E> {
    fn contract(&mut self, e: E) -> E {
    fn expand(&mut self, e: E) -> E {
    fn force(&mut self, x: E) -> Option<E> {
    fn force_new(&mut self, x: E, h: E) -> Option<E> {
    fn holds(&mut self, s: Name, i: u32) -> Holds {
    fn in_place(&mut self, e: E, seen: &mut Map<E, E>) -> E {
    fn names_index(&self, term: E, index: u32) -> bool {
    fn of_data(&mut self, family: Name) -> bool {
    fn on_variable(&self, mut e: E) -> bool {
    fn one_text(&mut self, a: E, b: E, seen: &mut Set<(E, E)>) -> bool {
    fn opens(&mut self, h: E) -> bool {
    fn put(&mut self, e: E, xs: &[E]) -> E {
    fn put_at(&mut self, e: E, xs: &[E], d: u32, m: &mut Memo) -> E {
    fn reduce_new(&mut self, e: E, s: Name, i: u32, x: E, n: usize) -> Option<E> {
    fn spell(&mut self, e: E) -> E {
    fn text_size(&mut self, e: E) -> u32 {
    pub fn at(&mut self, f: E, xs: &[E]) -> E {
    pub fn inst_spelled(&mut self, e: E, xs: &[E]) -> E { if xs.iter().all(|&x| matches!(self.n(x), Local(..))) { self.inst(e, xs) } else { self.put(e, xs) } }
    pub(crate) fn cases_in_place(&mut self, c: Name, e: E) -> E {
    pub(crate) fn is_prop_head(&mut self, c: Name) -> bool {
    pub(crate) fn names_large(&mut self, e: E) -> bool {
    pub(crate) fn reduce(&mut self, e: E) -> E {
    pub(crate) fn respell(&mut self, c: Name, e: E) -> E {
    pub(crate) fn respell_type(&mut self, c: Name, e: E) -> E {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! it reduces to, if that is about as small; short abbreviations of types are unfolded; arguments are η-contracted. In the bodies of definitions,
//! matchers and structural recursions are unfolded down to the recursors. No type of a term is inferred, so all this works under binders.
//! One spelling for terms that differ by unfolding, so that antt reads, types and unfolds less. A field of an open instance or structure becomes what
/// Case analyses under other names.
/// The parts of a structural recursion as Lean compiles it.
/// The shapes of statements and the rules for proofs read the λs that these take.
/// These give their last argument.
/// What a field holds: a datum or a type, a predicate, or a proof.
enum Holds { Data, Pred, Proof }
fn all(names: &[&str]) -> Vec<Name> { names.iter().filter_map(|s| find(s)).collect() }
fn recursion(c: Name) -> bool { [".brecOn", ".brecOn.go", "._f"].iter().any(|s| show(c).ends_with(s)) }
impl Cx {
pub struct State { done: Map<E, E>, reduced: Map<E, E>, forced: Map<E, Option<E>>, sizes: Map<E, u32>, holds: Map<(Name, u32), Holds>, opens: Map<E, bool>, abbreviates: Map<Name, Option<usize>> }
static KEEP: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["Exists", "Exists.intro", "Exists.casesOn", "Exists.elim", "Eq.ndrec", "Eq.subst", "congrArg"]));
static SMALL: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["cond", "Bool.and", "Bool.or", "Bool.not", "Bool.and'", "Bool.or'", "Bool.not'"]));
static WRAP: LazyLock<Vec<Name>> = LazyLock::new(|| all(&["inferInstance", "inferInstanceAs"]));
use crate::env::*;
use crate::kernel::*;
use crate::term::*;
use crate::term::N::*;
use crate::util::*;
use std::sync::LazyLock;
}
