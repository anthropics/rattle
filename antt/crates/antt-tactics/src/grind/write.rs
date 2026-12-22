















































                        self.value(self.s.proofs.var(x).ty, Val::NONE)?,
                        self.variable(x)?,
                    && terms.weight(c) >= HEAVY;
                    (shown, long) = (call, its);
                    );
                    ..Ren::own(call)
                    dst,
                    false => Val::NONE,
                    let (x, dom) = (
                    let cod = self.under(Some(x), cod);
                    let k = (self.s.tc.m.terms.labels(labels).iter()).position(|&it| it == label);
                    let t = self.row(p)?;
                    None => self.universe_of(v),
                    None => with[(n - 1 - ix) as usize],
                    Ok(self.mk(Node::Pi(dom, cod)))
                    return false;
                    return k.map(|k| fields[k]).ok_or_else(untold);
                    self.count(p);
                    Slot::For(self.stated(t, Typed::Of(ty))?)
                    Some(outer) => m.out().var(outer),
                    Some(ty) => self.a_type(ty),
                    src,
                    stamp,
                    todo.push(q);
                    true => self.type_of_child(t, k, ty, at),
                (by, m.push_all(call.env, vars().map(|it| it.val)))
                (vars().zip(call.depth..)).for_each(|(it, to)| _ = m.send(&mut by, it.val, to));
                (vars.iter().rev()).fold(body, |t, &x| self.lam(Some(x), t))
                (vars.iter().rev()).try_fold(end, |cod, &x| {
                // (each use of a path that is turned, or noted with other ends, is a use of the path itself)
                0 => t,
                _ => (self.s.tc.m).substitute(t, &|m, ix| match ix.checked_sub(n) {
                Bound::Binder => Slot::Bound,
                Bound::For(p) => {
                continue;
                if (1..long).contains(&its) {
                if let Node::Rec(labels, fields) = self.node(self.bare(t)) {
                if let Pf::At(q, ..) | Pf::Sym(q) = self.is(p) {
                if of == Of::Untold || self.s.proofs.row(*body).of != Of::Untold =>
                if self.s.has_a_private_field(ty) {
                it = self.marked(AS, &[of, it]);
                let (f, all) = (self.s.refutation(which), self.all(&all)?);
                let (vars, end) = (vars.clone(), self.type_of(Typed::Proof(*body))?);
                let [of, a, b] = [self.type_of_ends(a, b)?, self.term(a)?, self.term(b)?];
                let all = self.all(&all)?;
                let all = self.all(&all)?;
                let asks = matches!(terms.node(c), Node::Con(..) | Node::Rec(..))
                let atoms = (it.atoms.iter().map(|&x| self.term(N(x)))).collect::<Try<Vec<_>>>()?;
                let body = self.here(t, Typed::Proof(body));
                let body = self.under(Some(slot), t);
                let dst = call.depth + named.len() as u32;
                let fits = self.s.bound_in(call).iter().all(|x| own.contains(x));
                let goal = self.value(goal, Val::NONE)?;
                let it = self.row(it)?;
                let it = write::equal(s.tc, &mut s.kit, &s.of_numbers.exs, a, b);
                let its = if fits { weight(self, call) } else { 0 };
                let level = self.level_of(goal)?;
                let mut by = Ren {
                let no = self.row(q)?;
                let of = match asks {
                let s = &mut *self.s;
                let src = vars().fold(call.depth, |src, it| src.max(it.level + 1));
                let stamp = if named.is_empty() { 0 } else { m.stamp() };
                let t = self.row(body)?;
                let t = self.row(r)?;
                let t = self.stated(t, Typed::Proof(r))?;
                let ty = self.s.tc.own_type(v);
                let ty = self.s.type_head(it);
                let ty = self.s.type_of(n);
                let ty = self.value(self.s.proofs.var(x).ty, Val::NONE)?;
                let v = self.s.tc.m.eval_in(at, t);
                let vars = (vars.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
                let vars = || named.iter().map(|&x| vars.var(x));
                named.extend(self.s.bound_in(ty));
                Of::Path(a, _) => self.s.type_of(a).some().map(Typed::Beside),
                Of::Type(ty) => Some(Typed::Beside(ty)),
                Of::Untold => None,
                Ok(self.path_type(of, a, b))
                return false;
                return match ty {
                self.app(f, &all)
                self.app(it.term, &atoms)
                self.by_cases((empty, no), (goal, level), (0, 0), &|_, _, _| None)?
                self.chain(&[p])?
                self.mk(Node::Con(c, &all))
                self.mk(Node::Proj(t, label))
                self.mk(Node::Rec(labels, &all))
                self.moved(path, it, &|_, t| Ok(t))?
                self.part_out(p);
                self.s.toil(1);
                self.text(c, of, (at, with))
                self.typed.entry(it).or_insert(Typed::In(at, t));
                self.typed.entry(it).or_insert(Typed::Written(ty));
                self.value(shown, ty)?
                t = self.mk(Node::Let(ty, it, body));
                todo.extend(terms.kids(t).filter(|it| it.1 == 0).map(|it| it.0));
                true
                }
                }
                }
                }
                }
                })
                }),
                };
                };
                };
            && !matches!(self.s.head(n), Head::Con(_));
            && !terms.hole(t)
            && (!built || shown != val && self.may_be_under(n, most))
            && (1..HEAVY).contains(&weight(self, val))
            && (1..most).contains(&weight(self, val));
            && [of, from, to].iter().all(|&it| !terms.mentions(it, 0, 1))
            && [zero, one] == self.often[2..4]
            && self.may_be_under(n, HEAVY)
            && self.uses[&body] == 1
            && shown != val
            && terms.weight(t) >= HEAVY
            && vars.len() + more.len() <= args.len()
            (_, &Pf::Term(n)) => self.type_of_term(n),
            (_, Pf::Apart(_) | Pf::Refuted(..)) => Ok(self.s.kit.bottom.1),
            (_, View::App(g, _)) => m.eval_in(at, f) == g,
            (Node::Data(..), View::Data(..)) | (Node::Record(..), View::Record(..)) => true,
            (Node::Def(d, _), View::Call(e, ..) | View::Rigid(e, ..)) => d == e,
            (of, Pf::Lam(_, vars, body))
            (Of::Path(a, b), _) => {
            (Of::Type(ty), _) => self.value(ty, Val::NONE),
            (vars, body) = (Vec::new(), f);
            *uses += 1;
            0
            4 * long.min(32)
            [Node::Zero, Node::One, Node::Var(0), Node::Var(base + 1)].map(|it| self.tc.mk(it));
            _ => Err(untold()),
            _ => false,
            _ => false,
            _ => false,
            _ => None,
            _ => self.s.tc.m.infers(t),
            _ => t,
            body = *inner;
            false => self.stated_row(body)?,
            false => t,
            false => Val::NONE,
            first,
            for call in calls {
            if *uses > 1 && !self.always.contains(&p) {
            if let Head::Rec(_) = self.s.head(it) {
            if let Some(ty) = self.type_of_cases(t, &args, with) {
            if parts.len() > left || matches!(self.s.head(it), Head::Unread(_)) {
            if slot != it {
            if terms.weight(t) > 4 && self.in_values.insert(t) {
            if ty != Val::NONE {
            if ty == Val::NONE {
            it
            it
            left -= parts.len();
            let (by, at) = self.renamings.entry(named.clone()).or_insert_with(|| {
            let (call, m, vars) = (self.s.call.cx, &mut *self.s.tc.m, &self.s.proofs);
            let (t, at) = (m.read_at(by, v, ty, by.src).map_err(|_| untold())?, *at);
            let (ty, name) = (it.ty, it.name);
            let [of, from, to] = [(of, Val::NONE), (from, ty), (to, ty)].map(one);
            let [of, from, to] = [of, from, to].map(out);
            let args = Vec::from_iter(args.iter().map(|&x| self.loosened(x, with)));
            let built = matches!(m.node(t), Node::Con(..) | Node::Rec(..));
            let head = self.loosened(f, with);
            let is = match it.is {
            let it = self.app(head, &args);
            let it = self.s.proofs.var(x);
            let kids = (terms.children(t).iter().enumerate().map(one)).collect::<Try<Vec<_>>>();
            let mut it = self.s.tc.m.out().remake(t, &kids?);
            let mut named = self.s.bound_in(v);
            let one = |(it, ty)| self.text(it, ty, (at, with));
            let one = |(k, &c)| {
            let out = |it| (self.s.tc.m).substitute(it, &|m, ix| m.out().var(ix - 1));
            let own = self.s.bound_in(shown);
            let parts = self.s.fields(it);
            let slot = self.variable(x)?;
            let slots = (named.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
            let t = self.text(t, ty, (at, &slots))?;
            let t = self.unrooted(t);
            let ty = self.s.tc.m.eval_in(at, of);
            let uses = self.uses.entry(p).or_default();
            long
            m.function(whole)
            named.dedup();
            named.sort_unstable();
            Node::App(..) | Node::Proj(..) => terms.cases(t).is_none(),
            Node::Con(..) | Node::Rec(..) => ty != Val::NONE,
            Node::Let(..) => false,
            Node::Prim(AS, &[_, it, _]) => it,
            Node::Prim(mark, _) => mark == PATH,
            None => {
            one,
            Pf::Absurd(q, empty, goal) => {
            Pf::Along(_, all, _) => all.iter().map(|it| it.1).collect(),
            Pf::Apart(q) => self.apart(q)?,
            Pf::App(f, all) => [&[*f], &all[..]].concat(),
            Pf::App(f, args) => self.applied(f, &args)?,
            Pf::At(q, ..) => self.row(q)?,
            Pf::Cases(it) => it.each.iter().map(|it| it.body).chain([it.on]).collect(),
            Pf::Cases(it) => self.cases(&it)?,
            Pf::Con(c, all) => {
            Pf::Field(p, _) | Pf::Apart(p) | Pf::Absurd(p, ..) => vec![*p],
            Pf::Lam(_, vars, body) => {
            Pf::Moved(_, it) => self.rows.get(&it) == Some(&t),
            Pf::Moved(p, q) => vec![*p, *q],
            Pf::Moved(path, it) => {
            Pf::Proj(p, _) | Pf::Lam(.., p) | Pf::At(p, ..) | Pf::Sym(p) => vec![*p],
            Pf::Proj(r, label) => {
            Pf::Rec(_, all)
            Pf::Rec(labels, all) => {
            Pf::Refl(_) | Pf::Sym(_) | Pf::Along(..) | Pf::Line(..) | Pf::Field(..) => {
            Pf::Refuted(which, all) => {
            Pf::Same(a, b) => {
            Pf::Term(_) | Pf::Val(..) | Pf::Rec(..) | Pf::Con(..) | Pf::At(..) | Pf::Proj(..) => {
            Pf::Term(_) | Pf::Val(..) | Pf::Tm(_) | Pf::Refl(_) | Pf::Same(..) => Vec::new(),
            Pf::Term(n) => self.term(n)?,
            Pf::Tm(t) => self.unrooted(t),
            Pf::Trans(all) => self.chain(&all)?,
            Pf::Val(v, ty) => self.value(v, ty)?,
            return (self.s).type_of_field(if built { ty } else { Val::NONE }, whole, k);
            return match n {
            return None;
            return None;
            return Ok(known);
            return Ok(self.loosened(t, with));
            return Ok(self.path_type(of?, from?, to?));
            return Ok(self.s.kit.nat.1);
            return Ok(t);
            return self.s.node(n).val;
            return Val::NONE;
            return val;
            root = self.s.kid(root, 0);
            self.loosened(end, with),
            self.s.tc.app(former, &args[..params]),
            self.s.tc.m.meter.enters();
            self.s.tc.m.meter.leaves();
            self.s.tc.m.out().var(self.base + 2 + x.0)
            self.s.toil(1);
            self.s.toil(1);
            self.slots[1 + x.0 as usize] = (is, name);
            self.stands_in_a_value(t);
            self.tc.mk(Node::Eq(i, one)),
            self.tc.mk(Node::Eq(i, zero)),
            self.typed.entry(t).or_insert(Typed::Proof(p));
            self.typed.insert(t, Typed::Term(n));
            slot_of uses parted always rows values renamings texts holes lines
            Some(t) => t,
            t
            t = self.here(t, Typed::Proof(body));
            texts_of_lines loose_calls applied in_values functions typed goals free
            todo.extend(parts);
            todo.extend(self.is(p).rows());
            true => m.along(f, args.to(k - 1), true),
            true => self.row(body)?,
            true => self.s.tc.m.rewrite(t, &mut |_, _, _| None),
            Typed::Beside(ty) => return self.universe_of(ty),
            Typed::In(at, t) => {
            Typed::Of(ty) => return self.value(ty, Val::NONE),
            Typed::Of(ty) => Some(Typed::Beside(ty)),
            Typed::Proof(p) => match self.s.proofs.row(p).of {
            Typed::Proof(p) => p,
            Typed::Term(n) => return self.type_of_term(n),
            Typed::Written(ty) => return Ok(ty),
            vars.extend(more.iter().copied());
            weight(self, shown)
            Writer { s: self, base, slots, often, }
            zero,
            {
            | Pf::Con(_, all)
            | Pf::Line(.., all) => all.to_vec(),
            | Pf::Refuted(_, all)
            | Pf::Trans(all)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !self.parted.contains_key(&p) {
            } else if let Some(of) = self.short_type(ty) {
            });
            },
            };
            };
            };
        (written.len() == shared as usize && !terms.mentions(end, 0, 1)).then_some(())?;
        );
        // (a match that a call has left is written as the call)
        // (a short value fits each type at which it stands, and a call to it has just one)
        // (the cases of a long match are the same in many lines, of which each has another subject)
        // (the text may have computed, if its head is a `let`)
        ];
        done
        for (&x, &it) in vars.iter().zip(given).rev() {
        if !a_value || self.infers(t) {
        if (0..vars.len()).filter(anew).any(captures) {
        if built
        if let Head::Var(..) = self.s.head(root) {
        if let Node::Ext(1, of, &[[zero, from], [one, to]]) = terms.node(t)
        if let Some(&known) = self.rows.get(&p) {
        if long >= HEAVY {
        if rest.is_empty() {
        if self.infers(t) {
        if self.infers(t) {
        if self.s.is_a_number(n) {
        if short { val } else { shown }
        if terms.weight(t) < HEAVY || !goes_in || terms.hole(t) || terms.loose(t) == 0 {
        it
        it?
        ix.checked_sub(self.base + 1)
        kept!(self.loose_calls, key, {
        let (args, mut vars, mut body) = (self.all(args)?, Vec::new(), f);
        let (base, goal) = (self.call.cx.depth, self.call.goal);
        let (dom, end) = (
        let (f, args) = if same {
        let (given, rest) = args.split_at(vars.len());
        let (m, (f, written)) = (&mut *self.s.tc.m, terms.app(t)?);
        let (mut shown, val, terms) = (self.s.shown(n), self.s.node(n).val, self.s.tc.m.terms);
        let (mut todo, mut left) = (vec![n], 2 * usize::from(weight));
        let (mut todo, terms) = (vec![t], self.s.tc.m.terms);
        let (n, terms) = (with.len() as u32, self.s.tc.m.terms);
        let (named, terms) = (self.value(ty, Val::NONE)?, self.s.tc.m.terms);
        let (Node::App(f, _), view) = (m.node(t), m.view(whole)) else {
        let (Some((f, args)), true) = (terms.app(t), long && n > 0) else {
        let (whole, ty, all) = (m.eval_in(at, t), m.force(ty), m.terms.children(t));
        let [zero, one, i, first] =
        let a_call = terms.weight(named) > 4 && terms.def(terms.head_of(named)).is_some();
        let a_value = match self.is(p) {
        let anew = |k: &usize| slots[*k] != args[*k];
        let body = self.under(slot, body);
        let built = matches!(self.s.head(n), Head::Rec(_) | Head::Con(_));
        let call = (self.shows_cases(t)).then(|| self.calls_of(n).first().copied());
        let calls = self.s.terms.calls.get(&n).cloned().unwrap_or_default();
        let captures = |k: usize| args[k + 1..].iter().any(|&it| self.names(it, slots[k]));
        let cod = self.under(None, cod);
        let done = self.written_so(p);
        let end = m.substitute(end, &|m, ix| m.out().var(ix - 1));
        let former = m.reference(Node::Data(d, sort, levels));
        let goes_in = match terms.node(t) {
        let head = (a_call.then(|| self.s.tc.a_look(100, |tc| tc.m.force(ty)))).flatten();
        let i = self.s.tc.m.name("i");
        let it = self.marked(HERE, &[body, own]);
        let it = within(self, |w| w.s.tc, A_TYPE, |w| w.value(ty, Val::NONE).ok());
        let key = (t, n, Vec::from_iter(named.map(|it| *it.0)));
        let levels = m.levels(terms.levels(levels).split_last()?.1);
        let long = terms.weight(t) == u8::MAX && !terms.hole(t);
        let loose = w.here(loose, Typed::Of(goal));
        let loose = w.row(p)?;
        let m = &mut *self.s.tc.m;
        let mask = terms.mask(t);
        let met = self.s.tc.met_a_bound;
        let most = if self.s.is_a_number(n) {
        let mut long = if shown == val && calls.is_empty() {
        let mut root = n;
        let mut t = self.app(t, rest);
        let mut todo = vec![first];
        let mut w = and_defaults! {
        let named = (with.iter().rev().zip(0..)).filter(|it| mask >> it.1.min(63) & 1 == 1);
        let Node::Elim(d, sort, levels, shared, 0) = terms.node(f) else {
        let Node::Lam(_, end) = terms.node(*written.get(params + sort as usize)?) else {
        let often = [
        let open = head.and_then(|it| self.value(it, Val::NONE).ok());
        let outer = std::mem::take(&mut self.tc.m.leaves_matches);
        let own = self.s.tc.m.nat_node(self.goals.len() as u64);
        let p = match it {
        let params = m.data(d).params.len();
        let row = self.s.proofs.row(p);
        let same = match (m.node(f), view) {
        let short = long >= HEAVY
        let shown = self.shortest(n);
        let slot = slot.unwrap_or(self.often[4]);
        let slots = (vars.iter().map(|&x| self.variable(x))).collect::<Try<Vec<_>>>()?;
        let slots = vec![(Slot::Bound, Name(0)); 1 + self.proofs.vars.len()];
        let stuck = |n| self.s.node(n).val.stuck();
        let t = (call.flatten()).map_or(Ok(t), |it| self.value(it, Val::NONE))?;
        let t = match rest.is_empty() {
        let t = match t {
        let t = self.row(p)?;
        let t = self.row_anew(p);
        let t = t?;
        let t = tells.then(|| self.value(shown, Val::NONE).ok()).flatten();
        let tells = self.s.fields(n).len() == self.s.kids(n).len()
        let terms = self.s.tc.m.terms;
        let terms = self.s.tc.m.terms;
        let ty = if self.s.tc.m.infers(t) { Val::NONE } else { ty };
        let ty = self.s.type_of(n).some().ok_or_else(untold)?;
        let ty = self.type_of(it)?;
        let weight = |w: &mut Self, v| w.value(v, Val::NONE).map_or(0, |t| terms.weight(t));
        match (row.of, &row.is) {
        match args.len() + 1 == all.len() && k > 0 {
        match it {
        match self {
        match self.node(t) {
        match self.node(t) {
        match self.s.tc.m.terms.rooted(t) {
        Ok((open.filter(|&it| terms.weight(it) < terms.weight(named))).unwrap_or(named))
        Ok(kept!(self.slot_of, x, {
        Ok(kept!(self.texts, (t, at, ty), {
        Ok(kept!(self.values, (v, ty), {
        Ok(match self.is(p) {
        Ok(self.mk(Node::The(ty, t)))
        Ok(t)
        Ok(t)
        Ok(t)
        rows.iter().map(|&p| self.row(p)).collect()
        self.a_slot(Slot::Bound, i)
        self.a_type(ty)
        self.goals.insert(it, (self.goals.len(), of));
        self.mk(Node::Lam(Binder::Term, body))
        self.mk(Node::Pi(dom, cod))
        self.mk(Node::Prim(mark, &[parts, &self.often[4..]].concat()))
        self.mk(Node::Prim(UNDER, &[slot, body]))
        self.rows.insert(p, t);
        self.s.owes(u64::from(n) / 16);
        self.s.probe();
        self.s.probe();
        self.s.probe();
        self.s.probe();
        self.s.tc.app(f, args)
        self.s.tc.m.meter.enters();
        self.s.tc.m.meter.leaves();
        self.s.tc.m.out().var(self.base + self.slots.len() as u32)
        self.s.tc.m.terms.node(t)
        self.s.tc.met_a_bound = met;
        self.s.tc.mk(node)
        self.s.toil(1);
        self.s.toil(1);
        self.slots.push((is, name));
        self.stated(t, Typed::Proof(p))
        self.tc.m.leaves_matches = outer;
        self.type_of_term(if !stuck(a) && stuck(b) { b } else { a })
        Some(self.arrow(dom, end))
        true
        w.count(p);
        w.placed(loose)
        while let Head::Proj(_) = self.s.head(root) {
        while let Pf::Lam(_, more, inner) = &self.s.proofs.row(body).is
        while let Some(it) = todo.pop() {
        while let Some(p) = todo.pop() {
        while let Some(t) = todo.pop() {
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
        } else {
        } else {
        } else {
        })
        })
        }))
        }))
        }))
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
    /// 0, 1, the faces at which the innermost dimension is one of these, and the first slot
    /// `binds_over_a_variable`
    /// A blank that shares the variables around it cannot stand beside a slot, so it is written out.
    /// A term of the call's context and so many more variables, with these terms for them.
    /// A text as a loose term. Its heavy parts, unless closed, are noted with their types, so that they may be bound.
    /// a text that tells its type, in its environment
    /// A type as a term, unless writing it takes long: a part with no type in hand stays where it stands.
    /// a type in the universe of this one
    /// A value of type `ty`, or one that tells its type.
    /// A λ that nothing else names is not applied: a `let` binds each of its variables that is not given itself.
    /// and it shows no private field.
    /// by a binder of the proof
    /// congruences as they are written, and those that are written out wherever they stand
    /// eliminators at closed methods
    /// For an eliminator at its methods, with no index and into a constant type: its type, so that it may be bound.
    /// for each body marked `HERE`: its number, and what tells its type
    /// how often each row is named
    /// it stands for this term
    /// Its parts are few enough for a text of that weight, and all are read, so that writing its head form computes nothing more;
    /// long applications, by the terms for the variables that they name
    /// much longer) or is a field of a variable. Such a form meets each spelling of the term with no search.
    /// Notes the text and its parts, since a type may depend on what they are.
    /// paths that are applied at a dimension
    /// the depth of the call's context
    /// The proof of the call's goal, as a term of its context.
    /// The rows that it names.
    /// The slot of this index, if it is one. The first is bound by nothing; the search's variables follow, in their order.
    /// The term in a form whose type the kernel infers.
    /// The term without a mark `AS`.
    /// The term's value as it was met, or the shortest call that computed to it, unless its head form is shorter (for a number: not
    /// The type at which child `k` of the text stands. `ty` is that of the text, if it does not tell it.
    /// The type by its name, unless what that stands for is seen to be shorter.
    /// the type itself, as a loose term
    /// The type of a path's ends, from the one that is stuck if the other is not.
    /// the variable for each part of a line, by its place; how a line is written, by its end and the parts that move; its text, with
    /// What tells the type of its type.
    always: Set<P>,
    applied: Set<Tm>,
    base: u32,
    Beside(Val),
    Bound,
    fn a_dimension(&mut self) -> Tm {
    fn a_slot(&mut self, is: Slot, name: Name) -> Tm {
    fn a_type(&mut self, ty: Val) -> Try<Tm> {
    fn all(&mut self, rows: &[P]) -> Try<Vec<Tm>> {
    fn app(&mut self, f: Tm, args: &[Tm]) -> Tm {
    fn applied(&mut self, f: P, args: &[P]) -> Try<Tm> {
    fn arrow(&mut self, dom: Tm, cod: Tm) -> Tm {
    fn as_a_type(&mut self, it: Typed) -> Option<Typed> {
    fn bare(&self, t: Tm) -> Tm {
    fn count(&mut self, first: P) {
    fn here(&mut self, body: Tm, of: Typed) -> Tm {
    fn infers(&self, t: Tm) -> bool {
    fn lam(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
    fn loosened(&mut self, t: Tm, with: &[Tm]) -> Tm {
    fn marked(&mut self, mark: u32, parts: &[Tm]) -> Tm {
    fn may_be_under(&mut self, n: N, weight: u8) -> bool {
    fn mk(&mut self, node: Node) -> Tm {
    fn node(&self, t: Tm) -> Node<'_> {
    fn row(&mut self, p: P) -> Try<Tm> {
    fn row_anew(&mut self, p: P) -> Try<Tm> {
    fn short_type(&mut self, ty: Val) -> Option<Tm> {
    fn shortest(&mut self, n: N) -> Val {
    fn slot(&self, ix: u32) -> Option<u32> {
    fn stands_in_a_value(&mut self, t: Tm) {
    fn stated(&mut self, t: Tm, it: Typed) -> Try<Tm> {
    fn stated_row(&mut self, p: P) -> Try<Tm> {
    fn term(&mut self, n: N) -> Try<Tm> {
    fn text(&mut self, t: Tm, ty: Val, (at, with): (Scope, &[Tm])) -> Try<Tm> {
    fn type_of(&mut self, it: Typed) -> Try<Tm> {
    fn type_of_cases(&mut self, t: Tm, args: &[Tm], with: &[Tm]) -> Option<Tm> {
    fn type_of_child(&mut self, t: Tm, k: usize, ty: Val, at: Scope) -> Val {
    fn type_of_ends(&mut self, a: N, b: N) -> Try<Tm> {
    fn type_of_term(&mut self, n: N) -> Try<Tm> {
    fn under(&mut self, slot: Option<Tm>, body: Tm) -> Tm {
    fn unrooted(&mut self, t: Tm) -> Tm {
    fn value(&mut self, v: Val, ty: Val) -> Try<Tm> {
    fn variable(&mut self, x: V) -> Try<Tm> {
    fn written_so(&mut self, p: P) -> Try<Tm> {
    For(Tm),
    free: place::Free,
    functions: Map<(Val, Tm, (u32, usize)), Tm>,
    goals: Map<Tm, (usize, Typed)>,
    holes: Map<(N, usize), Val>,
    In(Scope, Tm),
    in_values: Set<Tm>,
    lines: Map<(Val, N, Vec<(N, Val, N)>), Val>,
    loose_calls: Map<(Tm, u32, Vec<Tm>), Tm>,
    Of(Val),
    often: [Tm; 5],
    parted: Map<P, Pf>,
    Proof(P),
    pub fn rows(&self) -> Vec<P> {
    pub fn written(&mut self, p: P) -> Try<Tm> {
    renamings: Map<Vec<V>, (Ren, Scope)>,
    rows: Map<P, Tm>,
    s: &'w mut Search<'c, 'a, 'h>,
    slot_of: Map<V, Tm>,
    slots: Vec<(Slot, Name)>,
    Stop::Outside(Outside::TypeNotTold)
    Term(N),
    texts: Map<(Tm, Scope, Val), Tm>,
    texts_of_lines: Map<(Val, usize), (Tm, bool)>,
    typed: Map<Tm, Typed>,
    uses: Map<P, u32>,
    values: Map<(Val, Val), Tm>,
    Written(Tm),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The marks of the nodes that only loose terms have. Each names a slot, the first if no other, so that it is seen to be loose.
//!
//! From the graph of a proof to a term.
//! index past that context that stays the same under every binder of the proof. So equal parts are one node wherever they stand.
//! place.rs binds those that are repeated, and turns slots into variables.
//! The term is first built *loosely*: as a term of the call's context, in which a variable that the proof binds is a *slot*, an
/// [body, number]: the body of a run of binders, whose type may be known
/// [slot, body]: the body under a binder
/// [type, start, end]: a path type
/// [type, value]: a value that does not tell its type
/// From so many nodes on, the parts of a value are looked at one by one.
/// The steps in which to write the type of such a part.
/// What tells the type of a loose term, so that a `let` may bind it.
const A_TYPE: u64 = 5_000;
const AS: u32 = 2;
const HEAVY: u8 = 12;
const HERE: u32 = 3;
const PATH: u32 = 1;
const UNDER: u32 = 0;
enum Slot {
enum Typed {
fn untold() -> Stop {
impl Pf {
impl Search<'_, '_, '_> {
impl Writer<'_, '_, '_, '_> {
mod cases;
mod paths;
mod place;
struct Writer<'w, 'c, 'a, 'h> {
use antt_values::{Binder, Map, Name, Node, Ren, Scope, Set, Tm, Val, View};
use crate::omega::write;
use crate::tc::within;
use super::proof::{Bound, Of, P, Pf, V};
use super::terms::{Head, N};
use super::told::Outside;
use super::trail::and_defaults;
use super::trail::kept;
use super::{Search, Stop, Try};
}
}
}
}
}
}
}
