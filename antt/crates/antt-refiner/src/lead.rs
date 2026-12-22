




































                                _ => y,
                                Leads::Down => found[0],
                                Leads::Down if w.own.contains(&found[0]) => any,
                                near.unwrap_or_else(|| self.leads_if(w, [&[y], &[x]], true));
                            all.push(match leads {
                            down |= leads == Leads::Down;
                            found.push(self.m.make(kind, of.tag(), aux, own, all));
                            leads != Leads::Aside
                            let (kind, aux) = (self.m.kind(of), self.m.aux(of));
                            let (leads, found) =
                            let is = self.m.is_one_more(literal, x);
                            let near = self.found_by_nodes(w, [&[y], &[x]], false);
                            let own = of.flags() & (SYM | META);
                            more.iter().try_fold(v, |f, _| self.applied_once_more(w, f))
                            self.alike(w, f, v).then_some(())?;
                            true
                            w.keeps((literal, x), is)
                            w.made.extend(found.last().filter(|&&made| made != it));
                            });
                        (Some((Node::Data(d, sort, lv.levels()), lv)), args)
                        (Some((Node::Def(d, lv.levels()), lv)), args)
                        all.truncate(all.len() - xs.len());
                        at.is_none()
                        break;
                        each && down && {
                        found.extend(at);
                        let (mut down, mut all) = (false, self.m.parts(of).to_vec());
                        let [xs, ys] = [it, of].map(|it| self.parts_written(w.bound, it));
                        let any = self.m.var(w.bound as usize, Val::NONE);
                        let at = forms[usize::from(!proper)..].iter().find_map(|&(f, more)| {
                        let each = xs.into_iter().zip(ys).all(|(x, y)| {
                        let f = self.m.reference(node);
                        let x = self.m.open(x);
                        let x = self.m.open(xs.get(0));
                        self.m.closed(Lenv::new(Levels::NONE, lv.held()), f)
                        self.m.same_literal(x, y)
                        w.known((literal, x)).unwrap_or_else(|| {
                        }
                        })
                        });
                        });
                    && (kind != Some(Data) || self.m.part(it, 1) == self.m.part(of, 1))
                    && kind == self.m.kind_of(of)
                    && self.alike_on(w, xs.get(k), [xs, ys].map(|it| it.get(k + 1)))
                    && self.m.header(it) == self.m.header(of)
                    && xs.iter().zip(ys.iter()).all(|(x, y)| {
                    && {
                    (Entry::Var, x) => x,
                    _ => continue,
                    _ => it,
                    _ => self.m.fresh_variable(depth, dom).1,
                    all.push(self.m.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                    cases = self.m.elim_part(cases, None);
                    earlier.push(self.m.variable(depth + step * k as u32, all[k]).1);
                    forms.push((self.m.apps(f, args.to(k).iter()), args.from(k)));
                    if !matches!(self.m.view(last), View::Var(x) if x >= w.bound) {
                    let ([phi, psi], [u, v]) = (at(self, phi, psi), at(self, u, v));
                    let [x, y] = at(self, family, its);
                    let dom = self.m.pi_dom(core);
                    let f = head.map_or(self.m.part(form, 0), |(node, lv)| {
                    let last = self.m.open(args.get(k));
                    let x = self.m.fresh_variable(depth + own.len() as u32, dom).1;
                    own.push(x);
                    return self.m.peel(Val::nat(1)).0 == c && {
                    return vec![self.m.app(v, x)];
                    self.alike(w, phi, psi) && self.alike_on(w, phi, [u, v])
                    self.alike(w, x, y)
                    self.m.deeper();
                    self.m.pi_cod(core, x)
                    sought.retain(|forms| {
                    terms.push(end);
                    Val::COF_SORT
                    Val::INTERVAL
                    View::App(_, args) => (None, args),
                    View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
                    View::Data(d, sort, lv, args) => {
                    View::Lam(Binder::Proof(_), _) => self.m.app(it, Val::STAR),
                    View::Record(r, lv, args) => (Some((Node::Record(r, lv.levels()), lv)), args),
                    }
                    }
                    }
                    }
                    });
                    });
                    });
                    };
                !is
                && (w.texts || self.m.levels_at(a) == self.m.levels_at(b))
                && (xs.iter().zip(ys.iter())).all(|(x, y)| self.alike(w, x, y));
                && faces.iter().zip(theirs).all(|(&[phi, u], &[psi, v])| {
                && partial.iter().all(|&k| self.alike_on(w, face, at(self, k)));
                && self.sides_alike(w, sides, [a, b]);
                && {
                (w.computed, w.again) = how;
                (x, y) != (a, b) && self.alike_at_sight(w, x, y)
                *all = found;
                *t = self.m.force(*t);
                .all(|&k| self.alike(w, at(self, k)[0], at(self, k)[1]))
                .into_iter()
                .iter()
                .take(2 - usize::from(heads[0] == heads[1]))
                // (a wide numeral is dear to peel)
                [(a, phi), (b, psi)].map(|(v, t)| self.m.eval_in(self.m.scope_of(v), t));
                [(a, s), (b, t)].map(|(v, t)| el.m.later_with(el.m.scope_of(v), &dims, t))
                [parts.from(1).to_vec(), self.parts_written(depth, f)].concat()
                [true, true] => [x, y].map(|it| self.m.part(it, 0)),
                [vec![parts.get(0)], parts.from(2).to_vec(), shared.to_vec()].concat()
                _ => (1, &[0, 1, 3], &[2, 4]),
                _ => [4, 4],
                _ => [x, y],
                _ => break,
                all
                at.map(|k| kept.push(gone.remove(k))).is_none()
                Box => [3, 4],
                break;
                for &(v, proper) in &here {
                for k in (0..args.len()).rev() {
                for k in 0..fields.len() {
                found.extend(is.then_some(v));
                if !matches!(self.m.view(form), View::Var(x) if x >= bound) {
                if matches!(self.m.view(literal), View::Big) {
                if self.m.kind(cases) == Cases {
                if x.tag() == Tag::Var {
                Kind::V => (0, &[0, 2], &[1, 3]),
                Kind::VIn => (0, &[0, 2], &[1]),
                left.remove(k);
                let (head, args) = match self.m.view(form) {
                let (its, ys) = self.m.peel(literal);
                let (mut earlier, mut all) = (Vec::new(), Vec::new());
                let [x, y] = [a, b].map(|v| self.as_far_as(computed, v));
                let at = gone.iter().position(|&it| self.alike(w, t, it));
                let body = self.m.app(v, x);
                let dims = self.m.run_of(&dims);
                let dims = Vec::from_iter((0..n).map(|_| dimension(self)));
                let dom = self.m.pi_dom(v);
                let f = self.m.open(parts.get(0));
                let family = self.m.family(v, dims);
                let form = if names { self.m.force(end) } else { end };
                let is = proper && self.comes_of(t, v);
                let it = self.m.open(it);
                let it = self.m.subst(it, s);
                let kind = self.m.kind_of(it);
                let mut cases = parts.get(1);
                let names = self.m.reach(end, &mut self.ends.reach) > bound;
                let of = self.as_far_as(computed, of);
                let parts = self.parts_written(w.bound, v);
                let parts = self.parts_written(w.bound, v);
                let shared = self.m.parts(cases).from(2);
                let sort = if x.tag() == Tag::Dim {
                let v = self.as_far_as(computed, v);
                let v = self.as_far_as(false, v);
                let x = match self.m.variable(depth, dom) {
                let x = self.m.fresh_variable(depth, sort).1;
                let x = self.m.var(depth as usize, Val::NONE);
                match self.m.view(it) {
                matches!(kind, Some(Con | Data | Rec | Record | Rigid))
                return its == c
                self.alike(w, xs.get(k), ys.get(k))
                self.made.extend(made);
                Some(Val::dim(depth))
                Sub => [1, 1],
                use Kind::{Con, Data, Rec, Record, Rigid};
                v = self.m.open(self.m.part(v, 0));
                vec![*self.ends.lines.entry(v).or_insert(body)]
                vec![*self.ends.lines.entry(v).or_insert(family)]
                vec![dom, self.m.pi_cod(v, x)]
                vec![self.m.app(v, x)]
                View::Pi(dom, _) if self.is_a_term(dom) => {
                View::Sub(base, ..) => base,
                work.extend(parts.into_iter().map(|it| (it, true)));
                work.extend(parts.into_iter().map(|it| (it, true)));
                }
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
                };
                };
                };
            !gone.iter().filter(|_| !within).any(|&of| {
            && (!leveled || w.texts || self.m.levels_at(a) == self.m.levels_at(b))
            && (from..xs.len()).step_by(2).all(|k| {
            && (kind != Kind::RecTy || self.m.labels(a) == self.m.labels(b))
            && (xs.into_iter().zip(ys)).all(|(x, y)| x == y || !unread && self.alike(w, x, y));
            && d == self.m.data_id(prim.dec.data)
            && let Some((v, proper)) = work.pop_front()
            && let Some(next) = self.m.taken_to(v).into_iter().find_map(Val::some)
            && seen.len() < NEAR
            && self.not_kept(w, [&end.terms, &its.terms])[0].is_empty()
            && xs.len() == ys.len()
            (_, Kind::Native) => self.m.takes_a_dimension(f).then(|| Val::dim(depth)),
            (paths, core) = (paths + 2, family);
            (self.m.view(a), self.m.view(b))
            (self.m.view(a), self.m.view(b), paths)
            (View::Lam(Binder::Cof, _), _) => Some(Val::cof_var(depth)),
            (View::Lam(Binder::Dim, _), _) | (_, Kind::Line | Kind::DimClo) => {
            (View::Lam(Binder::Term, _), _) => Some(self.m.var(depth as usize, Val::NONE)),
            (w.computed, w.again) = (false, false);
            .collect()
            .find(|&it| all[usize::from(it)].contains(&pair))
            .into_iter()
            // (a box's fourth part is for readings alone)
            // (among the parts at one depth, what is written alike is found before anything is run)
            // (its dimension, what is there everywhere, and what is there where that is 0)
            [xs[1], ys[1]] = both.map(|it| self.m.elim_part(it, sort));
            _ => None,
            _ => return None,
            _ => self.under_former([depth, 0], v),
            _ => v,
            _ => Vec::new(),
            _ if let Some(x) = self.argument_for(depth, v) => {
            again: true,
            App => {
            both.map(|it| Vec::from_iter(it.iter().map(|&v| self.m.open(v))));
            both.reverse();
            both[usize::from(others.has(k))].push(it);
            bound,
            Cases | ElimPart => {
            compared: Default::default(),
            computed,
            Con | Rec => parts.to_vec(),
            core = match self.m.view(core) {
            core = self.m.force(core);
            Data | DataPart | StuckCoe | StuckTCoe | FCoe => parts.from(2).to_vec(),
            Elim => {
            Ext if let (None, View::Ext(n, ..)) = (self.plain_path(v), self.m.view(v)) => {
            false => (Leads::Aside, found),
            false => self.m.parts(v).from(leveled.into()).to_vec(),
            for (v, _) in here.into_iter().take_while(|_| !sought.is_empty()) {
            for end in [a, b] {
            for form in heads
            for how in [(false, false), how].into_iter().skip((!computed).into()) {
            form = self.m.force(core);
            form = self.m.force(parts.get(0));
            forms
            found.push(x);
            if !rest.is_empty() && seen.insert(v) {
            if let (true, View::Con(c, xs)) = (Machine::is_literal(literal), self.m.view(other)) {
            if let Some((Leads::Down | Leads::Level, found, made)) = found {
            if let Some(k) = left.iter().position(|&at| is(self, t, at)) {
            if runs && kept.is_none() {
            kept = kept.or_else(|| gone.iter().position(|&it| self.comes_of(*t, it)));
            kept.map(|k| found.push(gone.remove(k))).is_none()
            kind == Kind::Ext && self.plain_path(a).is_some() && self.plain_path(b).is_some();
            let (r, all, partial): (_, &[_], &[_]) = match kind {
            let [at_a, at_b] = [a, b].map(|f| self.m.app(f, x));
            let [front, sides] = match kind {
            let [phi, psi] =
            let [whole, step] = self.m.taken_to(of);
            let [x, y] = both.map(|it| {
            let [x, y] = match delays {
            let at = |el: &mut Self, s, t| {
            let at = |el: &Self, k| [a, b].map(|it| el.m.part(it, k));
            let both = [xs[1], ys[1]].map(|it| self.m.elim_part(it, None));
            let delays = [x, y].map(|it| self.m.kind_of(it) == Some(Kind::Delay));
            let dims = Vec::from_iter((level..level + n).map(Val::dim));
            let face = self.m.cof_eq(self.m.part(a, r), Val::ZERO);
            let head = self.m.stuck_head(f);
            let heads = [self.m.open(t), self.as_far_as(false, t)];
            let here = Vec::from_iter(here.filter(|it| seen.insert(*it)));
            let here = work.drain(..).map(|(v, proper)| (self.m.open(v), proper));
            let how = (computed, w.again);
            let it = self.as_far_as(computed, forms[0].0);
            let mut forms = vec![(t, Run::EMPTY)];
            let mut kept = gone.iter().position(|&it| runs && self.alike(w, *t, it));
            let runs = computed && t.waits();
            let same = (n, faces.len()) == (m, theirs.len())
            let same = self.alike(w, at_a, at_b);
            let same = self.alike_part_by_part(w, a, b);
            let Some(next) = (step.some().filter(|_| whole != it)).or(whole.some()) else {
            let sort = (self.m.part(both[0], 1) != self.m.part(both[1], 1)).then(|| self.m.aux(a));
            let t = self.m.open(t);
            let ty = self.m.force(ty);
            let ty = self.m.type_of(f);
            let v = self.m.open(v);
            made: self.made.clone(),
            made: Vec::new(),
            made: Vec::new(),
            matches!(self.m.view(ty), View::Pi(dom, _) if self.is_a_term(dom)).then_some(())?;
            of = self.m.open(next);
            others,
            others: Vec::new(),
            own = true;
            own,
            own: own.to_vec(),
            own: self.own.clone(),
            paths,
            paths: 0,
            Proj | ExtApp | OutS | InS | ExtLam | Sub => vec![parts.get(0)],
            Record | RecordPart | PathCon | PathConPart | Rigid => parts.from(1).to_vec(),
            rest.retain(|&t| {
            rest.retain(|&t| {
            return (0..front).all(|k| self.alike(w, self.m.part(a, k), self.m.part(b, k)))
            return (f, xs.len()) == (g, ys.len())
            return (Leads::Aside, found);
            return (Leads::Level, found);
            return all
            return false;
            return None;
            return same;
            return same;
            return self.alike(w, phi, psi) && self.alike_on(w, phi, [a, b]);
            return self.m.same_literal(a, b);
            return vec![known];
            return Vec::new();
            return w.texts || self.m.solved_level(k) == self.m.solved_level(l);
            return x == y || w.bound <= x.min(y) && x.max(y) < COMPARED;
            self.alike(w, x, y)
            self.has_weight(w, head).then_some(())?;
            self.leads_if(w, both, false)
            self.m.meter.walk(1);
            Some(Kind::Cases) if a != b => self.m.elim_part(v, None),
            StuckHCom | FHCom | HComType => parts.to(4).from(2).to_vec(),
            terms,
            terms: self.others.clone(),
            texts: false,
            true => (Leads::Down, found),
            true => self.under_former([level, 1], v),
            under: 0,
            v = self.m.open(next);
            v.waits() && v.tag() != Tag::Call
            View::App(_, args) => (None, args),
            View::Call(f, _, xs) | View::Rigid(f, _, xs),
            View::Call(g, _, ys) | View::Rigid(g, _, ys),
            View::Data(d, sort, _, args) => (Some(Key::Data(d.0, sort)), args),
            View::Ext(..) if let Some(parts) = self.plain_path(v) => parts.into(),
            View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
            View::Record(r, _, args) => (Some(Key::Record(r.0)), args),
            View::RecTy(_, fields) => {
            View::Rigid(d, _, args) => (Some(Key::Def(d.0)), args),
            w.computed = computed;
            w.computed = runs;
            w.keeps((a, b), same)
            w.under += 1;
            w.under += n;
            w.under -= 1;
            w.under -= n;
            while v.waits() && matches!(self.m.kind(v), Kind::Proj | Kind::App) {
            {
            |f: Val| f.stuck() || matches!(self.m.kind(f), Kind::DataPart | Kind::RecordPart);
            || again && (a.waits() || b.waits()) && {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            });
            });
            };
            };
            };
            };
            };
            };
        !v.waits() && !matches!(self.m.view(v), View::Var(x) if x >= w.bound)
        &mut self,
        (!f.waits() && !w.made.contains(&f)).then_some(())?;
        (!rest.iter().any(|t| w.own.contains(t))).then_some(())?;
        (constant && ends).then(|| [family, a, b].map(|t| at(Val::ZERO, t)))
        (f.neutral() || f.tag() == Tag::Lam && !a_line).then(|| self.m.app(f, any))
        (leads, found, std::mem::take(&mut w.made))
        (rest.is_empty() && !gone.is_empty()).then_some((Leads::Down, found))
        (w.computed, w.again) = (computed, again);
        // (a look-up's variable is below the same terms as one of the premise's)
        // (a variable of the premise's may be one node with a variable of the goal's)
        // (the call of a name with no body may have been run)
        // (the cases may have been written at another sort, and are dear to write out)
        // (the header of a path's λ holds the name of its dimension)
        // (to run the parts of an elimination that waits is to run it once more at each level)
        // (two dimensions are not taken for one, on which a face may hold)
        // (what is kept as it is written is not run for the others)
        // (what it holds may have a value on a face alone)
        // a term may be found without the premise's variables at its end
        // of two with one head that is smaller whose arguments are
        [gone, rest, kept]
        [true, false]
        ] = [a, b].map(|it| self.m.view(it))
        all.map(|&at| if it.own.contains(&at) { Val::STAR } else { at })
        all[usize::from(same)].insert(pair);
        both: [&[Val]; 2],
        computed: bool,
        core = path;
        end.terms.len() == its.terms.len()
        for &t in &it.terms {
        for (all, found) in [&mut self.terms, &mut self.others].into_iter().zip(found) {
        for (k, it) in args.iter().enumerate() {
        for [literal, other] in [[a, b], [b, a]] {
        for runs in [false, true].into_iter().take(1 + usize::from(computed)) {
        for x in rest.extract_if(.., |t| t.tag() == Tag::Var && self.m.aux(*t) >= w.bound) {
        if a == b || a.tag().min(b.tag()) <= Tag::Lit {
        if both[0].is_empty() {
        if eliminates(a) || eliminates(b) {
        if f.neutral() {
        if gone.is_empty() && rest.is_empty() && !own || light && within {
        if kind != other || kind == Kind::Native || !told {
        if kind == Kind::Elim && xs[1] != ys[1] && self.alike(w, xs[0], ys[0]) {
        if let (View::Data(d, .., parts), Some(prim)) = (self.m.view(form), self.sees.prim())
        if let (View::Ext(n, family, faces), View::Ext(m, its, theirs), false) =
        if let (View::Lam(Binder::Proof(phi), _), View::Lam(Binder::Proof(psi), _)) =
        if let (View::Type(k), View::Type(l)) = (self.m.view(a), self.m.view(b)) {
        if let (View::Var(x), View::Var(y)) = (self.m.view(a), self.m.view(b)) {
        if let [
        if let HCom | StuckHCom | FHCom | HComType | Cap | Box | Sub = kind {
        if let Kind::V | Kind::VIn | Kind::VProj = kind {
        if let Some(&known) = self.ends.lines.get(&v) {
        if let Some(x) = x.filter(|_| x == y || takes(b)).or(y.filter(|_| takes(a))) {
        let ([gone, mut rest, mut found], computed) = (self.not_kept(w, both), w.computed);
        let (computed, again) = (w.computed, w.again);
        let (kind, other) = (self.m.kind(a), self.m.kind(b));
        let (leads, found) = self.found_by_nodes(w, both, computed).unwrap_or_else(|| {
        let (mut core, mut own) = (self.m.force(ty), Vec::new());
        let (mut gone, computed) = (both[0].to_vec(), w.computed);
        let (mut kept, mut rest): (Vec<_>, _) = all.into_iter().partition(|t| w.own.contains(t));
        let (mut terms, mut paths, mut form) = (Vec::new(), u32::from(path != core), path);
        let (of, args) = match self.m.view(form) {
        let [a, b] = [a, b].map(|v| match self.m.kind_of(v) {
        let [a, b] = [a, b].map(|v| self.m.open(v));
        let [all, others] = apart.unwrap_or([vec![core], Vec::new()]);
        let [mut gone, mut rest] =
        let [mut xs, mut ys] = [a, b].map(|v| match binds {
        let [x, y] = [a, b].map(|f| self.argument_for(level, f));
        let [xs, ys] = [a, b].map(|v| self.m.parts(v));
        let a_line = (self.argument_for(w.bound, f)).is_some_and(|x| x.tag() != Tag::Var);
        let all = &mut self.compared[usize::from(self.computed)][usize::from(self.again)];
        let all = &self.compared[usize::from(self.computed)][usize::from(self.again)];
        let all = (found.iter().filter(|_| !left.is_empty())).chain(made);
        let all = gone.iter().filter(|_| !sought.is_empty());
        let all = Vec::from_iter(both[1].iter().map(|&t| self.m.open(t)));
        let any = self.m.var(w.bound as usize, Val::NONE);
        let apart = self.arguments_apart(core).filter(|_| paths == 0);
        let binds = paths || matches!(kind, Kind::Pi | Kind::RecTy);
        let both = both.map(|it| &it.terms[..]);
        let bound = u32::from(binds) * xs.len() as u32;
        let constant = [family, a, b].iter().all(|&t| !self.m.names_inner(t, 1));
        let dimension = |el: &mut Self| el.m.fresh_variable(depth, Val::INTERVAL).1;
        let ends = at(Val::ZERO, phi) == Val::TOP && at(Val::ONE, psi) == Val::TOP;
        let f = self.as_far_as(w.computed, f);
        let is = |el: &mut Self, t, at| el.comes_of(t, at) || el.comes_of(at, t);
        let kind = self.m.kind_of(v);
        let level = COMPARED + w.under;
        let leveled = !binds && self.m.has_lenv(a);
        let light = own && !gone.iter().any(|&t| self.has_weight(w, t));
        let mut at = |r, t| self.m.eval_with(scope, &[r], t);
        let mut both = [Vec::new(), Vec::new()];
        let mut eliminates = |mut v: Val| {
        let mut found = Vec::new();
        let mut left = found.to_vec();
        let mut own = both[1].iter().any(|&t| w.own.contains(&self.m.open(t)));
        let mut seen = Set::default();
        let mut seen = Set::default();
        let mut sought = Vec::from_iter(rest.into_iter().map(|t| {
        let mut v = if computed { self.m.force(v) } else { v };
        let mut work = Vec::from_iter(all.map(|&it| (it, false)));
        let mut work = VecDeque::from_iter(gone.iter().map(|&it| (it, false)));
        let others = of.map_or(BitSet::NONE, |of| self.others_of(of.word()).clone());
        let parts = self.m.parts(v);
        let path = self.path_in(core).unwrap_or(core);
        let paths =
        let phi = self.m.force(phi);
        let same = !(binds && xs.is_empty())
        let scope = self.m.scope_of(ty);
        let Some(kind) = kind.filter(|_| v.tag() > Tag::Lit && !v.waits()) else {
        let takes =
        let told = binds || kind == Kind::ExtLam || self.m.header(a) == self.m.header(b);
        let unread = !binds && (kind.is_closure() || kind == Kind::Delay);
        let v = self.as_far_as(w.computed, v);
        let View::Ext(1, family, &[[phi, a], [psi, b]]) = self.m.view(ty) else {
        let w = &mut Walk::new(bound, &both[1].own, false);
        let w = &mut Walk::new(cx.depth(), &[], false);
        let w = &mut Walk::new(depth, &its.own, true);
        let written = self.alike_at_sight(w, a, b);
        loop {
        match (self.m.view(f), self.m.kind_of(f)?) {
        match kind {
        match self.m.view(v) {
        match sought.is_empty() {
        of == it
        rest.retain_mut(|t| {
        same
        same
        self
        self.alike(w, a, b)
        self.branches(phi).into_iter().all(|s| {
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.plain_path(form).map(|_| form)
        self.statement_behind(own, core, bound)
        Some(both)
        sought.retain(|forms| {
        Statement {
        Statement {
        terms.extend(all);
        use Kind::*;
        use Kind::{Box, Cap, FHCom, HCom, HComType, StuckHCom, Sub};
        v
        v = self.m.open(v);
        w.again = false;
        w.known((a, b)).unwrap_or_else(|| {
        w.made.clone_from(&both[0].made);
        w.made.retain(|it| found.contains(it));
        w.texts = true;
        w.under += bound;
        w.under -= bound;
        w: &mut Walk,
        Walk {
        while !rest.is_empty()
        while !sought.is_empty() && !work.is_empty() {
        while let Some([family, a, b]) = self.plain_path(form) {
        while of != it && of.waits() {
        while v.waits()
        written
        xs.len() == ys.len()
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
        } else if gone.is_empty() || light {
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
        };
    ) -> Option<(Leads, Vec<Val>)> {
    /// `computed`: a call of the premise's that is not kept as it is written is sought in its head form.
    /// `within`: they are arguments of one head.
    /// A match takes its values out of the goal, where they are found with no comparison.
    /// At some levels.
    /// by `computed`, `again` and the answer; of a wide numeral, whether it is one more than the other
    /// calls are run; or at least those that have run before
    /// From this part on: faces, each with what has a value there alone.
    /// how many binders a comparison has gone under on both sides, each at a level of its own
    /// If it says itself that it takes an argument: what has been found alike may take more.
    /// It is `of`, or what that has been taken to.
    /// It is more than a variable of a look-up's.
    /// it speaks of just the same
    /// its arguments in `⦃ ⦄`
    /// Its binders bind the levels from `depth` on. Those from `bound` on are a look-up's, and as ends of paths they do not count.
    /// Its head form, or else as far as it has been computed before.
    /// nor what stands on a face.
    /// Of a name or variable; those in `⦃ ⦄` second, if it has others.
    /// Of a plain path type: the type and the two ends.
    /// The goal's terms that are not kept, the premise's that keep none, and those that are kept, with its own variables at the front.
    /// The head form is a plain path type, or the decision of one: that path type.
    /// The parts of a head form in which terms are looked for: not what is applied, nor anything in what computes,
    /// The parts of a type that binds. `step`: from the level of one field to that of the next.
    /// The same of a type whose binders have been entered.
    /// The two are written alike, or come to be as they compute.
    /// The variables from level `bound` on are look-ups'.
    /// The variables from this level on, below [`COMPARED`], are look-ups', or bound above a part. Each stands for any other.
    /// the variables that it binds
    /// they are compared at some levels
    /// those of its terms that were put together from parts of others, and may have no type
    /// those that the premise binds
    /// two for each, and one for a decision
    /// What a function that is no constant short of arguments binds.
    /// What it has in `⦃ ⦄`.
    /// What its terms have been found as; nothing, if these are the very values.
    /// With what was found for its terms, and for those in `⦃ ⦄`.
    again: bool,
    Aside,
    bound: u32,
    compared: [[[Set<(Val, Val)>; 2]; 2]; 2],
    computed: bool,
    Down,
    fn alike(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
    fn alike_at_sight(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
    fn alike_on(&mut self, w: &mut Walk, phi: Val, both: [Val; 2]) -> bool {
    fn alike_part_by_part(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
    fn applied_once_more(&mut self, w: &Walk, f: Val) -> Option<Val> {
    fn argument_for(&mut self, depth: u32, f: Val) -> Option<Val> {
    fn arguments_apart(&mut self, form: Val) -> Option<[Vec<Val>; 2]> {
    fn as_far_as(&mut self, computed: bool, v: Val) -> Val {
    fn comes_of(&mut self, it: Val, mut of: Val) -> bool {
    fn found_by_nodes(
    fn has_weight(&mut self, w: &Walk, v: Val) -> bool {
    fn keeps(&mut self, pair: (Val, Val), same: bool) -> bool {
    fn known(&self, pair: (Val, Val)) -> Option<bool> {
    fn leads_if(&mut self, w: &mut Walk, both: [&[Val]; 2], within: bool) -> (Leads, Vec<Val>) {
    fn new(bound: u32, own: &[Val], computed: bool) -> Walk {
    fn not_kept(&mut self, w: &mut Walk, both: [&[Val]; 2]) -> [Vec<Val>; 3] {
    fn parts_written(&mut self, depth: u32, v: Val) -> Vec<Val> {
    fn path_in(&mut self, mut form: Val) -> Option<Val> {
    fn plain_path(&mut self, ty: Val) -> Option<[Val; 3]> {
    fn sides_alike(&mut self, w: &mut Walk, from: usize, [a, b]: [Val; 2]) -> bool {
    Level,
    made: Vec<Val>,
    made: Vec<Val>,
    others: Vec<Val>,
    own: Vec<Val>,
    own: Vec<Val>,
    pub fn found_as(mut self, found: [Option<Found>; 2]) -> Statement {
    pub fn found_elsewhere(&mut self, it: &Statement, (_, found, made): &Found) -> Vec<Val> {
    pub fn leads(&mut self, bound: u32, both: [&Statement; 2], computed: bool) -> Found {
    pub fn others(&self) -> Statement {
    pub fn speak_alike(&mut self, depth: u32, [end, its]: [&Statement; 2]) -> bool {
    pub fn statement(&mut self, ty: Val, [bound, depth]: [u32; 2]) -> Statement {
    pub fn statement_behind(&mut self, own: Vec<Val>, mut core: Val, bound: u32) -> Statement {
    pub fn under_former(&mut self, [depth, step]: [u32; 2], v: Val) -> Vec<Val> {
    pub fn written_alike(&mut self, cx: Cx, a: Val, b: Val) -> bool {
    pub paths: u32,
    terms: Vec<Val>,
    texts: bool,
    under: u32,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! What they are found as is handed down, so a chain of look-ups walks down one finite tree, however loosely terms are compared.
//! Whether a premise speaks of less than its goal (s4 §4.11a, K5): its terms are sought among the goal's and their parts.
/// From this level on lie the binders that a comparison goes under.
/// How a premise stands to its goal; short of `Aside`, with what its terms have been found as, and [`Statement::made`].
/// So many nodes are looked at before terms are compared, which tells the same.
/// What a statement speaks of, and beneath how many paths.
const COMPARED: u32 = 2 * OWN;
const NEAR: usize = 16;
impl El<'_, '_> {
impl Statement {
impl Walk {
pub enum Leads {
pub struct Statement {
pub type Found = (Leads, Vec<Val>, Vec<Val>);
struct Walk {
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::value::{META, SYM};
use antt_values::{Binder, BitSet, Entry, Kind, Lenv, Levels, Machine, Node, Run, Tag, Val, View};
use crate::keys::{Key, OWN};
use crate::{Cx, El};
use std::collections::VecDeque;
}
}
}
}
}
}
