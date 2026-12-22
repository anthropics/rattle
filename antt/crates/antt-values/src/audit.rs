




















                            && all(self, x.from(3), y.from(3), d)
                            && self.same_systems(x.from(4), y.from(4), Val::dim(d), d + 1, seen)
                            && self.same_untyped(p, q, d + 1, seen)
                            .map(|it| self.app(it, arg));
                            .map(|it| self.subst(it.get(k + 1), s))
                            [a, b].map(|v| self.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                            m.open(ty)
                            ty
                        && under(self, c, false, [x, y], seen)
                        .any(|&it| it == Val::DEAD || it == Val::STAR)
                        .is_some_and(|(f, g)| f != g);
                        .iter()
                        .map(|v| self.app(v, Val::STAR));
                        .map(|v| self.subst(v, s))
                        .zip(former(self, q))
                        [m.variable(d + j, ty).1; 2]
                        _ => None,
                        all(self, x.to(2), y.to(2), d)
                        all(self, x.to(4), y.to(4), d)
                        earlier.push(self.var(d as usize, p));
                        Kind::Delay => Some(Val::STAR),
                        Kind::DimClo | Kind::Native => Some(Val::dim(d)),
                        let [a, b] = [a, b].map(|v| self.subst(v, s)).map(|v| self.pi_cod(v, x));
                        let [p, q] =
                        let [p, q] = [x, y].map(|it| self.app(it.get(2), Val::dim(d)));
                        let [u, v] = [x, y]
                        let ty = if terms.loose(first[0][j as usize]) == 0 {
                        let ty = m.later_in(p, first[0][j as usize]);
                        self.same_untyped(a, b, d + 1, seen)
                        self.same_untyped(p, q, d, seen)
                        self.same_untyped(u, v, d, seen)
                        || self.same_untyped(x.1, y.1, d, seen)
                        } else {
                        };
                    && (0..fields.len()).zip(d..).all(|(k, d)| {
                    && (terms.tag(f), name(f)) == (terms.tag(g), name(g));
                    && all(self, self.parts(a).from(1), self.parts(b).from(1), d)
                    && all(self, self.parts(p).from(1), self.parts(q).from(1), d)
                    && former(self, p)
                    && self.clauses(face).all(|s| {
                    && self.clauses(x.get(k)).all(|s| {
                    && self.same_systems(x, y, Val::STAR, d + n, seen)
                    && under(self, c, true, [x, y], seen);
                    && under(self, c, true, [x, y], seen);
                    .all(|(x, y)| m.same_untyped(x, y, d, seen))
                    .any(|it| (a.tag() == it) != (b.tag() == it)) =>
                    .into_iter()
                    .iter()
                    .or(binds(self, b))
                    .unwrap_or_else(|| self.var(d as usize, Val::NONE));
                    .zip(ys.iter())
                    [a, b].map(|v| self.boundary(v, at)),
                    [a, b].map(|v| self.family(v, at)),
                    [x.1, y.1]
                    _ => [m.bound_by(t, d + j); 2],
                    _ => None,
                    _ => true,
                    a
                    b
                    break;
                    Err(limit @ Stopped::Limit(_)) => limit.go_on(),
                    Err(stop) => [Val::nat((stop.why == Why::Scope).into()), Val::nat(0)],
                    face
                    false,
                    if k % 2 == 1 && k < 5 || k == 4 && first[0].len() == 6 =>
                    Kind::Coe | Kind::StuckCoe | Kind::FCoe => {
                    Kind::HCom | Kind::StuckHCom | Kind::FHCom | Kind::HComType => {
                    let (a, b) = (self.proj(a, l), self.proj(b, l));
                    let [a, b] = [a, b]
                    let r = m.atomic_in(p, first[0][0]);
                    let text = self.own_term(id).tm;
                    let ty = m.force(ty);
                    m.atomic_in(around, first[0][k - (k - 1) % 3])
                    m.atomic_in(around, first[0][k - 1])
                    m.cof_eq(r, Val::ZERO)
                    m.kind_of(ty).filter(|_| !ty.neutral())
                    Node::Let(..) => [m.later_in(p, first[0][1]), m.later_in(q, first[1][1])],
                    Node::Pi(..) | Node::RecTy(..) => {
                    Ok(t) => [m.eval_in(cx.env, t), v],
                    return self.same_texts([(p, t), (at, text)], false, d, seen);
                    said => said == Ok(true),
                    self.same_texts([(p, c), (q, e)], twins, d, seen)
                    self.same_untyped(a, b, d + 1, seen)
                    self.same_untyped(a, b, d, seen)
                    terms.tag(t) == terms.tag(u) && xs.len() == ys.len() && !xs.is_empty(),
                    Val::TOP
                    View::Function => match m.kind(v) {
                    View::Lam(Binder::Cof, _) => Some(Val::cof_var(d)),
                    View::Lam(Binder::Dim, _) => Some(Val::dim(d)),
                    || ty != Val::NONE && m.conv(depth as usize, ty, a, b)
                    }
                    }
                    }
                    })
                    })
                    })
                    },
                && !b.neutral()
                && [Tag::Lam, Tag::Rec]
                && ty.is_some_and(|ty| match self.catch(|m| m.conv(d as usize, ty, a, b)) {
                && xs
                (
                (alike, named && !self.audit.opened)
                (false, false)
                (k == l, true)
                (p, q) = (m.push_on(p, new[0]), m.push_on(q, new[1]));
                (xs.into_iter().zip(ys)).all(|(x, y)| {
                )
                );
                *m.openings() = u32::MAX;
                ..Ren::own(cx)
                .all(|(l, to)| given(self, l, to))
                .all(|it| each(self, it))
                .enumerate()
                .into_iter()
                .kids(t)
                .sorted()
                .zip(terms.kids(u))
                // (a match refines the arguments in a variable's type)
                _ => Val::TOP,
                _,
                bars,
                blind |= acts && v.neutral() && m.type_of(v) == Val::NONE;
                both.is_some_and(|((c, xs), (e, ys))| c == e && all(self, xs, ys, d))
                false
                if (n, faces.len()) == (k, others.len()) =>
                if let Some((id, at)) = self.away(it) {
                l == k
                labels == others
                let ([p, q], [x, y]) = (
                let (a, b) = (self.app(a, x), self.app(b, x));
                let (a, b) = (self.app(f, Val::dim(d)), self.app(g, Val::dim(d)));
                let (a, b) = (self.force(a), self.force(b));
                let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
                let (p, q) = (self.elim_whole(a, 1), self.elim_whole(b, 1));
                let (p, q) = (self.part(a, 0), self.part(b, 0));
                let (x, y) = (self.parts(a), self.parts(b));
                let (x, y) = (self.parts(a).from(1), self.parts(b).from(1));
                let (xs, ys) = (terms.children(t), terms.children(u));
                let [a, b] = sides(m);
                let [p, q] = [p, q].map(|at| if proof { m.push_on(at, Val::STAR) } else { at });
                let [p, q] = [p, q].map(|at| m.subst_scope(at, s));
                let [p, q] = [p, q].map(|at| m.subst_scope(at, s));
                let [x, y] = [a, b].map(|v| self.levels_at(v));
                let [xs, ys] = [x, y].map(|at| self.placed(id, at.list, 0));
                let acts = !matches!(m.kind(v), Kind::App | Kind::Proj | Kind::Elim);
                let alike = (xs.len(), terms.tag(f), name(f)) == (ys.len(), terms.tag(g), name(g));
                let at = self.new_dims(d, a);
                let binds = |m: &Self, v: Val| match m.view(v) {
                let both = self.as_con(a).zip(self.as_con(b));
                let face = if let View::ProofSort(face) = self.view(dom) {
                let face = self.atomic_in(self.scope_of(written), face);
                let former = |m: &mut Self, ty| {
                let it = self.eval_in(q, u);
                let mut earlier = Vec::new();
                let name = |t| terms.def(t).map(|it| it.0);
                let named = terms.levels_at(f).is_some()
                let new = match terms.node(t) {
                let Node::Pi(dom, cod) = self.node(ty) else {
                let other = typed
                let read = m.read_at(&r, v, ty, cx.depth);
                let top = Scope::empty(q.lv);
                let typed = l == k && p != Val::NONE && q != Val::NONE;
                let written = if matches!(self.view(a), View::Lam(Binder::Proof(_), _)) {
                let x = binds(self, a)
                let x = m.at_level(at, to);
                let x = m.open(x);
                let x = self.open(x);
                let x = self.variable(d, dom).1;
                m.guards_met();
                m.same_texts([(p, x), (q, y)], twins, d + more, seen)
                m.same_texts([(p, x), (q, y)], twins, d + u32::from(proof), seen)
                m.same_untyped(a, b, depth, &mut Map::default())
                match k {
                match read {
                matches!(m.view(x), View::Var(k) | View::Dim(k) | View::CofVar(k) if k == l)
                Node::Box(..) if k > 4 && k % 3 != 1 => {
                Node::Ext(..) if k > 0 && k % 2 == 0 => m.atomic_in(p, first[0][k - 1]),
                Node::HCom(..) | Node::Cap(..) if k > 4 && k % 2 == 1 => {
                Node::Sub(_, face, _) if k == 2 => m.atomic_in(p, face),
                Node::V(_) | Node::VIn(_) | Node::VProj(_)
                occurs,
                old = b;
                opens: true,
                opens_all: true,
                return self.same_texts([(p, a), (q, b)], twins, d, seen)
                return self.same_texts([(p, c), (q, e)], twins, d, seen)
                return self.same_texts([(p, t), (top, u)], p.list == top.list, d, seen);
                return self.same_texts([(Scope::empty(p.lv), t), (q, u)], false, d, seen);
                return self.same_texts([x, y], x.0 == y.0, d, seen);
                return xs.iter().zip(ys).all(|(&[c, x], &[e, y])| {
                self.audit.captured |= (self.terms.tag(dom) == tag::ITYPE) != (x.tag() == Tag::Dim);
                self.audit.captured |= other;
                self.aux(p) == self.aux(q)
                self.clauses(face).all(|s| {
                self.equivalent(x.get(k), y.get(k))
                self.levels_may_meet(x, y)
                self.same_untyped(a, b, d + 1, seen)
                self.same_untyped(a, b, d + 1, seen)
                self.same_untyped(a, b, d, seen)
                self.same_untyped(dom, other, d, seen)
                self.same_untyped(p, q, d + n, seen)
                self.same_untyped(p, q, d, seen) && self.same_systems(x, y, Val::STAR, d, seen)
                self.terms.labels(labels).iter().all(|&l| {
                stamp,
                ty = cod;
                v = m.below(v);
                View::App(..) | View::Proj(..) | View::ExtApp(..) | View::OutS(_) | View::InS(_),
                {
                || [a, b].map(|v| self.kind(v)) == [Kind::Thunk; 2]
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
                })
                });
                };
                };
                };
                };
                };
                };
            && !self.audit.opened
            && (0..x.len()).step_by(2).all(|k| {
            && b.neutral()
            && r.extra
            && r.way != Way::Scan
            && self.count(r.env) == r.dst
            && self.header(a) == self.header(b);
            && terms
            (
            (_, Node::Blank(_)) if terms.tag(t) != tag::BLANK => {
            (_, Node::Moved(u, [])) => {
            (Node::App(f, xs), Node::App(g, ys)) => {
            (Node::Con(c, _), Node::Con(e, _)) => (c == e, true),
            (Node::Ext(n, _, xs), Node::Ext(k, _, ys)) => ((n, xs.len()) == (k, ys.len()), false),
            (Node::Lam(Binder::Proof(c), x), Node::Lam(Binder::Proof(e), y)) => {
            (Node::Lam(x, _), Node::Lam(y, _)) => (x == y, true),
            (Node::Let(..), Node::Let(..)) => (true, twins),
            (Node::Moved(t, []), _) => {
            (Node::Pi(a, x), Node::Pi(b, y)) if let Node::PrfSort(c) = terms.node(a) => {
            (Node::Proj(_, k), Node::Proj(_, l)) => (k == l, false),
            (Node::Rec(k, _), Node::Rec(l, _)) | (Node::RecTy(k, _), Node::RecTy(l, _)) => {
            (Node::Sys(xs), Node::Sys(ys)) if xs.len() == ys.len() => {
            (Node::The(..), Node::The(..)) | (Node::Pi(..), Node::Pi(..)) => (true, true),
            (Node::Var(_) | Node::Blank(_) | Node::Moved(..) | Node::Prim(..), _) => (false, false),
            (View::Blank(id, x), View::Blank(_, y)) if alike => {
            (View::Call(..) | View::Rigid(..) | View::Data(..) | View::Record(..), _) if alike => {
            (View::Con(..), _) | (_, View::Con(..)) if !a.neutral() && !b.neutral() => {
            (View::Cube(k) | View::Kan(k), _) if alike => {
            (View::Elim(..), View::Elim(..)) => {
            (View::Ext(n, _, faces), View::Ext(k, _, others))
            (View::ExtLam(f), View::ExtLam(g)) => {
            (View::Lam(Binder::Proof(face), _), _) | (_, View::Lam(Binder::Proof(face), _)) => {
            (View::PathCon(c, _, xs), View::PathCon(e, _, ys)) => c == e && all(self, xs, ys, d),
            (View::Pi(..), View::Pi(..)) => {
            (View::ProofSort(p), View::ProofSort(q)) => self.equivalent(p, q),
            (View::Rec(k, _), View::Rec(l, _)) if k != l => false,
            (View::Rec(labels, _), _) | (_, View::Rec(labels, _)) => {
            (View::RecTy(labels, fields), View::RecTy(others, _)) => {
            (View::Sub(p, ..), View::Sub(q, ..)) => {
            (View::Type(l), View::Type(k)) => self.solved_level(l) == self.solved_level(k),
            (View::Var(l), View::Var(k)) => {
            ) if alike => all(self, self.parts(a), self.parts(b), d),
            *self.openings() = openings;
            .filter(|v| v.neutral())
            .find_map(|v| self.type_of(v).some());
            .into_iter()
            .or(seen.get(&(a, b)).copied())
            .or(self.audit.texts.get(&both).copied())
            .then_some(true)
            .then_some(true)
            // (a reading keeps some lets and not others)
            // (parts that stand side by side need not have one type)
            _ => false,
            _ => {
            _ if !a.neutral()
            _ if a.tag() == Tag::Lam || b.tag() == Tag::Lam => {
            _ if a.waits() || b.waits() => false,
            _ if self.is_cof(a) && self.is_cof(b) => self.equivalent(a, b),
            _ if Self::is_literal(a) && Self::is_literal(b) => self.same_literal(a, b),
            blind
            equal = alone.map(|it| it.map(|_| false));
            for j in 0..more {
            for x in args.iter() {
            if self.terms.tag(x.1) == self.terms.tag(y.1)
            let (cx, ty, stamp) = (self.row(id).cx, self.row(id).ty, self.stamp());
            let (mut p, mut q) = (p, q);
            let (occurs, bars) = (Some(id), Some(Vec::new()));
            let [a, b] = [a, b].map(|v| self.open(v));
            let [a, b] = both.map(|(at, t)| self.later_in(at, t));
            let [x, y] = [a, b].map(|v| (self.scope_of(v), self.text_in(v)));
            let alone = self.catch(|m| m.within(work, whole));
            let around = p;
            let face = m.atomic_in(p, face);
            let face = match terms.node(t) {
            let mut blind = false;
            let mut ty = self.type_text(f);
            let openings = *self.openings();
            let r = Ren {
            let there = |m: &mut Self| {
            let whole = |m: &mut Self| m.same_untyped(old, old, depth, &mut Map::default());
            list: r.env,
            lv: r.home.env.lv,
            m.clauses(face).all(|s| {
            m.clauses(face).all(|s| {
            m.within(work, |m| {
            panic!("{failed}")
            return known;
            return known;
            return true;
            return true;
            return;
            self.audit(site, r.src, ty, |m| [m.later_in(at, t), v], &[t]);
            self.audit.alone = false;
            self.audit.alone = true;
            self.audit.opened = false;
            self.audit.opened = r.opens;
            self.audit.texts.clear();
            self.audit_opened("a solution's value", cx.depth, Val::NONE, there, &[]);
            self.fail_the_audit(&format!("{site} is not what it was read from"), shown);
            self.same_untyped(a, b, d, seen)
            std::panic::resume_unwind(Box::new(String::from(what)))
            Stopped::Broke.go_on()
            to < r.dst && {
            while m.is_frame(v) {
            xs.len() == ys.len()
            {
            {
            {
            |m: &Self, v: Val| v.tag() > Tag::Lit && m.is_closure(v) && m.kind(v) != Kind::Line;
            || !calls
            || !calls && (a.waits() || b.waits()) && {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
        !(parts && must) && {
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (self.audit.failed).get_or_insert(format!("audit: {what}: {terms}"));
        // (a face would act here, if the type were known)
        // (a panic counts against the first side if the second can be gone through by itself)
        // (two calls of one name are held argument by argument, also where the body drops one)
        // whether their parts are to be equal, and whether that must be so
        a.tag() <= Tag::Lit || b.tag() <= Tag::Lit || self.header(a) != self.header(b)
        arg: Val,
        both: [(Scope, Tm); 2],
        both: [(Scope, Tm); 2],
        d: u32,
        d: u32,
        d: u32,
        depth: u32,
        depth: u32,
        depth: u32,
        done
        if !cfg!(antt_audit_read_back) || self.audit.busy || self.audit.failed.is_some() {
        if (a != b || self.audit.alone) && text(self, a) && text(self, b) {
        if cfg!(antt_audit_read_back)
        if cfg!(antt_audit_read_back) && !self.audit.busy {
        if cfg!(antt_audit_read_back) && equal == Err(Stopped::Broke) && old != Val::NONE {
        if held && self.differ(depth, ty, WORK, sides) {
        if let (View::Call(f, _, args), true) = (self.view(a), cfg!(antt_audit_read_back)) {
        if let Some(failed) = self.audit.failed.take() {
        if let Some(known) = (a == b && (!self.audit.alone || a.tag() <= Tag::Lit))
        if let Some(known) = itself
        if parts
        if self.audit.busy {
        if self.audit.holds {
        if self.header_differs(a, b) && (blind(self, a) || blind(self, b)) {
        let ([(p, t), (q, u)], terms) = (both, self.terms);
        let (a, b) = (self.open(a), self.open(b));
        let (meter, broke, reading) = (self.meter.apart(), self.broke.len(), self.reading.mark());
        let (parts, must) = match (terms.node(t), terms.node(u)) {
        let alike = a.tag() > Tag::Lit && b.tag() > Tag::Lit && self.header(a) == self.header(b);
        let at = Scope {
        let blind = |m: &mut Self, mut v: Val| {
        let busy = std::mem::replace(&mut self.audit.busy, true);
        let busy = std::mem::replace(&mut self.audit.busy, true);
        let calls = matches!(self.view(a), View::Call(..) | View::Rigid(..))
        let done = work(self);
        let felt = self.felt();
        let first = [t, u].map(|t| terms.children(t));
        let given = |m: &mut Self, l: u32, to: u32| {
        let held = !(self.audit.declares_data || self.audit.shows);
        let itself = twins && !self.audit.alone && both[0].1 == both[1].1;
        let mut all = |m: &mut Self, xs: Run<'h>, ys: Run<'h>, d| {
        let mut each = |m: &mut Self, (k, ((x, more), (y, _))): (usize, ((Tm, u32), (Tm, u32)))| {
        let mut equal = self.catch(|m| {
        let mut old = Val::NONE;
        let same = self.same_forms(a, b, d, seen)
        let same = self.same_parts(both, twins, d, seen);
        let terms = Vec::from_iter(shown.iter().map(|&t| self.show(t, 700))).join("  |  ");
        let text =
        let ty = [a, b]
        let under = |m: &mut Self, face: Tm, proof: bool, [x, y]: [Tm; 2], seen: &mut Map<_, _>| {
        match (self.view(a), self.view(b)) {
        panic!("{what}")
        same
        same
        seen.insert((a, b), same);
        seen: &mut Map<(Val, Val), bool>,
        seen: &mut Map<(Val, Val), bool>,
        seen: &mut Map<(Val, Val), bool>,
        self.audit(site, depth, ty, sides, shown);
        self.audit.busy = busy;
        self.audit.busy = busy;
        self.audit.opened = false;
        self.audit.opened = true;
        self.audit.shows = shows;
        self.audit.texts.clear();
        self.audit.texts.insert(both, same);
        self.broke.truncate(broke);
        self.deeper();
        self.deeper();
        self.failed = self.failed.take().or(aside.failed.take());
        self.felt_again(felt);
        self.meter.back(meter);
        self.meter.probe();
        self.reading.cut_to(reading);
        shown: &[Tm],
        shown: &[Tm],
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        site: &str,
        site: &str,
        std::mem::take(&mut self.audit.captured) || equal == Ok(Some(false))
        twins: bool,
        twins: bool,
        ty: Val,
        ty: Val,
        ty: Val,
        work: u64,
        x.len() == y.len()
        x: Run<'h>,
        y: Run<'h>,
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
        });
        };
        };
        };
        };
        };
        };
        };
    #[cold]
    #[track_caller]
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) -> bool {
    ) {
    ) {
    /// `t` was read from `v`. They are compared if the renaming's environment has a value for each variable of `t`.
    /// `twins`: the environments have been found equal entry by entry.
    /// A failure on a machine aside is the task's.
    /// a term is being finished
    /// a value is compared with itself, part by part
    /// A value is not of the form that its use needs. The audit and the hold compare parts with no types and faces in hand: the one
    /// At the end of a task, where nothing catches it.
    /// calls were opened, so that one may have come to another of the same name
    /// Conversion where a type shows, else by form: a variable that a λ binds has no type here.
    /// Face by face, the parts applied to `arg`.
    /// goes on in silence, the other keeps the words. Anywhere else it is a panic.
    /// of texts in their environments
    /// Part by part as far as they have one form, so that what evaluation passes over is held too, and little is computed.
    /// the first that was not held
    /// the hold is under way
    /// the machine is not to be used again
    /// The same where calls were opened.
    /// the task declares a data type, with which nothing computes yet
    /// The two that `sides` gives are equal, at `ty` if that is known.
    /// The value is one of the blank's own context.
    /// the words of the first panic in the hold
    /// two variables of one level have different types, or a dimension and a term have changed places
    /// What `work` reads back is not held to its values.
    /// what is read is shown to a reader, in the names of the text
    /// Whether the sides are seen to differ within so much work, which no task is charged for.
    /// While this is on, what is read back is not held to its values.
    alone: bool,
    captured: bool,
    failed: Option<String>,
    fn header_differs(&self, a: Val, b: Val) -> bool {
    fn same_forms(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
    fn same_parts(
    fn same_systems(
    fn same_texts(
    fn same_untyped(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
    opened: bool,
    pub fn audit(
    pub fn audit_opened(
    pub fn fail_the_audit(&mut self, what: &str, shown: &[Tm]) {
    pub fn reads_to_show(&mut self, shows: bool) {
    pub fn unaudited<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
    pub(crate) apart: Option<crate::hold::Held>,
    pub(crate) broke_the_hold: Option<String>,
    pub(crate) busy: bool,
    pub(crate) declares_data: bool,
    pub(crate) finishing: bool,
    pub(crate) fn audit_reading(&mut self, site: &str, r: &Ren, t: Tm, [v, ty]: [Val; 2]) {
    pub(crate) fn audit_scope(&mut self, id: BlankId, v: Val) {
    pub(crate) fn differ(
    pub(crate) fn ill_typed(&self, what: &str) -> ! {
    pub(crate) fn takes_from(&mut self, aside: &mut Audit) {
    pub(crate) fn tell_the_audit(&mut self) {
    pub(crate) holds: bool,
    pub(crate) spoiled: bool,
    shows: bool,
    texts: Map<[(Scope, Tm); 2], bool>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An open blank is a rigid head, equal to itself at places that agree. What breaks or is dear to compare is passed over.
//! The audit build: what is read back is evaluated again and must be the value that it was read from.
const WORK: u64 = 1 << 24;
impl Audit {
impl<'h> Machine<'h> {
pub struct Audit {
use crate::cube::FIELDS;
use crate::hash::Map;
use crate::machine::Machine;
use crate::read::{Ren, Way, Why};
use crate::scope::Scope;
use crate::term::{Binder, BlankId, Node, Tm, tag};
use crate::value::*;
use crate::view::{Stopped, View};
}
}
}
