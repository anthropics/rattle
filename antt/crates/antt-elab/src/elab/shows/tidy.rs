




























                                    body = b
                                _ => break,
                                let mut parts = parts.clone();
                                parts[0] = h2;
                                Tm::ILam(_, b) if matches!(ts.get(args[taken]), Tm::Var(_)) => {
                                Tm::Lam(_, b) => body = b,
                                ts.add(Tm::ExtApp(ts.args(&parts)))
                                }
                            idx.push(self.instantiate(st, e, &scope)?);
                            let e = at_levels(ts, st, ts.arg(indices, j), ls);
                            match ts.get(body) {
                            return None;
                            return None;
                            return self.step(k, st, head).map(|h2| {
                            taken += 1;
                            }
                            });
                        (Tm::ExtLam(_, b), Tm::Var(_)) => body = self.beta(st, b, &[r])?,
                        .all(|&r| matches!(ts.get(r), Tm::Var(_)))
                        .iter()
                        // not (yet) an abstraction at every dimension: a step in the head instead
                        _ => {
                        arity,
                        arity: np + 3 * nf,
                        for j in 0..indices.len() {
                        if arity != 0 {
                        if taken == 0 {
                        indices,
                        let head = ts.add(Tm::Elim(SortRef { data: s.data, sort }, ls));
                        let hyp = respine(ts, respine(ts, respine(ts, head, shared), &idx), &[f]);
                        let mut body = h;
                        let mut idx = Vec::with_capacity(indices.len());
                        let mut scope: Vec<TmId> = shared[..np].to_vec();
                        let mut taken = 0;
                        let reduct = self.beta(st, body, &args[..taken])?;
                        let rule = self.kit.rules.get(&d)?.clone();
                        margs.push(hyp);
                        refls: np + 2 * nf..np + 3 * nf,
                        return c;
                        scope.extend_from_slice(&fields[..i]);
                        self.by_rule(k, st, &rule, &args)
                        self.step(k, st, h).map(|h2| respine(ts, h2, &args))
                        Some(respine(ts, reduct, &args[taken..]))
                        sort,
                        stack.push((c, false));
                        while taken < args.len() {
                        }
                        }
                        }
                        }
                        }
                    .all(|i| self.is(k, st, args[i], Want::Refl).is_some()))
                    .clone()
                    .expect("a substituted level stays below the bound"),
                    .find(|(g, _)| *g == f)
                    .map(|(_, v)| v),
                    .map(|i| ts.field(fs, i))
                    .plus(small(n))
                    // a dimension λ only by a dimension VARIABLE
                    // a redex one application down (`(r.f) x` with `r` a literal, `(p @ i) x`)
                    // β, a whole λ-telescope at once (one substitution pass, not one per binder);
                    _ => None,
                    _ => t,
                    _ => Val::NONE,
                    a,
                    c2
                    changed |= c2 != c;
                    if !self.sizes.contains_key(&c) {
                    if binders != 0 {
                    if let FieldKind::Rec {
                    k2 = k2.bind(st, f, Val::NONE);
                    let a2 = self.walk(&k2, st, a);
                    let c2 = self.walk(k, st, c);
                    let head = ts.add(Tm::Elim(SortRef { data: s.data, sort }, ls));
                    margs.push(f);
                    match (ts.get(body), ts.get(r)) {
                    new.push((f, a2));
                    respine(ts, h2, &args2)
                    respine(ts, head, shared)
                    return None;
                    return None;
                    return None;
                    return None;
                    Rule::Ap {
                    Some(self.kit.refl)
                    Some(t2) if changed => t2,
                    t
                    t
                    t
                    t
                    t
                    t
                    t
                    Tm::CofType => Val::COF_SORT,
                    Tm::Def(d, _) => {
                    Tm::Elim(s, ls) => self.iota(ts, st, s, ls, &args),
                    Tm::IType => Val::INTERVAL,
                    Tm::Lam(..) | Tm::ILam(..) => {
                    Tm::Proj(..) | Tm::ExtApp(_) => {
                    ts.add(Tm::Con(c, ts.args(&new)))
                    ts.add(Tm::ExtBody(fam2, sys))
                    ts.add(Tm::ExtLam(x, b2))
                    ts.add(Tm::Pi(x, a2, b2))
                    ts.add(Tm::Rec(ts.fields(&new)))
                    ts.add(Tm::RecTy(ts.fields(&new)))
                    {
                    || !cargs[np + nf..]
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } = *kind
                    },
                && refls
                (Want::Refl, Some(Rule::Ap { refls, .. })) if refls.is_empty() => {
                (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
                );
                .then(|| respine(ts, args[*result], &args[*arity..])),
                // (the domain's SORT decides the variable's: an interval or cofibration domain is
                // deciding, which is the evaluator's to do)
                // dimensions variables (at an endpoint the body's boundary clauses would need
                // literally that type former in a read-back term)
                // the constructor's fields and dimensions (`antt_terms::data::Iota`)
                // the constructor's own spine: parameters, fields, dimensions — all present, the
                // the rule's scope: the shared arguments, each sort's eliminator at them, then
                _ => None,
                _ => None,
                _ => self.step(k, st, u).map(|u2| ts.add(Tm::Proj(u2, f))),
                arity,
                arity: 6,
                arity: 6,
                arity: 6,
                break;
                continue;
                cost += sizes[(n - 1 - (i.0 - under)) as usize];
                for &(f, a) in &old {
                for &r in dims {
                for (i, (&f, kind)) in fields.iter().zip(&cd.kinds).enumerate() {
                Form::Con(c, _) => ok(st.con(c)),
                if (a2, b2) == (a, b) {
                if args.len() < np + 5 || self.is(k, st, args[np + 3], Want::Refl).is_none() {
                if b2 == b {
                if b2 == b { t } else { ts.add(Tm::Ext(x, b2)) }
                if b2 == b { t } else { ts.add(Tm::ILam(x, b2)) }
                if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
                if c.data != s.data {
                if cargs.len() != np + nf + cd.dims as usize
                if fam2 == fam {
                if new == old {
                if new == old {
                if new == old {
                let (h, args) = spine(ts, t);
                let (h, args) = spine(ts, t);
                let (h, cargs) = spine(ts, scrut);
                let (head, dims) = (parts[0], &parts[1..]);
                let a2 = self.walk(k, st, a);
                let applied = respine(ts, args[np + 4], &refls);
                let args2: Vec<TmId> = args.iter().map(|&a| self.walk(k, st, a)).collect();
                let b2 = self.walk(&k.bind(st, x, dom), st, b);
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                let b2 = self.walk(&k.bind(st, x, Val::INTERVAL), st, b);
                let b2 = self.walk(&k.bind(st, x, Val::NONE), st, b);
                let body = at_levels(ts, st, body, ls);
                let body = cd.path.as_ref().map(|_| cd.iota.rhs)?;
                let c = self.is(k, st, args[np + 1], Want::Con)?;
                let cd = decl.con(c);
                let cd = decl.con(c);
                let dom = match ts.get(a2) {
                let fam2 = self.walk(k, st, fam);
                let fields: Vec<TmId> = (0..fields.len()).map(|i| ts.arg(fields, i)).collect();
                let h2 = self.walk(k, st, h);
                let ids: Vec<_> = new.into_iter().map(|l| ts.level(l)).collect();
                let lv = ts.get_level(l);
                let method = args[np + decl.nsorts() + cd.method_index as usize];
                let mut body = head;
                let mut changed = false;
                let mut k2 = k.clone();
                let mut margs = Vec::with_capacity(2 * fields.len());
                let mut n = 1usize;
                let mut new = Vec::with_capacity(old.len());
                let mut scope: Vec<TmId> = shared.to_vec();
                let new: Vec<_> = old.iter().map(|&(f, a)| (f, self.walk(k, st, a))).collect();
                let new: Vec<TmId> = old.iter().map(|&a| self.walk(k, st, a)).collect();
                let nf = cd.fields.len();
                let nf = decl.cons[ci as usize].fields.len();
                let nf = self.el.data_read(c.data)?.con(c).fields.len();
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let old: Vec<_> = (0..fs.len()).map(|i| ts.field(fs, i)).collect();
                let old: Vec<TmId> = (0..args.len()).map(|i| ts.arg(args, i)).collect();
                let parts = ts.arg_vec(run);
                let rebuilt = ts.map_shape(t, &mut |c, binders| {
                let reduct = self.instantiate(st, body, &scope)?;
                let refls: Vec<TmId> = (0..=nf).map(|_| refl()).collect();
                let t2 = if h2 != h || args2 != args {
                let t2 = if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) };
                let t2 = match rebuilt {
                let Tm::PathCon(c, _) = ts.get(h) else {
                let u2 = self.walk(k, st, u);
                let z = subst(&lv);
                match ts.get(h) {
                None => Level::param(p, small(n)),
                None => return done(self, cur),
                proof,
                proof: 4,
                proof: 5,
                proof: 5,
                result,
                result: 3,
                result: 3,
                result: 5,
                return done(self, cur);
                return None;
                rules.insert(
                rules.insert(d, Rule::NoConf { np });
                scope.extend((0..decl.nsorts() as u32).map(|sort| {
                scope.extend_from_slice(&cargs[np..]);
                self.settle(k, st, t2)
                self.settle(k, st, t2)
                self.settle(k, st, t2)
                self.sizes.insert(u, n.min(SIZE_CAP));
                Some(body)
                Some(g) => g
                Some(next) => cur = next,
                Some(respine(ts, applied, &args[np + 5..]))
                Some(respine(ts, reduct, &args[at + 1..]))
                Some(respine(ts, respine(ts, method, &margs), &args[at + 1..]))
                stack.push((u, true));
                super::termmap::shift_with(ts, s, args[(m - 1 - j) as usize], under, false)
                Tm::Rec(fs) => (0..fs.len())
                ts.add(Tm::Var(antt_terms::syntax::Ix(i.0 - m)))
                ts.each_child(u, &mut |c| n = n.saturating_add(self.sizes[&c]));
                ts.each_child(u, &mut |c| {
                ts.level_args(&ids)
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
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                }));
                });
                });
                };
                };
                };
                };
            && kit.rules.contains_key(&d)
            (cur != t && this.size(cur) < GROWTH * before).then_some(cur)
            (new != old).then(|| {
            .then(|| instantiate_with(ts, st, body, args, false))
            .then(|| respine(ts, refl(), &args[*arity..])),
            // `(⟨i⟩ b) @ r …` at dimension VARIABLES: the body at those variables (the boundary
            // `coe`'s argument, an `hcom`'s cap, a path application's head), then the head rule
            // a parameterless type's fieldless constructor's `Y.ap_c` is `refl` outright
            // binders entered here get a placeholder type: only `is` ever looks these variables
            // clauses only)
            // concerns only a neutral head); one layer per dimension
            // the family tidied; the boundary system left (its components hold under their
            // the rest of the cubical fragment: children under no binder tidied in place (a
            // up, and it reads their value, never their type (`KCxt::bind` reads it to sort them)
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => {
            clippy::disallowed_methods,
            continue;
            for (&ci, &a) in &s.ap {
            if !done {
            if i.0 < under {
            if let Some(d) = s.no_confusion_fn {
            if self.abandoned.contains(&cur) {
            if self.sizes.contains_key(&u) {
            if st.steps() > self.limit {
            if under > 0 && i.0 >= under && i.0 - under < n {
            let j = i.0 - under; // 0 is x_m, m-1 is x₁
            let new: Vec<Level> = old.iter().map(&subst).collect();
            let np = decl.nparams();
            let old: Vec<Level> = (0..args.len()).map(|i| ts.level_arg(args, i)).collect();
            let term = match given.get(p.0 as usize) {
            match self.step(k, st, cur) {
            None
            out.raise_to(&term);
            prim.j,
            prim.j_sym,
            prim.tr,
            reason = "rules for every derived family, to tidy a shown value: report text only. no_confusion's records a read where it fires; ap_c's goes by a count of arguments, with which any term that holds an ap_c was compiled (argued, not tested)"
            refl: prim.refl,
            return None;
            return None;
            return None;
            return r;
            return t;
            return true;
            Rule::Ap { refls, arity } => (args.len() >= *arity
            Rule::NoConf { np } => {
            Rule::Select {
            Rule::Select {
            Rule::Select {
            Rule::Select {
            rules,
            Some(if j < m {
            st.step();
            Tm::App(..) => {
            Tm::App(..) => {
            Tm::App(..) => {
            Tm::Con(c, _) => ok(c),
            Tm::Con(c, args) => {
            Tm::Con(c, fields) if c.data == s.data => {
            Tm::Def(d, _) => match (want, self.kit.rules.get(&d)) {
            Tm::Ext(x, b) => {
            Tm::ExtApp(run) => {
            Tm::ExtBody(fam, sys) => {
            Tm::ExtLam(x, b) => {
            Tm::ILam(x, b) => {
            Tm::Lam(x, b) => {
            Tm::Pi(x, a, b) => {
            Tm::Proj(u, f) => match ts.get(u) {
            Tm::Proj(u, f) => {
            Tm::Rec(fs) => {
            Tm::RecTy(fs) => {
            Tm::Sys(_) | Tm::LamP(..) | Tm::CLam(..) | Tm::Bind(..) => t,
            Tm::Type(l) => {
            Tm::Var(ix) => match st.m.view(st.peek(k.value(st, ix.0))) {
            Want::Con => Some(c),
            Want::Refl => (c == self.kit.refl).then_some(c),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => (args.len() >= *arity && self.is(k, st, args[*proof], Want::Refl).is_some())
            } else {
            } else {
            })
            })
            },
            },
            },
            },
            },
            },
            };
        #[expect(
        &mut self,
        &mut |ts, _, node| match ts.get(node) {
        &mut |ts, args: LevelArgs| {
        &self,
        );
        );
        );
        )]
        // (recurses once for each projection or (path) application at the head of another)
        // (what this call rewrites now depends on the limit's value: said to the cache. Not for a
        // its only redexes are the ones a toolkit rule exposes, and without one nothing is
        // post-order with an explicit stack: terms shown can be deeper than the thread's
        // rewritten under any budget. A caller that passed a BUILT term would break that.)
        // term with nothing of the toolkit in it: what callers pass is read back from values, so
        abandoned: Set::default(),
        args.push(a);
        args: &[TmId],
        args: &[TmId],
        arity: usize,
        arity: usize,
        el,
        el.seen.limit_felt(super::error::Limit::Steps);
        for &(p, n) in summands {
        for (s, decl) in el.seen.every_derived_with_its_declaration() {
        for _ in 0..MAX_STEPS {
        h = f;
        if !seen.insert(t) {
        if !self.affordable(st, body, args) {
        if before >= SIZE_CAP || st.steps() > self.limit {
        if let Some(&r) = self.memo.get(&key) {
        if let Tm::Def(d, _) = ts.get(t)
        if self.abandoned.contains(&t) {
        if self.size(r) <= self.size(t) { r } else { t }
        k: &KCxt,
        kit,
        let (constant, summands) = l.summands();
        let at = decl.elim_prefix(s.sort);
        let before = self.size(t);
        let decl = self.el.data_read(s.data)?;
        let done = |this: &mut Self, cur: TmId| {
        let key = (t, k.lvl().0);
        let m = args.len() as u32;
        let mut cost = self.size(body) as u64;
        let mut cur = self.step(k, st, t)?;
        let mut out = Level::constant(small(constant));
        let mut rules = Map::default();
        let mut stack = vec![(t, false)];
        let n = args.len() as u32;
        let np = decl.nparams();
        let ok = |c: ConRef| match want {
        let prim = el.seen.prim()?;
        let r = self.walk(k, st, r);
        let r = self.walk_node(k, st, t);
        let refl = || ts.add(Tm::Con(self.kit.refl, ts.args(&[])));
        let scrut = *args.get(at)?;
        let shared = &args[..decl.elim_shared()];
        let sizes: Vec<u64> = args.iter().map(|&a| self.size(a) as u64).collect();
        let small = |n: u64| u32::try_from(n).expect("levels in terms are small");
        let Some(r) = self.reduce(k, st, t) else {
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        limit: 0,
        ls: antt_terms::syntax::LevelArgs,
        map_vars_with(ts, st, body, 0, false, &mut |_, under, i| {
        match rule {
        match self.el.terms().get(a) {
        match ts.get(scrut) {
        match ts.get(t) {
        match ts.get(t) {
        memo: Map::default(),
        None
        out
        proof: usize,
        r
        refls: std::ops::Range<usize>,
        result: usize,
        return false;
        return t;
        return t;
        rule: &Rule,
        rules.insert(
        rules.insert(
        rules.insert(
        s: SortRef,
        self.abandoned.insert(t);
        self.affordable(st, body, args)
        self.memo.insert(key, r);
        self.sizes[&t]
        sizes: Map::default(),
        Some(&mut super::termmap::NodeMemo::default()),
        Some(map_vars_with(ts, st, body, 0, false, &mut |s, under, i| {
        Some(Toolkit {
        st,
        st.probe_stack();
        st.probe_stack();
        st.step();
        st.steps() + cost <= self.limit
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        t,
        ts,
        ts.each_child(t, &mut |c| todo.push(c));
        ts: &Terms,
        while let Some((u, done)) = stack.pop() {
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
        })
        }))
        });
        },
        },
        };
        };
        };
    (h, args)
    )
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    // the call's rewriting budget: WORK steps a node — and never more than a sixteenth of what
    // the declaration has left, so that no number of calls can spend the declaration's steps
    // to the end by rewriting (each leaves fifteen sixteenths of what it found)
    /// (matches §7.9 defines solved equation variables so; read without forcing anything) — if it is
    /// (term, binder depth) ↦ its tidied form: a subterm reached again (a reduct re-presents the
    /// (the application stays): an infinitary recursive field, a literal, a composite, a path
    /// 3·|fields|
    /// [`MAX_STEPS`] did, the call's budget was not crossed meanwhile, and the result is a
    /// `body`, closed over exactly `args.len()` binders, instantiated at `args` without contracting
    /// `np` = |ps|
    /// `proof`) is
    /// `r : X' ps ē'`, by the hypothesis `elim_X'{ℓ̄} ps P̄ m̄ ē' r` (ē' instantiated at the
    /// `refl`: the first `arity` arguments replaced by the one at `result`
    /// `t` (its subterms already tidied) with its head rewritten ([`Self::reduce`]) and the
    /// `t` rewritten at its head by [`Self::step`] until no step applies (or the running term is
    /// `t` with its subterms tidied in place, then itself rewritten at the head ([`Self::reduce`])
    /// `tr A a P b e x ≡ x`, `J A a P d b p ≡ d`, `J' A b P d a e ≡ d` when the proof (`e`/`p`, at
    /// `Y.ap_c ps s̄ t̄ ē ≡ refl` when every `ē` (at `refls`) is `refl`; `arity` = |ps| +
    /// `Y.no_confusion ps R (c ā) t refl k ≡ k refl … refl` (one `refl` per field of `c`, and one
    /// a dimension VARIABLE, so no cofibration in the body needs deciding), ι for an eliminator
    /// and
    /// any redex that creates ([`super::termmap::instantiate_with`]) — or `None`, the step not
    /// arguments it was built from) is not walked twice. Sound because the binders the walk
    /// arguments, each sort's eliminator at them, the fields, the dimensions and `ℓ̄`. Not taken
    /// binder. Left as read back: a system's clauses (a path type's endpoints), a `coe`/`hcom`
    /// constructor `c v̄`, its method applied to each field followed, for a recursive field
    /// constructor at an endpoint.
    /// constructor, record and application arguments, `coe`/`hcom`-style arguments under no
    /// constructors are in place ([`Rule`]), β for a λ met by an argument (a dimension λ only by
    /// Counting the occurrences is itself a pass over `body`, charged.
    /// different term under [`GROWTH`] times `t`'s size (whether it is KEPT is [`Self::settle`]'s
    /// dimension variables, the declaration's derived right-hand side instantiated at the shared
    /// each of its occurrences under a binder (an occurrence under none shares the argument).
    /// enters are plain variables, so a term reads the same under any of them at one depth.
    /// fieldless constructor, which is `refl`, counts).
    /// if it is an application or projection. Entered: `λ`, `Π` and dimension binders,
    /// line, a proof or cofibration λ. (`k` follows the binders only so that [`Self::is`] can
    /// literal — and, so that those can meet, a step inside the head of a projection or of a
    /// look a variable up; nothing is evaluated.)
    /// met by a point or path constructor of its type ([`Self::iota`]), a projection from a record
    /// more):
    /// Node count of the term as a TREE below `t` (a shared subterm counted each time it is
    /// one an earlier rewrite gave up on): `Some` if at least one step applied, no more than
    /// One rewrite at the head of `t`, or `None` if none applies: a toolkit rule whose `refl`s or
    /// one, and for `Want::Refl` if it is `refl` (the bare `Y.ap_c` of a parameterless type's
    /// parameters,
    /// past it [`Self::reduce`] takes no further step, and [`Self::affordable`] refuses a
    /// path application.
    /// POINT
    /// reached, as a reader meets it), capped at [`SIZE_CAP`]; memoized per node, so sizing every
    /// reduct's own subterms tidied in turn — if that comes out no larger than `t`; else `t`.
    /// same budget rule as [`Self::instantiate`]. (`instantiate` is for a CLOSED body.)
    /// substitution that would cross it
    /// subterm of a term is linear in it.
    /// subterms whose rewrite ran out of budget: met again inside an enclosing redex's reduct,
    /// taken, if that would take the current rewrite past its budget ([`Self::affordable`]).
    /// test, after its subterms are tidied); `None` (keep `t`) otherwise.
    /// the application is full.
    /// The body of `λ x₁ … x_m. body` met by `args` (`args[0]` for `x₁`): those indices replaced,
    /// the body's other free indices lowered by `m`, nothing contracted — or `None` under the
    /// the call's budget: a step per node of `body`, plus a copy of an argument for
    /// The constructor the term `a` is — written, or the value the context holds for a variable
    /// the earlier fields and the level arguments `ℓ̄`); at a PATH constructor `c{ℓ̄} ps v̄ ī` at
    /// the elaboration-step count at which this call's rewriting budget runs out ([`WORK`]):
    /// The toolkit rule's right-hand side for `d args`, if its `refl`s/constructors are in place
    /// they are not stepped into a second time
    /// tree sizes, memoized ([`Self::size`])
    /// Whether substituting `args` for `body`'s innermost `args.len()` free indices stays within
    /// ι for `elim_X{ℓ̄} ps P̄ m̄ ē (c …) rest` on terms, as `Ev::elim_apply` computes it: at a
    abandoned: Set<TmId>,
    Ap {
    args.iter().fold(h, |f, &a| ts.add(Tm::App(f, a)))
    args.reverse();
    Con,
    el.with_patterns_folded(k, st, t)
    el: &'e Elab<'a>,
    false
    fn affordable(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> bool {
    fn beta(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> Option<TmId> {
    fn by_rule(
    fn instantiate(&mut self, st: &mut Reader<'_, '_>, body: TmId, args: &[TmId]) -> Option<TmId> {
    fn iota(
    fn is(&self, k: &KCxt, st: &mut Reader<'_, '_>, a: TmId, want: Want) -> Option<ConRef> {
    fn of(el: &Elab<'_>) -> Option<Toolkit> {
    fn reduce(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> Option<TmId> {
    fn settle(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    fn size(&mut self, t: TmId) -> usize {
    fn step(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> Option<TmId> {
    fn walk(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    fn walk_node(&mut self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    if given.is_empty() {
    if left / 16 < own && mentions_toolkit(el, t) {
    kit: Toolkit,
    let given: Vec<Level> = (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect();
    let left = el.seen.max_steps().saturating_sub(st.steps());
    let mut args = Vec::new();
    let mut h = t;
    let mut seen: Set<TmId> = Set::default();
    let mut tidy = Tidy {
    let mut todo = vec![t];
    let own = WORK * tidy.size(t) as u64 + 256;
    let Some(kit) = Toolkit::of(el) else {
    let Some(kit) = Toolkit::of(el) else {
    let subst = |l: &Level| -> Level {
    let t = toolkit_computed(el, k, st, t);
    let ts = el.terms();
    limit: u64,
    map_term(
    memo: Map<(TmId, u32), TmId>,
    NoConf { np: usize },
    Refl,
    refl: ConRef,
    rules: Map<DefId, Rule>,
    Select {
    sizes: Map<TmId, usize>,
    tidy.limit = st.steps() + own.min(left.min(st.steps_left()) / 16);
    tidy.walk(k, st, t)
    while let Some(t) = todo.pop() {
    while let Tm::App(f, a) = ts.get(h) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! ([`WORK`]): linear in what is read back, the same kind of charge as read-back's own —
//! [`tidy`] rewrites such a term for display only, ON TERMS: where a toolkit definition stands
//! `refl` proofs; folded, it reads as that eliminator stuck on `Prim.tr … refl x`, kilobytes long,
//! `Y.ap_c`, `Y.no_confusion`. Beneath a match with index equations (matches §11.5 rule 3) a sibling
//! a fixed number per node of the term and at a fraction of what the declaration has left
//! applied to the `refl`s or constructors its computation rule needs, the rule's right-hand side
//! case's value or a path constructor's prescribed face is the compiled eliminator applied to
//! computes by (the table in s7), so the result is definitionally the input. (When the store
//! definition is unfolded, a user's least of all — so the only cost is steps, budgeted per call at
//! Display tidying (docs/elaborator/s7-report-and-formatter.md §7.2 "As built", which has the
//! from finishing the budget alone). Each rewrite is one of the equations the kernel
//! has a scoped step allowance this should become the kernel's own evaluation under one, and
//! head, and a rewritten subterm is kept only if, its own subterms tidied too, it is no larger
//! node, and the costing of the one step that would cross it; the cap only keeps the rewriting
//! replaces it; the β-redexes and eliminator-at-constructor redexes that exposes are taken the
//! rule table). A value SHOWN — in a goal, in a message — is read back with definitions folded,
//! same way (substitution; the method applied to the fields and hypotheses), step by step at the
//! spent, like it, in the middle of the declaration's elaboration, so a declaration already
//! than what it replaces. Nothing is evaluated — the kernel's evaluator is not called and no
//! the rewriting below be deleted.)
//! unifier's toolkit is a set of definitions too: `Prim.tr`, `Prim.J`, `Prim.J'` and §6.7's
//! where the value is `suc k`.
//! which keeps `add n m` from printing as an eliminator. The index
//! within that margin of its limit can cross it (outside the budget: the walk, a step per
/// (plus a small constant) on rewriting — substitution is charged a step per node it visits —
/// `h` applied to `args` in order.
/// `t` — a term read back legibly in `k` — with the toolkit computed away wherever that leaves
/// `t`, a term scoped under a data declaration's level parameters (its derived terms are), at the
/// `Type ℓ` and level-argument list — what the evaluator's level environment does for the value.
/// A rewrite whose running term reaches this many times the subterm's size is abandoned (β
/// a smaller term (module doc).
/// A toolkit definition's computation rule, by argument positions counted past the level
/// after which every further rewrite is abandoned and the rest of the term left as read back.
/// An application's head and arguments, first argument first.
/// arguments (the table in s7 §7.2; derived.rs's module doc and prelude/Prim.antt are the
/// can grow a term before the toolkit shrinks it; the final test is "no larger", after the
/// definitions).
/// Does `t` mention a toolkit definition at all (something [`tidy`] might compute away)? A walk
/// Head steps one subterm's rewrite may take before it is abandoned.
/// level arguments `ls` an eliminator of it carries: parameter `k` becomes `ls[k]` in every
/// of the term graph, each node once; nothing is evaluated and no step is counted.
/// One [`tidy`] call may spend this many elaboration steps per node of the term it is given
/// reduct's own subterms are tidied).
/// size is never replaced.
/// Sizes are compared up to this many nodes: counting stops here, so a subterm of at least this
/// What [`Tidy::is`] asks of an argument term.
const GROWTH: usize = 4;
const MAX_STEPS: usize = 1 << 8;
const SIZE_CAP: usize = 1 << 14;
const WORK: u64 = 8;
enum Rule {
enum Want {
fn at_levels(ts: &Terms, st: &mut Reader<'_, '_>, t: TmId, ls: LevelArgs) -> TmId {
fn respine(ts: &Terms, h: TmId, args: &[TmId]) -> TmId {
fn spine(ts: &Terms, t: TmId) -> (TmId, Vec<TmId>) {
fn toolkit_computed(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
impl Tidy<'_, '_> {
impl Toolkit {
pub(crate) fn mentions_toolkit(el: &Elab<'_>, t: TmId) -> bool {
pub(crate) fn tidy(el: &Elab<'_>, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
struct Tidy<'e, 'a> {
struct Toolkit {
use antt_terms::data::FieldKind;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DefId, LevelArgs, SortRef, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use super::Elab;
use super::termmap::{instantiate_with, map_term, map_vars_with};
}
}
}
}
}
}
}
}
}
}
}
}
