




























































                                let d = shift(ts, s, d, n);
                                Some(subst0(ts, s, b, d))
                            _ => None,
                            Some(Tm::ExtLam(_, b)) => {
                            }
                        (i, at) = (i - scopes[at].1, scopes[at].2);
                        .find(|it| it.0 == label) =>
                        .map(|k| ts.field(all, k))
                        _ => r,
                        break;
                        None => r,
                        peeled = match peeled.map(|p| ts.get(p)) {
                        Some(p) => rewrap_lets(ts, lets, p),
                        Tm::InS(x) => rewrap_lets(ts, lets, x),
                        };
                    (body, Some(u))
                    (f, None)
                    (field.1, None)
                    (of, None)
                    (value, None)
                    _ => shift_a_graph(ts, s, arg, under),
                    around.pop();
                    around.pop();
                    around.push(Around::Argument((u, scope)));
                    around.push(Around::Field(label));
                    for &d in dims {
                    if let Some(field) = (0..all.len())
                    let (head, dims) = (v[0], &v[1..]);
                    let (lets, core) = under_lets(ts, head);
                    let (lets, core) = under_lets(ts, p);
                    let mut at = scope;
                    let mut peeled = Some(core);
                    let n = lets.len() as u32;
                    let Some((value, its)) = scopes[at].0 else {
                    let v = ts.arg_vec(args);
                    match peeled {
                    match ts.get(core) {
                    scope = its;
                    Some(&Around::Argument(u)),
                    Tm::Lam(_, body) | Tm::ILam(_, body) | Tm::CLam(_, body) | Tm::LamP(_, body),
                    Tm::Var(a) if a.0 + under == i.0 => node,
                    ts.get(core)
                    while i >= scopes[at].1 {
                    }
                    }
                    }
                    }
                    };
                && let Some(i) = (0..fs.len()).find(|&i| ts.field(fs, i).0 == fld)
                && let Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) =
                && let Tm::Rec(fs) = ts.get(core)
                (
                (Tm::App(f, u), _) => {
                (Tm::Let(_, _, value, body), _) => (body, Some((value, scope))),
                (Tm::Proj(of, label), _) => {
                (Tm::Rec(all), Some(&Around::Field(label)))
                (Tm::The(_, it), _) => (it, None),
                (Tm::Var(Ix(mut i)), _) => {
                ) => {
                .collect();
                .collect();
                .enumerate()
                .expect("a substituted level stays below the arithmetic bound");
                .expect("every remaining form is a cubical-fragment form with a shape");
                .iter()
                .map(|(k, &(n, a))| (n, g(a, k as u32, f)))
                .map(|i| ts.level(there(&ts.level_arg(args, i))))
                .map_shape(t, &mut |c, k| g(c, k, f))
                // (0 is xₖ, k-1 is x₁)
                // (a pass that was cut short has left nodes unshifted)
                0 => self.answered.remove(&it),
                _ => 0,
                _ => break,
                _ => None,
                _ => r,
                _ => self.from.insert(self.answered[&it], it.0),
                _ => ts.add(Tm::Var(Ix(i.0 - k))),
                _ if spare.passes_by(node) => Some(node),
                assert!(j < k, "a closed solution mentions only its own binders");
                assert!(j < k, "a closed solution mentions only its own binders");
                bytes: 0,
                j if j < k => shift_sparing(ts, s, args[(k - 1 - j) as usize], under, spare),
                let a = shift(ts, s, u2, lets.len() as u32);
                let arg = args[(k - 1 - j) as usize];
                let j = i.0 - under; // 0 is xₖ, k-1 is x₁
                let j = i.0 - under; // 0 is xₖ, k-1 is x₁
                let r = subst0(ts, s, b, a);
                limit: 0,
                resource: antt_terms::store::Resource::Steps,
                return (None, visited);
                return false;
                return r;
                return t;
                return t;
                rewrap_lets(ts, lets, r)
                rewrap_lets(ts, lets, ts.field(fs, i).1)
                scope = scopes.len() - 1;
                scopes.push((bound, 1, scope));
                shift_sparing(ts, s, args[(k - 1 - j) as usize], under, spare)
                Some(match ts.get(arg) {
                steps: 0,
                t
                t
                t
                t
                t
                t
                t
                t
                t
                t
                t
                t
                t
                Tm::ExtApp(args) => {
                Tm::OutS(p) => {
                Tm::Var(i) => (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by)))),
                Tm::Var(Ix(i)) => i.saturating_add(1),
                ts.add(Tm::App(f2, u2))
                ts.add(Tm::App(h2, u2))
                ts.add(Tm::Con(c, ts.args(&new)))
                ts.add(Tm::Con(c, ts.args(&new)))
                ts.add(Tm::Let(x, a2, d2, u2))
                ts.add(Tm::Let(x, a2, d2, u2))
                ts.add(Tm::Pi(x, a2, b2))
                ts.add(Tm::Pi(x, a2, b2))
                ts.add(Tm::Proj(u2, fld))
                ts.add(Tm::Rec(ts.fields(&new)))
                ts.add(Tm::Rec(ts.fields(&new)))
                ts.add(Tm::RecTy(ts.fields(&new)))
                ts.add(Tm::RecTy(ts.fields(&new)))
                ts.add(Tm::The(a2, u2))
                ts.add(Tm::The(a2, u2))
                {
                }
                }
                }
                }
                }
                }
                }
                })
            .expect("every remaining form is a cubical-fragment form with a shape"),
            .map_shape(t, &mut |c, _binders| go(c))
            // (`instantiate`/`subst0` on a body that applies its parameter,
            // (`vproj`, `cap` and the Kan operations check their principal against the type they
            // (Any rebuilt application with an abstraction for its head is reduced, so a
            // (as a limit on steps is raised: no panic hook runs, so nothing is printed)
            // (both, too, beneath the leading `let`s of an inlined lifted definition)
            // (the kernel has evaluated the definition at these arguments)
            // `(⟨ī⟩ t) @ r̄` (one abstraction peeled per dimension; rebuilt if it runs out) and
            // `out_s (in_s t)`
            // App, Proj, ExtApp and OutS are the complete list
            // carry, and a constructor under its eliminator is a checked argument):
            // checkable only, so the redex must go — hereditarily: `subst0` comes back here.
            // definition (`under_lets`): reduced beneath them.
            // neither of which writes a redex; an unchanged one is returned as it was above.)
            // redex already written whose argument changed goes too — β-equal, and the terms
            // rewrite put an introduction there, for the same reason as `App` and `Proj` above —
            // that come through here are read back from values or built by the elaborator,
            // The abstraction may stand under the leading `let`s of an inlined lifted
            // the other two eliminations the kernel INFERS the principal of, reduced when the
            // the parameter now a λ). The kernel infers an application's head and a λ is
            // β: the rewrite put an abstraction where a variable stood in head position
            // ι, for the same reason: a record literal under a projection is not inferred
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Tm::Lam(*x, body),
            _ if spare.passes_by(node) => Some(node),
            _ if spare.passes_by(node) => Some(node),
            _ if spare.passes_by(node) => Some(node),
            all.free = all.free.max(its.free.saturating_sub(binds));
            all.tree = all.tree.saturating_add(its.tree);
            antt_terms::ErrorKind::ResourceLimit,
            antt_text::words::in_words(&limit).to_string(),
            Around::Argument(u) => Some(u),
            Around::Field(_) => None,
            assert!(j < k, "a closed solution mentions only its own binders");
            continue;
            continue;
            continue;
            free: match ts.get(node) {
            if (a2, b2) == (a, b) {
            if (a2, b2) == (a, b) {
            if (a2, d2, u2) == (a, d, u) {
            if (a2, d2, u2) == (a, d, u) {
            if (a2, u2) == (a, u) {
            if (a2, u2) == (a, u) {
            if (f2, u2) == (f, u) {
            if (h2, u2) == (h, u) {
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
            if bound.is_some() {
            if contract
            if contract
            if new == old {
            if new == old {
            if new == old {
            if new == old {
            if new == old {
            if new == old {
            if r == t || !contract {
            if todo.len() >= left {
            if u2 == u {
            if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) }
            if visited > limit {
            left -= 1;
            let (a2, b2) = (g(a, 0, f), g(b, 1, f));
            let (a2, b2) = (go(a), go(b));
            let (a2, d2, u2) = (g(a, 0, f), g(d, 0, f), g(u, 1, f));
            let (a2, d2, u2) = (go(a), go(d), go(u));
            let (a2, u2) = (g(a, 0, f), g(u, 0, f));
            let (a2, u2) = (go(a), go(u));
            let (f2, u2) = (go(f), go(u));
            let (h2, u2) = (g(h, 0, f), g(u, 0, f));
            let (lets, core) = under_lets(ts, h2);
            let (lets, core) = under_lets(ts, u2);
            let (next, bound) = match (ts.get(t), around.last()) {
            let b2 = g(b, 1, f);
            let b2 = go(b);
            let ids: Vec<_> = (0..args.len())
            let its = known[&child];
            let j = i.0 - under; // 0 is xₖ, k-1 is x₁
            let new: Vec<_> = old
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            let new: Vec<_> = old.iter().map(|&(n, a)| (n, g(a, 0, f))).collect();
            let new: Vec<_> = old.iter().map(|&a| g(a, 0, f)).collect();
            let new: Vec<_> = old.iter().map(|&a| go(a)).collect();
            let old: Vec<_> = (0..args.len()).map(|k| ts.arg(args, k)).collect();
            let old: Vec<_> = (0..args.len()).map(|k| ts.arg(args, k)).collect();
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let part = (at[p.0 as usize].plus(small(n)))
            let r = ts
            let u2 = g(u, 0, f);
            let u2 = go(u);
            match spare.left.get() {
            match ts.get(node) {
            match ts.get(r) {
            met.push((node, under));
            None => std::panic::resume_unwind(Box::new(antt_terms::store::ResourceLimitExceeded {
            None => t,
            None => t,
            None => t,
            None => t,
            None => t,
            return false;
            return false;
            return None;
            scopes.extend((binders > 0).then_some((None, binders, scope)));
            shift_with(ts, s, args[(k - 1 - j) as usize], under, contract)
            Some(left) => self.1 = left,
            Some(ls) => ts.add(Tm::DataTy(s, ls)),
            Some(ls) => ts.add(Tm::Def(d, ls)),
            Some(ls) => ts.add(Tm::Elim(s, ls)),
            Some(ls) => ts.add(Tm::PathCon(c, ls)),
            Some(ls) => ts.add(Tm::RecordTy(r, ls)),
            Some(ts.level_args(&ids))
            std::cmp::Ordering::Equal => Some(shift_with(ts, s, a, under, contract)),
            std::cmp::Ordering::Greater => Some(ts.add(Tm::Var(Ix(i.0 - 1)))),
            std::cmp::Ordering::Less => None,
            sum.max(&part)
            super::meta::stack_exhausted(self.0);
            t = next;
            Tm::CofType => Tm::CLam(*x, body),
            Tm::IType => Tm::ILam(*x, body),
            Tm::PrfType(p) => Tm::LamP(p, body),
            Tm::Type(l) => Some(ts.add(Tm::Type(ts.level(there(&ts.get_level(l)))))),
            Tm::Var(i) => (i.0 >= under).then(|| match i.0 - under {
            Tm::Var(i) => (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by)))),
            Tm::Var(i) => (i.0 >= under).then(|| {
            Tm::Var(i) => f(s, under, i),
            Tm::Var(i) => f(s, under, i),
            Tm::Var(i) if i.0 >= under => {
            todo.push((part, if binders > 0 { scopes.len() - 1 } else { scope }));
            tree: 1,
            visited += 1;
            work.extend(children.iter().map(|(child, _)| (*child, false)));
            work.push((node, true));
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
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            })),
            }),
            }),
            },
            };
            };
        && let Some(&r) = answered.get(&(t, under))
        && let Some(&r) = memo.get(&t)
        && mark(ts, a) == mark(ts, b)
        && parts(a) == parts(b)
        &mut self,
        &mut |_, under, node| match ts.get(node) {
        &mut |s, under, i| match i.0.cmp(&under) {
        &mut |s, under, node| match ts.get(node) {
        &mut |s, under, node| match ts.get(node) {
        &mut |s, under, node| match ts.get(node) {
        &mut |s, under, t| match ts.get(t) {
        &mut |s, under, t| match ts.get(t) {
        &mut |ts, _, node| match ts.get(node) {
        &mut |ts, args: LevelArgs| {
        (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by))))
        (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by))))
        (i.0 >= under).then(|| {
        (summands.iter()).fold(Level::constant(small(constant)), |sum, &(p, n)| {
        (t, under): (TmId, u32),
        );
        // (a pass recurses a frame per level, and no probed descent went down a numeral's term first)
        // (a proposition symbol `Υ d`, which has no parts and no level arguments: the kind of node tells it from a call of `d`)
        // (an extension type with no face has an empty system that was not passed over)
        // (its own: the pass counts no step of the task's, so it meets no other limit on steps)
        // the cubical fragment: the kernel's generic rebuild over the node's shape (it allocates
        // the node anew; its children are shared when unchanged)
        0,
        0,
        0,
        0,
        0,
        0,
        _ => Mark::None,
        _ => None,
        _ => ts
        _ => {
        answered.insert((t, under), r);
        Argument(At),
        body = ts.add(match ts.get(*dom) {
        body,
        body,
        body,
        body,
        by: u32,
        contract,
        contract,
        doms.push((x, dom));
        e
        e.limit = Some(limit.resource);
        Err(limit) => std::panic::resume_unwind(Box::new(limit)),
        Err(limit) if limit.resource == antt_terms::store::Resource::Steps => None,
        Field(Name),
        for (child, binds) in children {
        for (part, binders) in parts.drain(..) {
        for it in met {
        if !of_one_kind(ts, x, y) || xs.len() != ys.len() {
        if !seen_to {
        if known.contains_key(&node) {
        if matches!(ts.get(y), Tm::ExtBody(..)) && empty(xs[1]) != empty(ys[1]) {
        if n > limit {
        if self.0.exhausted() {
        if x == y || empty(y) || !seen.insert((x, y)) {
        known.insert(node, all);
        let (constant, summands) = l.summands();
        let (xs, ys) = (ts.children(x), ts.children(y));
        let children = ts.children_under(node);
        let index = i + under + if i < above { 0 } else { by };
        let made = map_nodes_remembering(ts, s, t, under, false, shifted, Some(&mut self.answered));
        let mut all = Measure {
        let mut e = antt_text::refusal::Refusal::new(
        let mut met = Vec::new();
        let mut parts = 0;
        let shifted = &mut |_: &mut S, under: u32, node| {
        let small = |n: u64| u32::try_from(n).expect("levels in terms are small");
        lets.push((x, a, d));
        loop {
        made
        map_nodes_remembering(ts, s, c, under + k, contract, f, answered.as_deref_mut())
        match self.1.checked_sub(1) {
        memo.insert(t, r);
        n += 1;
        Ok(made) => Some(made),
        Ok::<_, std::convert::Infallible>(ts.add(Tm::Var(Ix(index))))
        pairs.extend(xs.into_iter().zip(ys));
        parts
        return r;
        return r;
        return r;
        return r;
        return t;
        return t;
        return t;
        return t;
        return t;
        s,
        s,
        s,
        s,
        s,
        s,
        s,
        s,
        s.step();
        s: &mut S,
        self.0.probe_stack();
        self.0.probe_stack();
        self.0.probe_stack();
        self.0.probe_stack();
        self.1.set(self.1.get().saturating_sub(1));
        self.from.get(&t).copied().unwrap_or(t)
        self.left.get() == 0 || self.known.get(&t).is_some_and(|its| its.free == 0)
        self.probe_stack();
        self.probe_stack();
        self.probe_stack();
        self.probe_stack();
        Some(&mut Default::default()),
        Some(&mut NodeMemo::default()),
        Some(answered),
        spare: Sparing<'_>,
        t = body;
        t = ts.add(Tm::Let(x, a, d, t));
        t = u;
        t,
        t,
        t,
        t,
        Tables::step(self);
        Tm::App(f, u) => {
        Tm::App(h, u) => {
        Tm::CofSym(d) => Mark::Def(d, Vec::new()),
        Tm::Con(c, _) => Mark::Con(c, Vec::new()),
        Tm::Con(c, args) => {
        Tm::Con(c, args) => {
        Tm::DataTy(s, ls) => match largs(ts, ls) {
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => Mark::Sort(s, levels(ls)),
        Tm::Def(..)
        Tm::Def(d, ls) => Mark::Def(d, levels(ls)),
        Tm::Def(d, ls) => match largs(ts, ls) {
        Tm::Elim(s, ls) => match largs(ts, ls) {
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::Lam(x, b) => {
        Tm::Lam(x, b) => {
        Tm::Let(_, _, d, u) if keeps_an_annotation(ts, t) => Some(subst0_with(ts, s, u, d, false)),
        Tm::Let(x, a, d, u) => {
        Tm::Let(x, a, d, u) => {
        Tm::Lit(l) => Mark::Lit(l),
        Tm::Meta(m) => Mark::Meta(m),
        Tm::PathCon(c, ls) => Mark::Con(c, levels(ls)),
        Tm::PathCon(c, ls) => match largs(ts, ls) {
        Tm::Pi(x, a, b) => {
        Tm::Pi(x, a, b) => {
        Tm::Proj(_, f) => Mark::Fields(vec![f]),
        Tm::Proj(u, f) => {
        Tm::Proj(u, fld) => {
        Tm::Rec(fs) => {
        Tm::Rec(fs) => {
        Tm::RecordTy(r, ls) => Mark::Record(r, levels(ls)),
        Tm::RecordTy(r, ls) => match largs(ts, ls) {
        Tm::RecTy(fs) => {
        Tm::RecTy(fs) => {
        Tm::RecTy(fs) | Tm::Rec(fs) => Mark::Fields(names(fs)),
        Tm::The(a, u) => {
        Tm::The(a, u) => {
        Tm::Type(l) => Mark::Type(ts.get_level(l)),
        Tm::Var(_) => t,
        Tm::Var(_) | Tm::Meta(_) | Tm::Type(_) => t,
        Tm::Var(i) => Mark::Var(i),
        todo.extend(around.drain(..).filter_map(|it| match it {
        true,
        true,
        true,
        true,
        true,
        ts,
        ts,
        ts,
        ts,
        ts,
        ts,
        ts,
        ts,
        ts.each_child(t, &mut |_| parts += 1);
        ts.each_child(u, &mut |part| stack.push(part));
        ts.push_children_under(t, 0, &mut parts);
        ts: &Terms,
        Uncounted(stack)
        under,
        | Tm::DataTy(..)
        | Tm::Elim(..)
        | Tm::Meta(_)
        | Tm::PathCon(..)
        | Tm::RecordTy(..) => t,
        | Tm::Type(_)
        |ls: antt_terms::syntax::LevelArgs| (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect();
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }));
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
        },
        },
        },
        },
        },
        };
        };
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    (doms, t)
    (known.get(&t).copied(), visited)
    (lets, t)
    )
    )
    )
    )
    )
    )
    )
    )
    ) -> TmId {
    // (a node, and whether its children have been seen to)
    // (this test comes first: in an empty context `depth - 1` overflows)
    // (what the binder's variable stands for, if it is written out; how many binders; the place of the next ones further out)
    // (what the unwind leaves is harmless: nodes that nothing names, a memo that is dropped, and of an admission an id that is spent in a group that is withdrawn)
    /// `stack`: the task's.
    /// `t`, which stands under `under` binders, shifted by `by` past them, sparing as [`shift_sparing`] does. A node that was shifted before becomes the same node again.
    /// A term, and its innermost binders' place in `scopes`.
    /// Checks the stack, and counts nothing: for a pass that recurses somewhere else than from node to node.
    /// For a pass inside a kernel task, which catches the unwind as its declaration's refusal.
    /// its nodes, shared subterms counted each time they are reached (it stops counting at `u32::MAX`)
    /// one more than its greatest free index; 0: it has no free variable
    /// pass answers is not what it was asked for, and [`outside_a_task_at_a_charge`] says so.
    /// The node of which the shift made `t`, or `t`.
    /// Whether the pass does not enter `t`: `t` is known to have no free variable, so it is the same under any binders. Or nothing is left to visit: then what the
    a: TmId,
    answered: &mut Answered,
    answered: Answered,
    antt_terms::store::catch_resource_limit(|| pass(&mut Uncounted(stack))).map_err(|limit| {
    args: &[TmId],
    args: &[TmId],
    args: &[TmId],
    args: &[TmId],
    body
    body: TmId,
    body: TmId,
    body: TmId,
    body: TmId,
    body: TmId,
    by: u32,
    by: u32,
    Con(antt_terms::syntax::ConRef, Vec<antt_terms::level::Level>),
    contract: bool,
    contract: bool,
    contract: bool,
    contract: bool,
    contract: bool,
    contract: bool,
    contract: bool,
    contract: bool,
    Def(antt_terms::syntax::DefId, Vec<antt_terms::level::Level>),
    enum Around {
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    Fields(Vec<antt_terms::syntax::Name>),
    fn passes_by(&self, t: TmId) -> bool {
    fn probe(&mut self) {
    fn probe(&mut self) {
    fn probe(&mut self) {
    fn probe(&mut self) {
    fn probe(&mut self);
    fn probe_stack(&self) {
    fn step(&mut self) {
    fn step(&mut self) {
    fn step(&mut self) {
    fn step(&mut self) {
    fn step(&mut self);
    for (x, a, d) in lets.into_iter().rev() {
    for (x, dom) in doms.iter().rev() {
    from: crate::hash::Map<TmId, TmId>,
    if at.is_empty() {
    if by == 0 {
    if by == 0 {
    if by == 0 {
    if by == 0 {
    if let Some(answered) = &answered
    if let Some(answered) = answered {
    if let Some(memo) = &memo
    if let Some(memo) = memo {
    if let Some(r) = f(s, under, t) {
    if let Some(r) = replace(ts, s, t) {
    instantiate_with(ts, s, body, args, true)
    known: &mut Measures,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
    let (mut around, mut parts) = (Vec::new(), Vec::new());
    let (mut todo, mut left) = (vec![(t, 0)], limit);
    let answer = outside_a_task(stack, |s| pass(&mut Charged(s, spare.left)))?;
    let empty = |t: TmId| matches!(ts.get(t), Tm::Sys(faces) if faces.is_empty());
    let free = ix.0.checked_sub(under)?;
    let k = args.len() as u32;
    let k = args.len() as u32;
    let k = args.len() as u32;
    let k = args.len() as u32;
    let levels =
    let mut bounded = Bounded(Uncounted(stack), most);
    let mut doms = Vec::new();
    let mut g = |c: TmId, k: u32, f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>| {
    let mut go = |c: TmId| map_term(ts, s, c, memo.as_deref_mut(), replace, largs);
    let mut lets = Vec::new();
    let mut n = 0usize;
    let mut pairs = vec![(a, b)];
    let mut scopes: Vec<(Option<At>, u32, usize)> = vec![(None, u32::MAX, 0)];
    let mut seen: crate::hash::Set<(TmId, TmId)> = crate::hash::Set::default();
    let mut stack = vec![t];
    let mut visited = 0;
    let mut work = vec![(t, false)];
    let names = |fs: antt_terms::syntax::Fields| (0..fs.len()).map(|i| ts.field(fs, i).0).collect();
    let Ok(t) = ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
    let parts = |t| {
    let r = map_a_node(ts, s, t, under, contract, f, answered.as_deref_mut());
    let r = map_term_node(ts, s, t, memo.as_deref_mut(), replace, largs);
    let there = |l: &Level| {
    limit: usize,
    Lit(antt_terms::syntax::LitId),
    map_nodes(
    map_nodes(
    map_nodes(
    map_nodes(
    map_nodes_remembering(
    map_nodes_remembering(
    map_nodes_remembering(ts, s, t, 0, contract, f, Some(&mut Default::default()))
    map_nodes_remembering(ts, s, t, under, contract, f, None)
    map_nodes_remembering(ts, s, t, under, false, f, Some(&mut Default::default()))
    map_term(
    map_vars_of_a_graph(ts, s, t, &mut |_, under, i| {
    map_vars_with(
    map_vars_with(ts, s, body, 0, contract, &mut |s, under, i| {
    map_vars_with(ts, s, t, 0, contract, &mut |_, under, i| {
    map_vars_with(ts, s, t, under, true, f)
    match antt_terms::store::catch_resource_limit(|| pass(&mut bounded)) {
    match ts.get(t) {
    match ts.get(t) {
    match ts.get(t) {
    match ts.get(t) {
    matches!(ts.get(t), Tm::Let(x, _, d, _) if &*ts.name_str(x) == "_" && ts.get(d) == Tm::Var(Ix(0)))
    Meta(antt_terms::syntax::MetaId),
    most: u64,
    mut answered: Option<&mut Answered>,
    mut answered: Option<&mut Answered>,
    mut memo: Option<&mut NodeMemo>,
    mut memo: Option<&mut NodeMemo>,
    None,
    Ok((spare.left.get() > 0).then_some(answer))
    pass: impl FnOnce(&mut Bounded) -> R,
    pass: impl FnOnce(&mut Charged<'_>) -> R,
    pass: impl FnOnce(&mut Uncounted) -> R,
    pub fn shift<S: Steps>(
    pub fn was(&self, t: TmId) -> TmId {
    pub free: u32,
    pub known: &'a Measures,
    pub left: &'a std::cell::Cell<usize>,
    pub tree: u32,
    pub(crate) fn in_a_task(stack: StackBudget) -> Uncounted {
    r
    r
    Record(antt_terms::syntax::RecordId, Vec<antt_terms::level::Level>),
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    s.step();
    s.step();
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    shift_with(ts, s, t, by, true)
    Some(depth - 1 - free)
    Some(n)
    Sort(antt_terms::syntax::SortRef, Vec<antt_terms::level::Level>),
    spare: Sparing<'_>,
    spare: Sparing<'_>,
    spare: Sparing<'_>,
    spare: Sparing<'_>,
    stack.check_thread();
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    std::mem::discriminant(&ts.get(a)) == std::mem::discriminant(&ts.get(b))
    subst0_with(ts, s, body, a, true)
    t
    t
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    true
    true
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    type At = (TmId, usize);
    Type(antt_terms::level::Level),
    under: u32,
    under: u32,
    under: u32,
    under: u32,
    under: u32,
    under: u32,
    Var(Ix),
    while let Some((mut t, mut scope)) = todo.pop() {
    while let Some((node, seen_to)) = work.pop() {
    while let Some((x, y)) = pairs.pop() {
    while let Some(u) = stack.pop() {
    while let Tm::Let(x, a, d, u) = ts.get(t) {
    while let Tm::Pi(x, dom, body) = ts.get(t) {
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
    })
    })
    })
    })
    });
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Hash)]
#[derive(Default)]
) -> (Option<Measure>, usize) {
) -> Option<R> {
) -> Result<Option<R>, antt_text::refusal::Refusal> {
) -> Result<R, antt_text::refusal::Refusal> {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
) -> TmId {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Every pass counts one step for each node that it visits ([`Steps`]): the terms are shared graphs, and a chain of solutions that each name the next twice is a tree of 2ⁿ nodes over n stored ones.
//! Structural maps over kernel terms: rebuild a term with some nodes replaced, under binders and through every form. The cubical fragment goes through the kernel's own `Terms::map_shape`.
/// (the term is a graph: a zonk's output shares subterms) is answered from it, so the pass is
/// [`instantiate_sparing`] for the body of an OPEN `λ x₁ … xₖ. body`: an index of `body` past its own binders is a variable of the place where the application stands, and comes
/// [`instantiate`] of a `body` that is a graph: a node that is met again under as many binders is answered as it was, for one step. `answered` holds what earlier calls
/// [`instantiate`] that leaves created β-redexes standing (`contract` false), as [`subst0_with`].
/// [`instantiate`], sparing as [`shift_sparing`] is, in `body` and in `args`.
/// [`map_nodes_of_a_graph`] of a term that stands under `under` binders of a larger one: `f` is told those too.
/// [`map_nodes_remembering`] of a node that is not answered yet.
/// [`map_nodes`] of a term that is a graph, as [`map_vars_of_a_graph`]: `f` is asked once of a node under so many binders.
/// [`map_nodes`]; with `answered`, a node that is met again under as many binders is answered from it.
/// [`map_term`] with a memo, or a walk over the tree of a term that has just been read back as a tree (not as a graph). It still checks the stack at every node and unwinds below the
/// [`map_vars_with`] for a rewrite of whole subterms: `f(under, node)` is asked at every node on the way down (but a cubical form's bare
/// [`map_vars`] of a term that is a graph: a node that is met again under as
/// [`map_vars`], choosing whether a β-redex the rewrite creates is contracted (`contract`, what a
/// [`outside_a_task`] for passes that are charged to `spare.left`. `Ok(None)`: nothing was left before the end, so there is no answer.
/// [`shift`] of a term that is a graph, as [`map_vars_of_a_graph`].
/// [`shift`] that passes by what `spare` says ([`Sparing::passes_by`]).
/// [`shift`], choosing like [`map_vars_with`] whether a redex the renumbering rebuilds is
/// [`subst0`] that leaves any β-redex the substitution creates standing (`contract` false): for
/// `body[a/0]`: the body of a λ met by an argument — index 0 replaced by `a` (weakened where it
/// `most` nodes, and was given up. (What the unwind leaves is harmless, as in [`outside_a_task`].)
/// `None` to leave it as it is (a bound occurrence, `ix < under`, usually) — so that a subterm
/// `t` weakened past `by` new binders: every free index grows by `by`.
/// `t` with every variable occurrence rewritten by `f(under, ix)` — `under` being how many of
/// `t` with, bottom-up: every node for which `replace` answers `Some` replaced by that (and not
/// `t`'s own binders enclose the occurrence — through every form (`data::rescope`'s traversal,
/// `t`, a term of a definition with `at.len()` level parameters, with each parameter replaced by its level argument in `at`.
/// `Terms::shift` that keeps what is shared: the terms that the core tells are graphs.
/// `u` of such a `t` ([`keeps_an_annotation`]) as a term of `t`'s own context: the ζ-reduct. For what is shown: a matcher or a printer that goes by the
/// `Unfolded::trees`, what is left of all that it may look at; not `Unfolded::left`, its room).
/// `x₁`; all scoped where the application stands): the β-reduct of the application, computed on
/// `λ Δ. body` over the binders of `doms` ([`peel_telescope`]), each λ of its domain's sort.
/// A per-node memo for [`map_term`] (hashed by the kernel's fixed, cheap hasher).
/// above it: the kernel's generic rebuild of those allocates anew).
/// alone.
/// alone. So a node that several bodies share is written once for those arguments, and stands as one node in what is built. A variable that is put in for itself leaves
/// argument weakened past `x̄` — where the unreduced form is, again, not one the kernel infers.
/// binder: at its body), and a node it answers for is replaced by the answer and not entered.
/// budget, so outside a task get one from [`outside_a_task`], which catches that.
/// Charges each node that a pass visits, whatever pass it is, to a count of what may still be visited. It checks the stack as [`Uncounted`] does.
/// contracted.
/// counted against the step budget: bounded by `limit`.
/// Counts no steps: only for a walk already bounded by the nodes that exist, such as a
/// Counts the nodes that a pass visits against a count of its own, and gives the pass up past that: [`visiting_at_most`]. It checks the stack as [`Uncounted`] does.
/// descended into), and every level-argument list for which `largs` answers `Some` swapped.
/// display, where the caller reduces under its own budget; its cost is then exactly a step per
/// down by `k`. One pass, where a [`subst0`] for each λ would walk what the earlier ones put in again.
/// go in those steps count too. Nothing is built, and at most `limit` nodes are visited.
/// if `t` was known. No answer if that would be more than `limit`. In stack that does not grow with the term.
/// in which no occurrence changes is shared, not copied (up to the first cubical-fragment node
/// inlined solution is `let x̄ ≔ ē in u` (its context's defined entries after its telescope), and an introduction `u` under them meets its elimination as if
/// its node as it is, so that a part in which nothing else changes is shared with `body`, and not copied.
/// lands under `body`'s own binders), the other free indices lowered by one. Both scoped where
/// linear in the graph, not in the tree it unfolds to — for replacements that depend on the node
/// many binders is answered as it was, for one step. So the pass is linear in the graph, and what it builds is as shared.
/// Measures `t`, and with it each of its subterms that is not in `known` yet, where they are entered. The second answer: how many nodes were visited for that, which is none
/// most `limit`, else `None` — decided without visiting more than `limit + 1` nodes. Not
/// node of `body` and of each copy of `a` placed.
/// One shift, of several terms of one context and all by the same number, which remembers what it made of each node.
/// outside any task — nowhere ([`Uncounted`]), or against a count of the caller's own ([`Charged`]). Either way the pass checks the stack at every node.
/// reduces under its own budget).
/// Runs `pass` inside a kernel task, whose stack is `stack`, without counting its steps as the task's: for a pass that only makes a term to show. `None`: it came to visit more than
/// Runs `pass` with `stack` as its budget. `Err`: the `ResourceLimit` error a task would give if the
/// Subterms in which nothing changes are shared, not copied. With a `memo`, a node met again
/// term for the kernel needs) or left standing (what a term for display wants: the caller
/// terms. `body` has exactly `args.len()` free indices.
/// the `let`s were not there — `(let x̄ ≔ ē in λ v. b) a` is `let x̄ ≔ ē in b[a/v]`, the
/// The binders of a telescope type `Π Δ. B` (name and domain term, outermost first) and `B`.
/// The body of the closed `λ x₁ … xₖ. body` with the `xⱼ` replaced by `args` (`args[0]` for
/// The leading `let`s of `t` and the term beneath them: a lifted `where`-bound function's
/// The level of the variable `ix`, met beneath `under` binders of a term whose context has `depth` entries. `None`: one of those binders binds it.
/// The number of nodes in `t` (shared subterms counted each time they are reached) if it is at
/// the redex stands.
/// the task's limit exactly as the kernel's own sites do), or — for the passes that run
/// walk runs out of stack or fills the term arena. Panics if `stack` was measured on another thread.
/// What [`map_nodes`] has answered for a node under so many binders.
/// What [`measure`] has found of a term.
/// What a pass goes by that spares itself work ([`shift_sparing`] and its kin): what has been measured, and how many nodes may still be visited (for the printer's walk that is
/// What has been measured, by node. (A node never changes, so an entry holds for as long as the terms do.)
/// What tells a node of a term from another of the same kind, its parts aside.
/// whatever `a` has there.
/// Where a term pass counts its steps: the task's store ([`Tables::step`], which refuses past
/// Whether `b` is `a`, node for node, but for the names of binders and for what `b` has passed over: an empty system `[]` in `b` stands for
/// Whether `t` has at most `limit` nodes once its `let`s are written out and each λ that is applied and each record literal that is projected is reduced. The nodes that
/// Whether `t` is `let _ : A = x in u` with `x` the innermost variable: directly under `λ x.`, what the core makes of `λ (x : A). u` in a body (spec
/// Whether two nodes of two terms are of one kind, are told alike ([`mark`]) and have as many parts.
/// with EQUAL `args` have answered, whatever body they were given, and is added to: what is written for a node turns on the node, the binders above it and the arguments
/// with the arithmetic left to `f`). `f` returns the replacement TERM for the occurrence, or
/// §4.4, "A typed binder's annotation stays in a body").
/// λs at the head of a definition's body passes the annotations so.
enum Mark {
fn map_a_node<S: Steps>(
fn map_nodes_remembering<S: Steps>(
fn map_term_node<S: Steps>(
fn mark(ts: &Terms, t: TmId) -> Mark {
fn rewrap_lets(ts: &Terms, lets: Vec<(Name, TmId, TmId)>, mut t: TmId) -> TmId {
fn under_lets(ts: &Terms, mut t: TmId) -> (Vec<(Name, TmId, TmId)>, TmId) {
impl Moved {
impl Sparing<'_> {
impl Steps for Bounded {
impl Steps for Charged<'_> {
impl Steps for Store<'_> {
impl Steps for Uncounted {
impl Uncounted {
pub use antt_text::copy::of_one_kind;
pub(crate) fn alike_where_read<S: Steps>(ts: &Terms, s: &mut S, a: TmId, b: TmId) -> bool {
pub(crate) fn at_levels<S: Steps>(ts: &Terms, s: &mut S, t: TmId, at: &[Level]) -> TmId {
pub(crate) fn instantiate<S: Steps>(ts: &Terms, s: &mut S, body: TmId, args: &[TmId]) -> TmId {
pub(crate) fn instantiate_a_graph<S: Steps>(
pub(crate) fn instantiate_open_sparing<S: Steps>(
pub(crate) fn instantiate_sparing<S: Steps>(
pub(crate) fn instantiate_with<S: Steps>(
pub(crate) fn keeps_an_annotation(ts: &Terms, t: TmId) -> bool {
pub(crate) fn lambdas_over(ts: &Terms, doms: &[(Name, TmId)], mut body: TmId) -> TmId {
pub(crate) fn level_if_free(depth: u32, under: u32, ix: Ix) -> Option<u32> {
pub(crate) fn map_nodes<S: Steps>(
pub(crate) fn map_nodes_of_a_graph<S: Steps>(
pub(crate) fn map_nodes_of_a_graph_under<S: Steps>(
pub(crate) fn map_term<S: Steps>(
pub(crate) fn map_vars<S: Steps>(
pub(crate) fn map_vars_of_a_graph<S: Steps>(
pub(crate) fn map_vars_with<S: Steps>(
pub(crate) fn measure(
pub(crate) fn outside_a_task<R>(
pub(crate) fn outside_a_task_at_a_charge<R>(
pub(crate) fn past_the_annotation<S: Steps>(ts: &Terms, s: &mut S, t: TmId) -> Option<TmId> {
pub(crate) fn peel_telescope(ts: &Terms, mut t: TmId) -> (Vec<(Name, TmId)>, TmId) {
pub(crate) fn same_node(ts: &Terms, a: TmId, b: TmId) -> bool {
pub(crate) fn shift<S: Steps>(ts: &Terms, s: &mut S, t: TmId, by: u32) -> TmId {
pub(crate) fn shift_a_graph<S: Steps>(ts: &Terms, s: &mut S, t: TmId, by: u32) -> TmId {
pub(crate) fn shift_sparing<S: Steps>(
pub(crate) fn shift_with<S: Steps>(
pub(crate) fn shifted(ts: &Terms, t: TmId, above: u32, by: u32) -> TmId {
pub(crate) fn size_at_most(ts: &Terms, t: TmId, limit: usize) -> Option<usize> {
pub(crate) fn subst0<S: Steps>(ts: &Terms, s: &mut S, body: TmId, a: TmId) -> TmId {
pub(crate) fn subst0_with<S: Steps>(
pub(crate) fn visiting_at_most<R>(
pub(crate) fn written_out_at_most(ts: &Terms, t: TmId, limit: usize) -> bool {
pub(crate) struct Bounded(Uncounted, u64);
pub(crate) struct Charged<'a>(&'a mut Uncounted, &'a std::cell::Cell<usize>);
pub(crate) struct Measure {
pub(crate) struct Moved {
pub(crate) struct Sparing<'a> {
pub(crate) struct Uncounted(StackBudget);
pub(crate) trait Steps {
pub(crate) type Answered = crate::hash::Map<(TmId, u32), TmId>;
pub(crate) type Measures = Map<TmId, Measure>;
pub(crate) type NodeMemo = Map<TmId, TmId>;
use antt_terms::level::Level;
use antt_terms::StackBudget;
use antt_terms::store::Tables;
use antt_terms::syntax::{Ix, LevelArgs, Name, Terms, Tm, TmId};
use antt_terms::value::Store;
use crate::hash::Map;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
