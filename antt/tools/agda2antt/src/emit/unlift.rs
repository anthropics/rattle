















































                                            &a.value,
                                            declared_record,
                                            depth,
                                            fields_of,
                                            ok_par,
                                            pars,
                                            stuck,
                                        "{}, which agda2antt does not know as a constructor of a data type",
                                        )
                                        c.text
                                        culprit(
                                    "the constructor {} applied to {} argument(s) where its declared type takes {}",
                                    (_, Depends::Yes) => Depends::Yes,
                                    (u @ Depends::Unsure(_), _) | (_, u @ Depends::Unsure(_)) => u,
                                    ),
                                    .collect(),
                                    .filter_map(|a| {
                                    .iter()
                                    _ => Depends::No,
                                    c.text,
                                    format!(
                                    given.len(),
                                    n
                                    NoShape::Unsure,
                                    })
                                "an argument of the definition {}, which may or may not use it",
                                "an index of the matched argument's type",
                                "the type of argument {}, which the hypothesis leaves out,",
                                &what,
                                ))
                                ),
                                .and_then(|r| args.get(r))
                                .is_some_and(|a| self.stuck(&a.value))
                                arg_name(sig, p)
                                at = self.unfold_alias(r, rargs);
                                Depends::No
                                Depends::Yes
                                f.text
                                fname,
                                format!(
                                format!("number {} (hidden ones counted)", at + 1)
                                format!("{}, the constructor of a record with named fields", c.text),
                                given
                                j,
                                match (recv, self.any_arg(args.iter().skip(npars + 1), x, locals)) {
                                NoShape::Certain,
                                NoShape::certain_if(n > given.len() && given.len() == xs.len()),
                                return Some(recv);
                                sig,
                                Some(Culprit::new(
                                },
                            "" | "_" => {
                            "a parameter of the type for which the matched argument is not seen to pass a variable",
                            && root_split(self.em, cs)
                            &format!(
                            &what,
                            )
                            ))
                            )),
                            )),
                            ),
                            ),
                            );
                            .and_then(|fe| self.applied((*fe.ty).clone(), &with_self))
                            .any(|(i, a)| i != r && a.value.mentions(x));
                            .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
                            .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
                            .collect();
                            .entry(&f.value)
                            .enumerate()
                            .filter(|a| !matches!(&*a.value, Term::Unknown))
                            .is_some_and(|fty| self.has_content(&fty, fuel - 1))
                            .iter()
                            .iter()
                            .iter()
                            _ => break,
                            a.value = p.value.clone();
                            at
                            certain_first(
                            Depends::Unsure(format!(
                            doubt(
                            fname,
                            if *x == k - 1 - j {
                            if recv == Depends::Yes {
                            j,
                            j,
                            let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                            let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                            let recv = self.spine(&args.get(npars)?.value, x, locals)?;
                            name => format!("'{name}'"),
                            None => inside(&given).filter(Culprit::certain).or_else(|| {
                            None if declared_record(c) => Some(Culprit::new(
                            NoShape::Unsure,
                            omega: true,
                            pinned.insert(j);
                            relevant: true,
                            return args.get(npars).is_some_and(|a| self.stuck(&a.value));
                            return None;
                            return Some(
                            return Some(at);
                            sig,
                            Some(_) => inside(&given),
                            Some(n) if n != given.len() => Some(Culprit::new(
                            Some(Term::Def(r, rargs)) if *r != fi.record => {
                            visibility: crate::syntax::Visibility::Visible,
                            }
                            }
                            }
                            }
                            } else {
                            }),
                        !cs.iter()
                        "a term that is neither a variable nor a constructor",
                        "a variable applied to arguments",
                        "an application of the definition {}, which computes it away in Agda: whether antt finds a dependence turns on how its own copy of that definition came out",
                        "antt makes {}'s match on an argument of type {} by index equations, and its induction hypotheses then take that type's index variables as arguments. {}'s signature reaches {} through another definition, so agda2antt cannot tell which of {}'s arguments those are. Write {} itself in the signature, or fill the holes by hand or with an override (README, 'overrides')",
                        "antt makes {}'s match on an argument of type {} by index equations. {}'s signature uses its argument {} as an index of {} and also, directly or through another argument's type, in one of its parameters; antt keeps such a variable fixed, so every case is left with an equation that agda2antt cannot write. Fill the holes by hand or with an override (README, 'overrides')",
                        "{}'s matched argument has a compound or repeated index in {}'s signature (its induction hypothesis takes index equations of another shape, which agda2antt does not write). Fill the holes by hand or with an override (README, 'overrides')",
                        && r == fi.record
                        && rargs.len() >= npars
                        &a.value,
                        &fields_of,
                        &stuck,
                        &|c| declared_record_constructor(em, c),
                        &|j| passed.is_some_and(|p| p.get(j).is_some_and(|a| bare(&a.value))),
                        )),
                        )),
                        ),
                        *pars,
                        .and_then(|ps| ps.iter().copied().find(|p| pins.contains(p)))
                        .as_ref()
                        .into(),
                        // (a bare variable is an index variable whatever its type: no η-law of
                        // (antt sees no shape in a term any part of which is no shape, so a
                        // a field: antt's term is the receiver projected (the record's
                        // agda2antt is unsure of, and after an unsure culprit found first)
                        // CERTAIN culprit decides wherever it stands: under a constructor
                        // function uses another argument at all is not looked into
                        // its type is asked about)
                        // parameters are no part of it), applied to what follows
                        // stuck at antt's first match: the matched term decides; whether the
                        _ => None,
                        _ => Some(Culprit::new(
                        dargs.iter().take(*pars).map(|a| a.value.clone()).collect();
                        Depends::No => {}
                        Depends::Unsure(what) => doubts.push((
                        Depends::Yes => {
                        depth,
                        doubt(
                        dt.text
                        dt.text,
                        f.text
                        for (a, p) in args.iter_mut().zip(&rargs[..npars]) {
                        format!("the definition {}", f.text),
                        if at == Depends::Yes {
                        if cs
                        if let Some(fi) = self.em.fields.get(f) {
                        if let Some(fi) = self.em.fields.get(f) {
                        info: crate::syntax::ArgInfo {
                        j,
                        let at = self.spine(&args.get(r)?.value, x, locals)?;
                        let elsewhere = args
                        let given: Vec<_> = xs
                        let inside = |given: &[&Arg<Rc<Term>>]| -> Option<Culprit> {
                        let r = root_split(self.em, cs)?;
                        match &at {
                        match fields_of(c) {
                        match psig.binders[at].name.as_str() {
                        may_unfold_to_a_shape(em, g, ys, own, false, fuel - 1)
                        NoShape::certain_if(depth.checked_sub(1 + x).is_some_and(|at| at >= pars)),
                        NoShape::certain_if(stuck(f, xs)),
                        NoShape::Unsure,
                        parent.text,
                        parent.text,
                        parent.text, dt.text, parent.text, dt.text, parent.text, dt.text
                        parent.text, parent.text
                        return false;
                        self.em
                        Some(at) if at >= pars || ok_par(at) => None,
                        Some(if elsewhere {
                        t => cx.depends(t, k - 1 - j, &mut Vec::new()),
                        Term::Var(x, xs) if xs.is_empty() => k.checked_sub(1 + x),
                        Term::Var(x, xs) if xs.is_empty() => {
                        value: Rc::new(Term::Unknown),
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
                        } else {
                        })
                        },
                        },
                        };
                    "a parameter of the matched argument's type",
                    "a term of a type that agda2antt cannot see to have more than one value (a record with no fields has one, and antt then finds no dependence)"
                    "agda2antt cannot tell which of {fname}'s arguments antt's induction hypothesis takes, so it writes no hypothesis and the group stays holes. The hypothesis leaves out every argument that a parameter of the matched argument's data type depends on (matches §6.5), and {fname}'s signature writes that type through a definition, so it does not show which of the arguments the type mentions (argument {} is one) go into a parameter. Write the data type itself in {fname}'s signature in the Agda source and make the dump again, or fill the holes by hand or with an override (README, 'overrides')",
                    "an application of the definition {}, which may compute it away",
                    "{} matches on an argument of type {}, and the type of its constructor {} ends in {} at an index that agda2antt, reading the declared type, cannot see to be a variable or a constructor applied to variables: it has {}. If antt agrees, it makes the match by index equations and its induction hypotheses take those equations as arguments; agda2antt writes that form of a hypothesis only where it is certain of it, so it does not put {}'s where-helpers or with-functions, which call it back, under its clauses. Fill the holes by hand or with an override (README, 'overrides')",
                    "{} matches on an argument of type {}, whose constructor {} has no type in the dump, so agda2antt cannot tell which form antt's induction hypotheses take there. Fill the holes by hand or with an override (README, 'overrides')",
                    &what,
                    (_, Depends::Yes) => Depends::Yes,
                    (_, None) => true,
                    (Some(Pattern::Var(y)), Some(a)) => is_pos(&a.value, big_n - 1 - y, d),
                    (u @ Depends::Unsure(_), _) | (_, u @ Depends::Unsure(_)) => u,
                    )
                    )),
                    )),
                    )),
                    )),
                    )),
                    ));
                    ));
                    ));
                    .collect()
                    .ctors
                    .get(k)
                    .is_some_and(|(owner, _)| !em.records.contains_key(owner)),
                    .iter()
                    .map(|a| match &*a.value {
                    .skip(*pars)
                    // 'unknown': they are no part of the shape; antt wants the
                    // (a parameter applied may compute once antt instantiates it)
                    // (reflection shows a constructor's own parameters as
                    // (the receiver's type may be written through a name, 'BN = B2 ℕ ℕ')
                    // constructor applied to all its fields)
                    // the field's type at these parameters and an unknown record value
                    _ => Depends::No,
                    _ => false,
                    _ => false,
                    _ => j != k && !keep.contains(&j) && !index_pos.contains(&j),
                    _ => None,
                    _ => Some(Culprit::new(
                    _ => true,
                    arg_name(sig, j)
                    continue;
                    culprit(
                    Defn::Axiom => Some(self.any_arg(args.iter(), x, locals)),
                    Defn::Axiom if cubical_builtin(f) => None,
                    Defn::Function(cs) => {
                    Depends::No => Depends::Unsure(format!(
                    Depends::No => {}
                    Depends::Unsure(what) => doubts.push((
                    Depends::Yes => work.push(j),
                    doubt.get_or_insert(w);
                    doubt.get_or_insert(w);
                    f.text
                    fields.iter().any(|f| {
                    fields.push((big_n - 1 - y, n));
                    fname,
                    for _ in 0..4 {
                    if let Some(Term::Def(r, rargs)) = at
                    known => known,
                    let dep = match &*a.value {
                    let mut at = self.type_of_applied(&args.get(npars)?.value, locals);
                    let mut with_self = pars.to_vec();
                    let npars = self.em.records.get(&fi.record).map_or(0, |r| r.npars);
                    let npars = self.em.records.get(d).map_or(args.len(), |r| r.npars);
                    let params: Vec<Rc<Term>> =
                    let pins = pinned_by_parameters(em, &parent.text, psig, k, &params)?;
                    let Some(pars) = args.get(..npars) else {
                    match dep {
                    n += 1;
                    None => self.stuck(ty),
                    ok = false;
                    p,
                    parent.text, dt.text, c.text
                    parent.text, dt.text, c.text, dt.text, shown, parent.text
                    positions
                    return Err(format!(
                    return Err(format!(
                    return Err(format!(
                    return l;
                    return None;
                    return None;
                    self.em.entry(f).map(|e| &e.defn),
                    sig,
                    Slot::Dropped => false,
                    Slot::Level => true,
                    Some(Defn::Axiom) => !cubical_builtin(f),
                    Some(Defn::Data { .. } | Defn::Record { .. })
                    Some(Defn::Function(cs)) => {
                    Some(Term::Def(g, ys)) if fuel > 0 => {
                    Some(Term::Var(x, _)) => !own(*x),
                    Some(u) => self.has_content(&u, fuel - 1),
                    t = body;
                    Term::Con(c, xs) => {
                    Term::Def(f, xs) => Some(Culprit::new(
                    Term::Lit(crate::syntax::Literal::Nat(_)) => None,
                    Term::Var(x, _) => Some(Culprit::new(
                    Term::Var(x, xs) if xs.is_empty() => match depth.checked_sub(1 + x) {
                    walk_r(em, &a.value, d, i == npars, f);
                    with_self.push(Arg {
                    {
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
                    },
                    };
                    };
                !may_unfold_to_a_shape(em, f, xs, &own_variable, true, 8)
                && let Some(b) = csig.binders.get(npars + i)
                (None, _) => {
                (Some(_), Some(at)) => {
                (Some(p), None) => eq_indices = Some(p),
                ) || (f.is(PATHP) && f.genuine()) =>
                )),
                ));
                ));
                ));
                ),
                ),
                .collect();
                .ctors
                .filter_map(|a| {
                .get(c)
                .is_file()
                .is_ok_and(|h| h.eq_indices.is_none())
                .is_some_and(|(owner, _)| !em.records.contains_key(owner)),
                .iter()
                .join(format!("{}.antt", n.local))
                .skip(*pars)
                // (a user's postulate is opaque for antt; Agda's cubical built-ins, PathP and the
                // a name for a type ('DecEq A = (x y : A) → Dec (x ≡ y)'): what it stands for; a
                // a projection applied: its receiver may be 'parent v̄' (the copattern self),
                // definition there may itself compute; anything else is in doubt
                // or a projection of it in turn
                // rest, are antt's own type formers with their own η-laws)
                // stuck only on one of the constructor's own variables (applied or not); a
                // type that a function by clauses is stuck on ('El c') has no η-law at all
                _ => Depends::Unsure(format!(
                _ => false,
                _ => false,
                _ => None,
                _ => {
                continue;
                continue;
                dargs
                declared_record: &dyn Fn(&QName) -> bool,
                Depends::No => {}
                Depends::No => {}
                Depends::Unsure(w) => {
                Depends::Unsure(w) => {
                Depends::Yes => return Depends::Yes,
                Depends::Yes => return Depends::Yes,
                depth += 1;
                depth: usize,
                doubt(
                doubt.get_or_insert("an irrelevant or erased argument".into());
                equations = true;
                f(p, args, d, false);
                fields_of: &dyn Fn(&QName) -> Option<usize>,
                for (i, a) in args.iter().enumerate() {
                for a in &dargs[npars..] {
                fuel -= 1;
                if !fixed {
                if !own {
                if em.records.contains_key(owner) && !em.is_sigma(owner) {
                if fuel == 0 {
                if l == Depends::Yes {
                if let Some(fi) = self.em.fields.get(f) {
                if matches!(
                if n > 0 && matches!(t, Term::Def(d, _) if d == owner_ty) {
                let (owner, owner_pars) = em.ctors.get(c)?;
                let fixed = match b.slot {
                let l = self.depends_fuel(&a.value, x, locals, fuel);
                let mut args = args.clone();
                let mut n = 0;
                let mut t = &*b.ty;
                let npars = em.records.get(&fi.record).map_or(0, |r| r.npars);
                let own = match (cl.pats.get(j).map(|p| &p.value), args.get(j)) {
                let r = self.depends_fuel(b, x + 1, locals, fuel);
                let r = self.depends_fuel(b, x + 1, locals, fuel);
                locals.pop();
                locals.pop();
                locals.push(None);
                locals.push(Some(a.value.clone()));
                match &self.em.entry(f)?.defn {
                match (l, r) {
                match cx.depends(&sig.binders[p].ty, p - 1 - j, &mut Vec::new()) {
                match self.em.entry(f).map(|e| &e.defn) {
                match t {
                may_unfold_to_a_shape(em, g, ys, own, false, fuel - 1)
                None => Depends::Unsure("a term whose type the dump does not show".into()),
                None => None,
                ok = false;
                ok_par: &dyn Fn(usize) -> bool,
                p,
                pars: usize,
                Pattern::Con(k, _) => em
                Pattern::Lit(_) => true,
                possible.get_or_insert_with(|| format!(
                r
                return Err(format!(
                return Err(format!(
                return Err(why);
                return match xs.get(i).map(|a| &*a.value) {
                return of_spine;
                return;
                return;
                return;
                return;
                return;
                self.any_arg(args.iter(), x, locals)
                self.applied((*self.em.entry(f)?.ty).clone(), &args)
                Some(_) => Depends::Unsure(
                Some(dargs) => {
                Some(Defn::Axiom) => !has_override(self.em, d) && !cubical_builtin(d),
                Some(Defn::Data { .. }) => true,
                Some(Defn::Function(_)) if fuel > 0 => match self.unfold_alias(d, args) {
                Some(Defn::Record { fields, .. }) if fuel > 0 => {
                Some(ty) if self.has_content(&ty, 4) => of_spine,
                Some(u) if fuel > 0 => match self.depends_fuel(&u, x, locals, fuel - 1) {
                stuck: &StuckTest<'_>,
                super::pi_arity(&em.entry(c)?.ty).checked_sub(*owner_pars)
                t = cod;
                t: &Term,
                Term::Var(x, xs) if xs.is_empty() && !seen.contains(x) => seen.push(*x),
                Term::Var(x, xs) if xs.is_empty() && *x < k => Some(k - 1 - x),
                ty = self.unfold_alias(f, fargs)?;
                unreachable!("tested by the guard")
                while let Term::Pi(_, _, body) = t {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                },
                },
                };
                };
                };
            && !make_hyp(em, f, "f", &psig, cl, k, arity, &HashSet::new(), &[])
            && x < n
            ) -> Option<Culprit> {
            )),
            .collect()
            .filter_map(|a| match &*a.value {
            .iter()
            .iter()
            .or_else(|| cs.iter().position(|c| c.tel == cl.tel && c.pats == cl.pats))?;
            .position(|c| std::ptr::eq(c, cl))
            .skip(*pars)
            // (a doubt refuses only if nothing certain leaves that argument out after all)
            // (a path constructor of a higher inductive type ends in a path
            // (a record constructor pattern matches nothing: the function computes through η)
            // (and Agda's path type, which is a type former of antt's)
            // (no hypothesis can be written: the clause stays as Agda has it)
            // (the equation form puts the index equalities after the arguments the clauses bind:
            // (what becomes of an irrelevant or an erased argument in the emitted text is not
            // a call short of those has no such spelling)
            // a constructor, and a data or record type applied: antt compares every argument
            // a data constructor's (or the built-in Σ's) number of fields; None for
            // a one-clause name is unfolded; but "computed away" is antt's to say: where its copy
            // an index variable (or what a compound index depends on) is not an argument of the
            // antt pins every variable the parameters mention, and what their
            // any other record's constructor or a name not in the dump
            // constructor whose declared type ends in a definition that reduces
            // looked at here)
            // of the name is a hole it holds the name opaque, and the argument stays
            // plain hypothesis; nothing is pinned through it
            // the equation form of the hypothesis takes the matched type's index
            // the universe levels and every argument the hypothesis fixes: the clause's own
            // there either
            // to the data type is skipped too: antt refuses that declaration)
            // type, not in the data type: it has no target index; a point
            // types mention in turn: it does not generalize a pinned index
            // variable, and that variable's equations stay stuck
            // variables as arguments too: their positions in f's signature
            // variables, if anything, and whether antt certainly sees no shape
            // what in 't' keeps it from being a variable or constructors applied to
            _ => Depends::Unsure("a term agda2antt does not look into".into()),
            _ => false,
            _ => false,
            _ => false,
            _ => None,
            _ => None,
            _ => None,
            _ => true,
            args.iter().for_each(|a| walk(em, &a.value, d, f))
            args.iter().for_each(|a| walk(em, &a.value, d, f))
            args.iter().for_each(|a| walk(em, &a.value, d, f))
            args.iter().for_each(|a| walk(em, &a.value, d, f))
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            cs.iter().for_each(|c| walk_clause(em, c, d, f));
            Depends::No => {}
            Depends::Unsure(what) => doubts.push((
            Depends::Yes => work.push(p),
            dir.join(em.names.found_in(&n.module))
            em.entry(f).map(|e| &e.defn),
            Err(_) => continue,
            f(c, &[], d, false);
            f(c, args, d, false);
            f(p, args, d, recv);
            fn culprit(
            for (j, b) in psig.binders.iter().enumerate() {
            for j in (0..k).filter(|j| counts(sig, *j)) {
            for j in (0..p).filter(|j| counts(sig, *j)) {
            HashSet::new()
            if !a.info.relevant || !a.info.omega {
            if d2 != dt {
            if found.as_ref().is_some_and(Culprit::certain) {
            if let Pattern::Var(y) = a.value
            if let Some((_, why)) = doubts.into_iter().find(|(j, _)| !pinned.contains(j)) {
            if let Some(fi) = em.fields.get(p) {
            if let Some(j) = (0..k).find(|j| counts(sig, *j) && other.mentions(k - 1 - j)) {
            if matches!(em.entry(dt).map(|e| &e.defn), Some(Defn::Data { .. })) =>
            if matches_here {
            if of_spine == Depends::No {
            if us.len() != n || used.is_some_and(|u| u.0 != t) || args.len() < arity {
            if x != parent {
            let all: Vec<Culprit> = targs
            let cx = DepCx { em, sig, base: k };
            let cx = DepCx { em, sig, base: p };
            let fields_of = |c: &QName| -> Option<usize> {
            let found = certain_first(all);
            let matches_here = match &p.value {
            let mut depth: usize = 0;
            let mut doubts: Vec<(usize, String)> = Vec::new();
            let mut fuel = 4;
            let mut pinned = pinned_by_parameters(em, fname, sig, k, &params)?;
            let mut t: &Term = &ce.ty;
            let npars = (*pars).min(dargs.len());
            let own_variable = |x: usize| depth.checked_sub(1 + x).is_some_and(|at| at >= *pars);
            let p = self.base.checked_sub(1 + (y - locals.len()))?;
            let params: Vec<Rc<Term>> = dargs[..npars].iter().map(|a| a.value.clone()).collect();
            let pinned: Option<usize> = match passed {
            let positions: Option<Vec<usize>> = passed.and_then(|dargs| {
            let Some(&(t, n)) = fields.iter().find(|(t, _)| d > *t && *v == d - 1 - *t) else {
            let Some(ce) = em.entry(c) else {
            let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn) else {
            let Some(Term::Var(v, us)) = args.get(k).map(|a| &*a.value) else {
            let stuck = |f: &QName, xs: &[Arg<Rc<Term>>]| {
            let Term::Def(d2, targs) = t else { continue };
            let Term::Pi(_, _, b) = &ty else { return None };
            locals[locals.len() - 1 - y].clone()?
            match &*a.value {
            match (positions, pinned) {
            match self.depends(&a.value, x, locals) {
            match self.depends(t, x, &mut Vec::new()) {
            may_unfold_to_a_shape(em, &g, &ys, own, whole, fuel - 1)
            NoShape::Certain
            NoShape::Unsure
            Ok(h) => h,
            Pattern::Con(c, _) => em
            Pattern::Lit(crate::syntax::Literal::Nat(_)) => true,
            pinned
            ps.iter().for_each(|a| walk_pat(em, &a.value, d, f));
            return Depends::No;
            return Err(why);
            return match self.type_of_applied(t, locals) {
            return None;
            return None;
            return None;
            return None;
            self.sig.binders.get(p)?.ty.clone()
            shown: shown.into(),
            sigma[x] = Some(a.value.clone());
            Some(Defn::Axiom | Defn::Data { .. } | Defn::Record { .. })
            Some(Term::Def(d, dargs)) if d == dt => Some(dargs.as_slice()),
            Some(Term::Def(g, ys)) if fuel > 0 => {
            Some(Term::Var(x, _)) => !own(*x),
            sure,
            Term::Con(_, args) => self.any_arg(args.iter(), x, locals),
            Term::Def(d, args) => match self.em.entry(d).map(|e| &e.defn) {
            Term::Def(f, args)
            Term::Def(f, args) => match self.unfold_alias(f, args) {
            Term::Def(f, args) => {
            Term::Def(f, args) if !has_override(self.em, f) => {
            Term::Def(f, args) if !has_override(self.em, f) => {
            Term::Lam(_, _, b) => {
            Term::Pi(_, _, b) => self.has_content(b, fuel),
            Term::Pi(a, _, b) => {
            Term::Sort(_) => Depends::Unsure("a universe level".into()),
            Term::Sort(_) | Term::Var(..) => true,
            Term::Var(..) => true,
            Term::Var(_, args) => Some(self.any_arg(args.iter(), x, locals)),
            Term::Var(y, _) if *y == x => Some(Depends::Yes),
            Term::Var(y, args) => self.applied(self.type_of(*y, locals)?, args),
            ty = crate::syntax::db::subst(b, 0, std::slice::from_ref(&a.value));
            used = Some((t, n));
            walk(em, &a.value, d, f);
            walk(em, b, d + 1, f);
            while let Term::Def(f, fargs) = &ty {
            while let Term::Pi(_, _, cod) = t {
            ys.extend(xs.iter().skip(c.pats.len()).cloned());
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
            } else if let Some(Culprit { shown, .. }) = found {
            })
            });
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
        "" | "_" => format!("number {} (hidden ones counted)", j + 1),
        "agda2antt cannot tell which of {fname}'s arguments antt's induction hypothesis takes, so it writes no hypothesis and the group stays holes. The hypothesis leaves out every argument that the parameters or indices of the matched argument's type depend on after definitions are unfolded (matches §10.1). From the dump agda2antt cannot tell whether {place} depends on argument {}: it occurs there inside {what}. Fill the holes by hand or with an override (README, 'overrides')",
        && let Some((dt, _)) = em.ctors.get(pc)
        && let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn)
        && let Some(Defn::Data { pars, cons }) = em.entry(dt).map(|e| &e.defn)
        && let Term::Def(dt, dargs) = &*b.ty
        && q.genuine()
        &self,
        );
        .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
        .any(|c| c.pats.iter().any(|p| matches!(p.value, Pattern::Proj(_))))
        .cloned()
        .collect())
        .filter(|c| c.body.is_some())
        .filter(|c| c.body.is_some())
        .filter(|j| *j != k && !pinned.contains(j))
        .filter(|j| matches!(sig.binders[*j].slot, Slot::Implicit | Slot::Explicit))
        .find(|c| c.certain())
        .get(c)
        .get(parent)
        .is_some_and(|(owner, _)| em.records.contains_key(owner) && !em.is_sigma(owner))
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|c| c.pats.len())
        .map(|c| c.pats.len())
        .map(|n| n.local.clone())
        .min()
        .min()
        .names
        .or_else(|| found.into_iter().next())
        .unwrap_or(0);
        .unwrap_or(0);
        .unwrap_or_else(|| parent.text.to_string());
        // 'equations': some constructor's target certainly is no shape, so antt
        // (a record's field is a one-clause function over the record's pattern in the dump, and
        // (as the whole term only: a projection of such a value, or a match on it, computes)
        // (the type lives where its binder stands, y + 1 binders out)
        // (where antt makes the match without index equations it resolves the call itself)
        // a postulate or a type former is neutral; anything else without clauses is unknown
        // every call of the parent in this clause: through one of those fields applied to all
        // it may
        // its arguments (then it is that field's hypothesis), or not through one at all
        // makes the match by index equations; 'possible': the first reason why
        // signature shows it
        // the pattern's infinitary recursive fields: (telescope position, own arguments)
        // unfolds to itself at a variable: it is no name for anything)
        // what the matched argument passes for each parameter, where the
        _ => true,
        _ => {}
        _ => {}
        arg_name(sig, j)
        args: impl Iterator<Item = &'t Arg<Rc<Term>>>,
        arity,
        clauses,
        clauses.insert(ci, ClausePlan { hyps: vec![h] });
        cs.iter().all(|c| match &c.pats[k].value {
        Culprit {
        dargs
        doubt.map_or(Depends::No, Depends::Unsure)
        doubt.map_or(Depends::No, Depends::Unsure)
        em.names.get(q).is_some_and(|n| {
        eq_indices,
        for (i, a) in ps.iter().enumerate() {
        for (i, p) in c.pats.iter().enumerate() {
        for a in args {
        for a in args.filter(|a| a.value.mentions(x)) {
        for a in dargs.iter().skip(*pars) {
        for c in cons {
        for t in ts {
        if !t.mentions(x) {
        if certain {
        if cl.body.is_none() {
        if equations {
        if fields.is_empty() {
        if h.eq_indices.is_none() {
        if has_override(self.em, f) || self.em.fields.contains_key(f) {
        if let Pattern::Var(x) = p.value
        if let Some(of_spine) = self.spine(t, x, locals) {
        if pins.insert(p) {
        if used.is_none() || !ok {
        keep,
        let (Some((owner_ty, npars)), Some(csig)) = (em.ctors.get(c), em.sig(c)) else {
        let b = psig.binders.get(k)?;
        let bare = |t: &Term| matches!(t, Term::Var(_, xs) if xs.is_empty());
        let big_n = cl.tel.len();
        let Defn::Function(cs) = &e.defn else {
        let e = em.entry(&self.parent)?;
        let h = match make_hyp(em, parent, &plocal, &psig, cl, k, arity, module_locals, &[]) {
        let i = cs
        let mut doubt: Option<String> = None;
        let mut doubt: Option<String> = None;
        let mut equations = false;
        let mut fields: Vec<(usize, usize)> = Vec::new();
        let mut ok = true;
        let mut possible: Option<String> = None;
        let mut seen: Vec<usize> = Vec::new();
        let mut used: Option<(usize, usize)> = None;
        let npars = em.records.get(&fi.record).map_or(0, |r| r.npars);
        let passed: Option<&[Arg<Rc<Term>>]> = match psig.binders.get(k).map(|b| &*b.ty) {
        let Some(Defn::Data { pars, .. }) = em.entry(dt).map(|e| &e.defn) else {
        let Some(Pattern::Con(c, ps)) = cl.pats.get(k).map(|p| &p.value) else {
        let Term::Def(dt, dargs) = &*b.ty else {
        let ty = if y < locals.len() {
        locals: &mut Locals,
        match cx.any_term(params.iter().map(|a| &**a), k - 1 - p) {
        match t {
        match t {
        match t {
        match t {
        match ty {
        matches!(cl.pats.get(k).map(|p| &p.value), Some(Pattern::Con(..)))
        name => format!("'{name}'"),
        name,
        name.push('\'');
        None => Ok(pins),
        other => {
        parent: parent.clone(),
        Pattern::Con(c, ps) => {
        Pattern::Dot(t) => walk(em, t, d, f),
        Pattern::Proj(q) => f(q, &[], d, false),
        return !matches!(
        return Err("the matched position is past the signature's binders".into());
        return false;
        return false;
        return false;
        return match xs.get(npars).map(|a| &*a.value) {
        return None;
        return None;
        return None;
        return None;
        return true;
        return true;
        self.clauses.get(&i).map(|p| (i, p.clone()))
        self.depends_fuel(t, x, locals, 8)
        self.em.unfold_once(f, args)
        self.sure == NoShape::Certain
        Some((_, why)) => Err(why),
        Some(crate::syntax::db::shift(&ty, y as isize + 1, 0))
        Some(ty)
        Term::Con(c, args) => {
        Term::Con(k, _) if whole && declared_record_constructor(em, &k) => false,
        Term::Def(dt, dargs)
        Term::Def(g, mut ys) if fuel > 0 => {
        Term::Def(p, args) => {
        Term::Lam(_, _, b) => walk(em, b, d + 1, f),
        Term::PatLam(cs, args) => {
        Term::Pi(a, _, b) => {
        Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => walk(em, l, d, f),
        Term::Var(_, args) | Term::Meta(_, args) => {
        walk(em, &b.ty, d + i, f);
        walk(em, b, d + n, f);
        walk_clause(em, cl, 0, &mut |x, args, d, _| {
        walk_pat(em, &p.value, d + n, f);
        x: usize,
        {
        {
        || cl.tel.iter().any(|b| b.name == name)
        || taken.contains(&name)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(why) = possible {
        } else {
        } else {
        })
        })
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
    #[allow(dead_code)]
    #[allow(dead_code)]
    (0..width).find(|&k| {
    (q.text.starts_with("Agda.Primitive.Cubical.") || q.text.starts_with("Agda.Builtin.Cubical."))
    )
    ) -> Depends {
    // 'pinned': left out of the hypothesis's arguments
    // 'v : Vec n' the function is stuck on v, and n is fixed through v's type whatever 'len' does
    // ('taken': the names of the clause's hypotheses made before this one)
    // (a function defined by copatterns computes field by field: which clause answers depends on
    // (arguments past the clause's patterns go on to the body: a module application's copy is
    // (matches §10.1; rule3_forced
    // (no clause at all: in doubt; a first clause without a body: an absurd clause that matches
    // A doubt refuses only if nothing certain fixes that argument after all: in 'Q (len n v)' with
    // a record's field applied to its record computes only if the record does: stuck on one of
    // application that leaves arguments out, is in doubt
    // argument passes a variable for it, a record constructor is taken for a
    // constructor only for the built-in Σ, a constructor must be applied to all
    // constructor's own type ends) to be a variable or constructors applied to
    // either form of the hypothesis written below wants the matched type's
    // exact ones (cover.rs): a function that needs that rewrite gets no plan. (Asked last: it builds
    // function_clauses does not rewrite the first-match clauses of a function with a plan into
    // in split.rs) and every hypothesis of the match takes the equations. antt
    // index there has equations of another shape, which are not written
    // indices in f's signature to be distinct variables; a compound or repeated
    // its fields, and a definition that would unfold to a constructor form is
    // may name it through an alias).
    // no clause matches anything: f unfolds to its first clause's body, with f's arguments
    // nothing, so the function's domain is empty and it never computes)
    // parameter inside a target is taken for a variable only where the matched
    // put for the clause's variables (so that what is looked at next stands in the context 'own'
    // refused all the same. The data type is read off the clause's own pattern (the signature
    // Rules 1–2 also want every constructor's TARGET index (the index at which the
    // speaks of); a clause that binds a variable otherwise than by a variable pattern, or an
    // such a clause, 'M'.f = M.f a' for 'open M a')
    // tests the target with the parameters instantiated and definitions
    // the case tree, and almost no function comes this far.)
    // the constructor's own variables, in doubt on anything else but a definition
    // the projection applied outside, which is not looked at here)
    // unfolded; this reads the declared type, so it is an approximation: a
    // variables; at anything else antt makes the whole split by index equations
    // with it.
    /// 'eq_indices', positions among the binders of Emitter::sig_unfolded(f, arity), which may have
    /// 'fuel': how many definitions may still be unfolded on the way down.
    /// (a type "with content")? A data type, a universe, a user's postulate or a variable, a type
    /// (no longer printed: a helper's call of its parent is printed as Agda has it; it goes, with 'arity'
    /// (two clauses of one function with the same telescope and the same patterns would have the
    /// agda2antt cannot vouch either way (for example a parameter not seen passed as a
    /// alike. Only those are columns of antt's match; an argument past them stays in the goal,
    /// and all that works them out, in a follow-up)
    /// antt certainly sees none (a stuck definition, a constructor's own variable applied, a
    /// antt's; in doubt, false.)
    /// applied to such a term at its first match (spine's terms, with no variable asked about)?
    /// binders.
    /// by clause index into the parent's Defn::Function clauses
    /// by index equations
    /// came out whole: one clause over variable or record patterns (Emitter::unfold_once) and no
    /// constructor short of its fields, a value of a record with named fields): the match goes
    /// Does t, a term under 'locals' binders bound inside the term first asked about, depend on
    /// f', the name that a clause once gave it. It is printed nowhere. function_clauses still keeps
    /// field reflection gives 'unknown' for the record's parameters: they are read off the
    /// for a function type ('Op = ℕ → ℕ') is read through. None where 'ty' does not show that many
    /// For a term antt cannot compute further (a variable or a postulate applied; a record's field
    /// hand-written override, which may compute otherwise. Where the copy is a hole antt holds the
    /// have a body, which is the count function_clauses prints them with when it can print them
    /// how many of 'sig''s binders are in scope at the root of the term asked about
    /// how many of f's arguments its clauses bind by patterns: the fewest over its clauses that
    /// Is it certain that no η-law of antt's makes two terms of this type equal whatever they are
    /// Is t certainly a term antt cannot compute further, whatever its variables stand for: a
    /// it occurs where neither computation nor an η-law can erase it
    /// it occurs, and whether antt finds a dependence cannot be read off the dump: what it
    /// more binders than f's declared signature
    /// name opaque, so only answers that hold either way are drawn from this (see its callers).
    /// of such a term; a function by clauses applied to such a term at its first match, antt's root
    /// One step of unfolding for a definition that antt unfolds just as the dump does, if its copy
    /// other names off it, only so that the output stays as it was
    /// Over several terms of one context: Yes if any is, else the first doubt, else No.
    /// Over the arguments of a head that antt compares argument by argument.
    /// path), so the clause is identified by address when it is one of the entry's, else by
    /// positions (the index variables), the field and the part of 'keep' below 'arity', all in
    /// receiver's type.)
    /// same helpers in scope; Agda does not produce such pairs).
    /// signature order; then one 'refl' per index and one for the field; then the rest of 'keep'.
    /// so in the equation form it comes after the 'refl's
    /// Some: antt makes this match by index equations (matches §7). The hypothesis then takes these
    /// split): does its head or any argument antt compares depend on x? None: not seen to be such a
    /// stands in, for the refusal
    /// structural equality of telescope and patterns — a clause's identity for this purpose
    /// term lacks (one that a one-clause definition computes away is a doubt: 'depends_fuel')
    /// term. The caller asks whether the term's TYPE lets two such terms differ.
    /// that a function by clauses or a record's field is stuck on, a function type into one of
    /// The clause plan for a clause of the parent. The printers receive the parent's clauses as
    /// the entry's own slice (function_clauses) or as regrouped clones (the copattern field
    /// the hypothesis of the field that the clause recurses through
    /// the positions of f's signature the hypothesis takes as arguments, in order: like
    /// The type of a head of type 'ty' applied to 'args', all in one context. A one-clause name
    /// The type of a variable or a definition applied, where the dump shows it. (At a record's
    /// The type of variable y as seen under 'locals'.
    /// the variable does not occur, or only in a record's parameters at a projection, which antt's
    /// these, a record with a field of such a type. (Every record is taken to have η, which is
    /// variable or a postulate applied, a record's field of such a term, a function by clauses
    /// variable x (counted from the innermost binder there)?
    /// variable, a constructor that is not in the dump, a definition that may unfold)
    arity: usize,
    base: usize,
    Certain,
    cl: &Clause,
    crate::lifted::clauses_of(em.lib, q)
    cs.iter().any(|cl| {
    em.ctors
    em.overrides.as_ref().is_some_and(|dir| {
    em: &'a Emitter<'e>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    em: &Emitter<'_>,
    f: &QName,
    fn any_arg<'t>(
    fn any_term<'t>(&self, ts: impl Iterator<Item = &'t Term>, x: usize) -> Depends {
    fn applied(&self, mut ty: Term, args: &Args) -> Option<Term> {
    fn certain(&self) -> bool {
    fn certain_if(certain: bool) -> NoShape {
    fn depends(&self, t: &Term, x: usize, locals: &mut Locals) -> Depends {
    fn depends_fuel(&self, t: &Term, x: usize, locals: &mut Locals, fuel: usize) -> Depends {
    fn has_content(&self, ty: &Term, fuel: usize) -> bool {
    fn new(shown: impl Into<String>, sure: NoShape) -> Culprit {
    fn spine(&self, t: &Term, x: usize, locals: &mut Locals) -> Option<Depends> {
    fn stuck(&self, t: &Term) -> bool {
    fn type_of(&self, y: usize, locals: &Locals) -> Option<Term> {
    fn type_of_applied(&self, t: &Term, locals: &Locals) -> Option<Term> {
    fn unfold_alias(&self, f: &QName, args: &Args) -> Option<Term> {
    fname: &str,
    fname: &str,
    for (ci, cl) in pcs.iter().enumerate() {
    for (i, b) in c.tel.iter().enumerate() {
    for (p, a) in c.pats.iter().zip(xs) {
    for c in cs {
    for p in &c.pats {
    for p in (0..k).filter(|p| counts(sig, *p)) {
    format!(
    found
    fuel: usize,
    if clauses.is_empty() {
    if cs
    if em.exact_clauses(pcs).is_some() {
    if k >= nb {
    if let Some(b) = &c.body {
    if let Some(b) = psig.binders.get(k)
    if let Some(fi) = em.fields.get(f) {
    if let Some(Pattern::Con(pc, _)) = cl.pats.get(k).map(|p| &p.value)
    if pcs
    if super::decl::not_printed_as_clauses(em, pcs) {
    k: usize,
    k: usize,
    k: usize,
    let arity = cs
    let arity = pcs
    let cx = DepCx { em, sig, base: k };
    let index_pos: Vec<usize> = {
    let k = root_split(em, pcs)?;
    let keep = kept_positions(em, &parent.text, &psig, k).ok()?;
    let keep = kept_positions(em, &parent.text, psig, k)?;
    let mut clauses: HashMap<usize, ClausePlan> = HashMap::new();
    let mut doubts: Vec<(usize, String)> = Vec::new();
    let mut eq_indices: Option<Vec<usize>> = None;
    let mut name = format!("{plocal}'");
    let mut pins: HashSet<usize> = HashSet::new();
    let mut sigma: Vec<Option<Rc<Term>>> = vec![None; n];
    let mut work: Vec<usize> = Vec::new();
    let n = c.tel.len();
    let n = c.tel.len();
    let nb = sig.binders.len();
    let pcs = clauses_of(em, parent)?;
    let pinned: HashSet<usize> = match &*sig.binders[k].ty {
    let plocal = em
    let psig = em.sig_unfolded(parent, arity)?;
    let Some(body) = &c.body else { return false };
    let Some(c) = cs.first() else { return true };
    let Some(cs) = clauses_of(em, f) else {
    let Some(cs) = clauses_of(em, f) else {
    let Some(k) = root_split(em, cs) else {
    let Some(psig) = em.sig_unfolded(f, arity) else {
    let Some(sigma) = sigma.into_iter().collect::<Option<Vec<_>>>() else {
    let width = cs.iter().map(|c| c.pats.len()).min()?;
    match crate::syntax::db::subst(body, 0, &sigma) {
    match doubts.into_iter().find(|(j, _)| !pins.contains(j)) {
    match p {
    match sig.binders[j].name.as_str() {
    match t {
    matches!(sig.binders[j].slot, Slot::Implicit | Slot::Explicit)
    module_locals: &HashSet<String>,
    module_locals: &HashSet<String>,
    No,
    Ok((0..nb)
    Ok(Hyp {
    own: &dyn Fn(usize) -> bool,
    params: &[Rc<Term>],
    parent: &QName,
    parent: &QName,
    plocal: &str,
    psig: &super::sig::Sig,
    pub arity: usize,
    pub clauses: HashMap<usize, ClausePlan>,
    pub eq_indices: Option<Vec<usize>>,
    pub fn for_clause(&self, em: &Emitter<'_>, cl: &Clause) -> Option<(usize, ClausePlan)> {
    pub hyps: Vec<Hyp>,
    pub keep: Vec<usize>,
    pub name: String,
    pub parent: QName,
    shown: String,
    sig: &'a super::sig::Sig,
    sig: &super::sig::Sig,
    sig: &super::sig::Sig,
    Some(Plan {
    sure: NoShape,
    taken: &[String],
    Unsure(String),
    Unsure,
    walk_r(em, t, d, false, f)
    while let Some(p) = work.pop() {
    while module_locals.contains(&name)
    whole: bool,
    xs: &[Arg<Rc<Term>>],
    Yes,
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
    })
    })
    })
    })
    })
    };
    };
    };
    };
    };
    };
    };
#[allow(clippy::too_many_arguments)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, PartialEq, Eq)]
) -> bool {
) -> Option<Plan> {
) -> Result<HashSet<usize>, String> {
) -> Result<Hyp, String> {
) -> Result<Vec<usize>, String> {
// (the signs of a lifted where-helper in a dump: crate::lifted)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! field; may_match_by_equations and root_split answer questions about a function's match.
//! Plans for the printers of a function's clauses (decl.rs, term.rs). plan_infinitary switches off
//! the case-tree rewrite and the padding for a function that recurses through a function-valued
/// 'k': what it takes as arguments, and whether antt makes the match by index equations. Err: why
/// 'lam : ((x : ℕ) → D (suc e) m) → D e (suc m)'). A function that calls itself through such a field,
/// 'recv': t stands as the receiver of a projection ('t .π', possibly '.π .π' …').
/// 'sig') depend on among the earlier binders, and what those binders' types depend on in turn:
/// 'size (lam h) = suc (size (h zero))', where antt makes the match by index equations gets a plan.
/// a call in this shape: one such field used, the call with all the arguments the clauses bind, the
/// A clause standing under d outer binders: telescope entry i under d+i, patterns and body
/// a dependence, or where binder k's type is no data type applied and mentions an earlier argument.
/// Agda's path type, which the converter writes as antt's own.
/// An infinitary field is a constructor field that is a function into the matched type ('h' in
/// and 'name'.
/// antt's induction hypothesis for one of the recursive fields of a clause's pattern. No clause
/// argument of a hypothesis, nor an IsOne proof, which antt does not write)?
/// as postulates; for antt they are its own primitives, with computation and η-laws of their own.
/// Can this definition, applied to these arguments, certainly not compute to a variable or a
/// compares the two terms AT THEIR TYPE, so a variable that a definition computes away, or that
/// constructor form?
/// Could 'f xs' compute to a term antt sees a pattern shape in (then antt may see one where
/// Does a term depend on a variable in antt's sense, as far as the dump shows? antt (matches §5;
/// doubt, true. 'own': the variables a match is stuck on for good; 'whole': 'f xs' is all of it.
/// Every application head inside t: (head, args, binders between the entry's root and it, is
/// Every Yes and No holds whether antt's copy of an unfolded name is whole or a hole (opaque).
/// exact-clauses pass would rewrite.
/// f's root split: the leftmost position where every clause has a data-constructor or
/// fixed arguments and levels the clause's own. None also for a function that cover.rs's
/// Has q a hand-written override (overrides/<Module>/<local>.antt)? antt's copy of q is then
/// How a refusal names argument j of a signature.
/// How sure agda2antt is that antt sees no pattern shape in a term of a declared index.
/// Is 'c' the constructor of a record with named fields (any record but the built-in Σ)? antt
/// Is position j an argument of antt's function at all (not a universe level, which is no
/// Is q one of Agda's cubical built-ins (PathP, Sub, Partial, I, IsOne, …)? The dump shows them
/// itself, the matched type's index variables, levels, IsOne proofs, and what antt fixes: what the
/// literal pattern (antt's exact-split choice, matches §4.5). None for a copattern or split-free f.
/// lower.rs free_vars_exact) puts a fresh variable in the variable's place, evaluates again and
/// May antt make f's match at its root split by index equations? False only where make_hyp is
/// names it: what is read of it is whether antt makes the match by index equations ('eq_indices')
/// None for a λ's, which the dump does not give.
/// Of the culprits found in a declared index: a certain one if there is any, else the first.
/// only: never in such a record's value.
/// parameters depend on and what those arguments' types depend on in turn (matches §5.1/(b)), not
/// patterns (for_clause), so they leave the clauses of a function with a plan as they are.
/// sees a pattern shape in a variable, a data constructor over shapes and a positional tuple
/// stands in a term of a type with one value only (η at a record), is not depended on.
/// sure it does not (the matched type has no indices, or every constructor's result indices are
/// that cannot be told.
/// The call is printed as Agda has it. In a function with a plan, function_clauses does not rewrite
/// the clauses into a case tree, pad them or split them pointwise; it keeps a trailing pattern past
/// the declared type shows a definition)? False only where the dump shows that it cannot; in
/// The hypothesis of clause 'cl' of 'parent' for a recursive field of its pattern at the root split
/// the positions antt pins (matches §5). Err where a dependence cannot be read off the dump.
/// The positions of f's signature the hypothesis at root split k takes: every binder except k
/// The refusal for a dependence that cannot be read off the dump.
/// The signature whose binders a term asked about lives under.
/// The types of the variables bound INSIDE the term asked about, innermost last: a Π's domain;
/// the Π-spine as a pattern; and it keeps other names off Hyp::name. None where no clause has such
/// this Def the receiver of a record projection).
/// under d+n. With d = 0 a telescope position t is Var(D-1-t) at any visit depth D.
/// variables or constructors applied to variables), or where f has no root split.
/// variables: its description for a message, and how sure that is (make_hyp's 'culprit').
/// What in a declared index keeps it from being a variable or constructors applied to
/// what only an index variable's type mentions. Err with the reason where the dump does not settle
/// What plan_infinitary found. The printers know a clause of the parent again by its telescope and
/// What the terms 'params' (the parameter arguments of the matched argument's type, binder k of
/// whatever that file says: it may compute otherwise than the dump's clauses.
const PATHP: &str = "Agda.Primitive.Cubical.PathP";
enum Depends {
enum NoShape {
fn arg_name(sig: &super::sig::Sig, j: usize) -> String {
fn certain_first(found: Vec<Culprit>) -> Option<Culprit> {
fn counts(sig: &super::sig::Sig, j: usize) -> bool {
fn cubical_builtin(q: &QName) -> bool {
fn declared_record_constructor(em: &Emitter<'_>, c: &QName) -> bool {
fn doubt(fname: &str, sig: &super::sig::Sig, j: usize, place: &str, what: &str) -> String {
fn has_override(em: &Emitter<'_>, q: &QName) -> bool {
fn kept_positions(
fn make_hyp(
fn may_unfold_to_a_shape(
fn pinned_by_parameters(
fn walk(em: &Emitter<'_>, t: &Term, d: usize, f: &mut Visit<'_>) {
fn walk_clause(em: &Emitter<'_>, c: &Clause, d: usize, f: &mut Visit<'_>) {
fn walk_pat(em: &Emitter<'_>, p: &Pattern, d: usize, f: &mut Visit<'_>) {
fn walk_r(em: &Emitter<'_>, t: &Term, d: usize, recv: bool, f: &mut Visit<'_>) {
impl Culprit {
impl DepCx<'_, '_> {
impl NoShape {
impl Plan {
pub fn may_match_by_equations(em: &Emitter<'_>, f: &QName) -> bool {
pub fn plan_infinitary(
pub fn root_split(em: &Emitter<'_>, cs: &[Clause]) -> Option<usize> {
pub struct ClausePlan {
pub struct Hyp {
pub struct Plan {
pub(super) fn clauses_of<'e>(em: &'e Emitter<'_>, q: &QName) -> Option<&'e [Clause]> {
struct Culprit {
struct DepCx<'a, 'e> {
type Args = [Arg<Rc<Term>>];
type Locals = Vec<Option<Rc<Term>>>;
type StuckTest<'a> = dyn Fn(&QName, &[Arg<Rc<Term>>]) -> bool + 'a;
type Visit<'a> = dyn FnMut(&QName, &Args, usize, bool) + 'a;
use crate::lifted::is_pos;
use crate::syntax::{Arg, Clause, Defn, Pattern, QName, Term};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use super::Emitter;
use super::sig::Slot;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
