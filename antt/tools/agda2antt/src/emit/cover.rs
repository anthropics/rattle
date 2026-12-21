





















                                .any(|(i, b)| go(em, &b.ty, q, cl, p0, d + i))
                                .enumerate()
                                .iter()
                                || c.body.as_ref().is_some_and(|b| go(em, b, q, cl, p0, d + n))
                            .all(|(a, p)| arg_is_pat(em, &a.value, &p.value, d));
                            .iter()
                            .zip(&cl.pats[..p0])
                            branch.push(self.specialize(r, prefix, c, &cs[k].1, ty)?)
                            c.tel
                            info: a.info,
                            info: VISIBLE,
                            info: VISIBLE,
                            let n = c.tel.len();
                            value: dots(&a.value, d, r, con),
                            value: Pattern::Con(q("zero"), vec![]),
                            value: Pattern::Var(1),
                        && !seen.contains(c)
                        && args[..p0]
                        (Some(Pattern::Con(..)), _) => {}
                        (Some(Pattern::Con(c2, _)), _) if c2 == c => branch.push(r.clone()),
                        (Some(Pattern::Var(_)), Some((ty, cs))) => {
                        .all(|p| matches!(p.value, Pattern::Var(_) | Pattern::Proj(_)))
                        .any(|k| matches!(pat_at(&r.pats, &path[..=k]), Some(Pattern::Var(_))))
                        .cloned()
                        .collect(),
                        .collect();
                        .filter(|r| matches!(pat_at(&r.pats, prefix), Some(Pattern::Con(c2, _)) if *c2 == c))
                        .iter()
                        .iter()
                        .iter()
                        .iter()
                        .map(|a| Arg {
                        .map(|k| limit + 1 + k)
                        .map(|r| next(r).unwrap_or(r.pats.len()))
                        .min()?;
                        .position(|p| matches!(p.value, Pattern::Proj(_)))
                        _ => return None,
                        _ => Visibility::Hidden,
                        Arg {
                        Arg {
                        con_here.get_or_insert_with(|| c.clone());
                        None => next.push(r),
                        seen.push(c.clone());
                        Some((ty, cs)) => next.push(self.specialize(&r, prefix, &c, &cs[0].1, ty)?),
                        super::sig::Slot::Explicit => Visibility::Visible,
                        || cs.iter().any(|c| {
                        }
                        })
                        })
                        },
                        },
                    !own || args_go(args, d)
                    && !fields.contains(&f)
                    && !order.contains(&k)
                    && let Some(k) = names.iter().position(|n| n == c)
                    (0..path.len())
                    (Some(Pattern::Con(a, _)), Some(Pattern::Con(b, _))) => a != b,
                    ..a.info
                    .all(|(a, q)| arg_is_pat(em, &a.value, &q.value, d))
                    .and_then(|f| self.fields.get(&f).map(|fi| fi.record.clone()))
                    .and_then(|rec| self.records.get(&rec))
                    .any(|p| matches!(p.value, Pattern::Proj(_)));
                    .cloned()
                    .collect();
                    .filter(|r| proj(r).as_ref() == Some(&f))
                    .is_some_and(|ri| ri.fields.iter().all(|f| given.contains(f)));
                    .iter()
                    .iter()
                    .iter()
                    .pats
                    .zip(ps)
                    // a dot, absurd, foreign literal or projection where the tree splits
                    ],
                    _ => true,
                    args_go(a, d)
                    args_go(a, d)
                    break (d.clone(), args.clone(), vec![con.clone()], npars);
                    c.clone(),
                    changed |= sub != part;
                    fields.push(f);
                    fuel -= 1;
                    go(&a.value, here, refutable, out);
                    go(em, l, q, cl, p0, d)
                    here.pop();
                    here.push(k);
                    if let Some(Pattern::Con(c, _)) = pat_at(&r.pats, prefix)
                    info: *info,
                    info: a.info,
                    let limit2 = group
                    let npars = self.records.get(d)?.npars;
                    let own = args.len() >= p0
                    let part: Vec<Clause> = rows
                    let sub = self.expand(part.clone(), copattern, limit, refutable, depth + 1)?;
                    match (pat_at(&r.pats, prefix), ty) {
                    match ty {
                    omega: true,
                    order.push(k);
                    order.push(k);
                    out.extend(group);
                    out.extend(self.expand(group, false, usize::MAX, refutable, depth + 1)?);
                    out.extend(self.expand(group, true, limit2, refutable, depth + 1)?);
                    out.extend(sub);
                    out.push(here.clone());
                    ps.iter()
                    q("pair"),
                    r.pats[limit + 1..]
                    r.pats[limit + 1..]
                    relevant: true,
                    return None;
                    return None;
                    return None;
                    return Some((path, false));
                    return Some((path, true));
                    return Some(rows);
                    Some(_) => return None,
                    Some(Pattern::Con(c, _)) => {
                    Some(Pattern::Var(_)) | None => {}
                    ty = self.unfold_once(d, args)?;
                    value: map_pat_vars(&a.value, f),
                    value: Pattern::Var(n2 - 1 - (t + k)),
                    vec![
                    vis(Rc::new(Term::Con(q("suc"), vec![vis(v(1))]))),
                    vis(v(0))
                    visibility: match b.slot {
                    visibility: Visibility::Hidden,
                    {
                    || super::sig::is_def(&b.ty, super::sig::ISONE)
                    }
                    }
                    }
                    }
                    },
                && args[npars..]
                && args[npars..].len() == ps.len()
                ),
                ),
                .1
                .any(|r| matches!(pat_at(&r.pats, prefix), Some(Pattern::Var(_))));
                .collect(),
                .collect(),
                .collect();
                .enumerate()
                .flatten()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|(c, _)| c.clone())
                .map(|(k, (info, _, _))| Arg {
                .map(|a| Arg {
                .next()?
                .position(|p| matches!(p.value, Pattern::Proj(_)))
                // ('R.g (f zero) true = a') would still need the row for the rest
                // a path constructor (an interval argument) or a constructor over a proof: not
                // a split this pass makes
                // above the split only a record constructor can stand in the driver (a data
                // an ordinary row standing first takes the whole case — unless it does project,
                // constructor there would itself be the split): η-expand the variable rows
                // copattern definition of their own past this projection; otherwise an ordinary
                // every row has a constructor here and they differ: partition in order of
                // first appearance and go on inside each part
                // further right than the others (left as it is, for decl.rs to report)
                // not regrouped by constructor
                // nothing happened below: the rows as written (interleaved as they were),
                // one (first match among them), unless their lengths differ
                // the field's rows project again further right ('.snd .fst x = …'): a
                // … and give it whole: a field given only at some of its own argument patterns
                2,
                ]
                _ => None,
                _ => return None,
                _ => return None,
                continue;
                continue;
                cs.len() != names.len() || cs.iter().zip(&names).any(|((c, _), n)| c != n)
                Defn::Data { pars, cons } => break (d.clone(), args.clone(), cons.clone(), *pars),
                Defn::Function(_) if fuel > 0 => {
                Defn::Record { con, .. } => {
                fields.push((info, b.name.clone(), Rc::new(db::subst(&b.ty, k, &params))));
                for (k, a) in ps.iter().enumerate() {
                for (r, ty) in rows.into_iter().zip(&typed) {
                for (r, ty) in rows.iter().zip(&typed) {
                for c in seen {
                for r in &rows {
                if !all_given || !whole {
                if !order.contains(&k) {
                if differ {
                if group.iter().any(|r| next(r).is_some()) {
                if let Some(f) = proj(r)
                if let Some(Pattern::Con(c, _)) = pat_at(&r.pats, prefix)
                if names.len() != 1 || names[0] != c {
                if refutable(c) {
                if super::sig::is_def(&b.ty, super::sig::INTERVAL)
                if var_above {
                info: *info,
                info: a.info,
                info: ArgInfo {
                info: VISIBLE,
                info: VISIBLE,
                info: VISIBLE,
                let all_given = proj(&rows[0])
                let c = &names[k];
                let c = con_here?;
                let differ = rows.iter().any(|r| match (pat_at(&r.pats, &path), here) {
                let given: Vec<QName> = rows[..k].iter().filter_map(&proj).collect();
                let group: Vec<Clause> = rows
                let here = matches!(pat_at(&r.pats, prefix), Some(Pattern::Var(_)));
                let here = pat_at(&d.pats, &path);
                let info = ArgInfo {
                let mut branch = Vec::new();
                let mut changed = false;
                let mut next = Vec::new();
                let mut out = Vec::new();
                let mut seen: Vec<QName> = Vec::new();
                let next = |r: &Clause| {
                let projects = rows[0]
                let Some(Pattern::Var(v)) = pat_at(&r.pats, prefix) else {
                let t = r.tel.len().checked_sub(1 + v)?;
                let var_above = rows.iter().any(|r| {
                let whole = rows[..k].iter().all(|r| {
                match pat_at(&r.pats, prefix) {
                name: b.name.clone(),
                name: name.clone(),
                other => other.clone(),
                out.extend(self.expand(branch, copattern, limit, refutable, depth + 1)?);
                Pattern::Con(c, ps) => Pattern::Con(
                Pattern::Dot(t) => Pattern::Dot(Rc::new(replace(t, d, r, con))),
                Pattern::Var(w + r - 1)
                Pattern::Var(w)
                return None;
                return None;
                return None;
                return Pattern::Var(w);
                return Some(if changed { out } else { rows });
                return Some(if projects { rows } else { rows[..1].to_vec() });
                return Some(rows[..1].to_vec());
                rows = next;
                rows.truncate(k);
                self.constructors_at(&r.tel[t].ty)
                Some(Pattern::Proj(f)) => Some(f.clone()),
                sub.clone()
                Term::Def(d2, _) if d2 == d => {}
                Term::Def(f, args) if f == q => {
                Term::Lam(_, _, b) => go(em, b, q, cl, p0, d + 1),
                Term::PatLam(cs, a) => {
                Term::Pi(a, _, b) => go(em, &a.value, q, cl, p0, d) || go(em, b, q, cl, p0, d + 1),
                Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
                Term::Sort(crate::syntax::Sort::Set(l) | crate::syntax::Sort::Prop(l)) => {
                Term::Var(_, a) | Term::Con(_, a) | Term::Def(_, a) | Term::Meta(_, a) => {
                ty: Rc::new(replace(&b.ty, u - t - 1, r, &con)),
                ty: ty.clone(),
                typed.push(if here { Some(per_row(r)?) } else { None });
                value: dots(&map_pat_vars(&a.value, &mut remap), d_body, r, &con),
                value: Pattern::Con(
                value: Pattern::Con(q("true"), vec![]),
                value: Pattern::Var(3),
                value: Rc::new(db::shift(&a.value, r as isize, 0)),
                value: Rc::new(Term::Var(r - 1 - k, vec![])),
                vec![
                {
                {
                {
                |a: &[Arg<Rc<Term>>], d: usize| a.iter().any(|x| go(em, &x.value, q, cl, p0, d));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if group.iter().any(|r| r.pats.len() != group[0].pats.len()) {
                } else {
                })
                })
                });
                });
                });
                },
                };
                };
                };
            )
            .as_ref()
            .body
            .bytes()
            .collect();
            .collect();
            .fold(7u64, |a, b| a.wrapping_mul(31).wrapping_add(b as u64));
            .get(c)
            .is_some_and(|(owner, _)| !self.records.contains_key(owner))
            .iter()
            .iter()
            .iter()
            .map(|a| Arg {
            .map(|a| Arg {
            .map(|b| Rc::new(replace(b, d_body, r, &con)));
            .map(|c| proj_at(c).unwrap_or(c.pats.len()))
            .min()?;
            .pats
            // ('squash : (x y : D) → x ≡ y'), which is no case of an eliminator this way
            // a leaf: every row agrees with the first wherever the first has a constructor, so
            // a projection-free row further down matches the whole case for any field no
            // a variable here in some row: its type — read in THAT row's telescope, whose
            // all rows after it go); otherwise the rows stay as they are, for decl.rs to report
            // becomes; every such row must name the same ones
            // copattern definition keeps its fields' rows, first-match applying per field to
            // earlier row gives: when the earlier rows give every field it is shadowed (it and
            // entries to the left may differ from another row's — says which constructors it
            // that order (so clauses keep their places), then the rest as declared; a row
            // the patterns after the projection (an ordinary row standing first takes the
            // the split: one branch per constructor — those some row names here first, in
            // the target must be the type itself: a path constructor ends in a path type
            // whatever any row matches, the first matches too — the rest are shadowed. A
            // whole case; one standing later is left for decl.rs to report)
            // with another constructor here cannot match in that branch
            _ => return None,
            _ => {}
            Arg {
            Arg {
            Arg {
            args.len() >= npars
            c.clone(),
            c.clone(),
            c.pats
            cargs.push(Arg {
            fields
            for (k, b) in sig.binders[npars..].iter().enumerate() {
            for f in fields {
            for k in 0..names.len() {
            for k in order {
            for path in con_paths(&d.pats, limit, refutable) {
            for r in &rows {
            for r in &rows {
            for r in &rows {
            for r in &rows {
            idx: h,
            if !at_split {
            if !copattern {
            if !has_var && !at_split {
            if !has_var {
            if let Some(k) = rows.iter().position(|r| proj(r).is_none()) {
            if proj(&rows[0]).is_none() {
            if sig.binders.len() < npars {
            if typed.iter().flatten().any(|(_, cs)| {
            if u == t {
            info: VISIBLE,
            let args_go =
            let at_split = k + 1 == path.len();
            let entry = self.entry(d)?;
            let has_var = rows
            let mut con_here: Option<QName> = None;
            let mut fields = Vec::new();
            let mut fields: Vec<QName> = Vec::new();
            let mut order: Vec<usize> = Vec::new();
            let mut out = Vec::new();
            let mut out = Vec::new();
            let mut rows = rows;
            let mut typed: Vec<Option<Ctors>> = Vec::new();
            let names: Vec<QName> = typed
            let npars = em.ctors.get(c).map_or(0, |(_, n)| *n);
            let per_row = |r: &Clause| -> Option<Ctors> {
            let prefix = &path[..=k];
            let proj = |r: &Clause| match r.pats.get(limit).map(|p| &p.value) {
            let sig = self.sig(&c)?;
            let Some(u) = (n - 1).checked_sub(w) else {
            let Term::Def(d, args) = &ty else {
            match &*sig.result {
            match &entry.defn {
            match p {
            match t {
            module_hash: h,
            other => other,
            out.push((c, fields));
            Pattern::Con(_, ps) => p = &ps.get(*k)?.value,
            Pattern::Con(c, ps) => {
            Pattern::Lit(_) => out.push(here.clone()),
            Pattern::Var(w) => Pattern::Absurd(w),
            ps.iter()
            replace(&t, 1, 0, &zero),
            replace(&t, 1, 1, &suc_m),
            return (depth <= 64).then_some(rows);
            return None;
            return None;
            return None;
            return None;
            return Some(out);
            return Some(out);
            rows.len()
            rows.len().min(1)
            tel.push(Binder {
            tel.push(Binder {
            Term::Var(
            Term::Var(1, vec![vis(zero.clone()), vis(v(0))])
            text: name.into(),
            value: t,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if u < t {
            } else {
            })
            })
            }) {
            });
            });
            });
            },
            },
            },
            };
            };
            };
            };
        &self,
        &self,
        &self,
        (_, Pattern::Dot(_)) => true,
        (out != rows).then_some(out)
        (Term::Con(c, args), Pattern::Con(c2, ps)) if c == c2 => {
        (Term::Lit(l), Pattern::Lit(l2)) => l == l2,
        (Term::Var(i, a), Pattern::Var(x)) => a.is_empty() && *i >= d && i - d == *x,
        ),
        );
        );
        );
        // A = 2, n = 1, x = 0. Split n into 'suc m' (one field): A = 2, m = 1, x = 0, and
        // a clause list the tree leaves as it is (already exact along Agda's split order,
        // an ordinary function whose clauses bind different numbers of arguments ('k false =
        // constructor columns from the tree; left as it is
        // context [A, n, x] seen from a term under one binder above n (d = 1, the x):
        // identity is (idx, module_hash): derive both from the text
        // indices: the type is applied past its parameters
        // n ↦ suc m; into 'zero' (no field): A = 1, x = 0, n ↦ zero.
        // nothing shadowed) keeps its text: the caller goes on with the original
        // pattern variables count from the telescope's end: those bound before t move out by
        // r − 1, those after keep their index, t itself becomes the constructor pattern
        // the constructor term over the new fields, in the context tel[..t] ++ fields
        // the limit hides later columns (a copattern prefix)
        // through aliases ('HLevel = ℕ'): a single-clause definition without patterns unfolds
        // λ m → …' beside 'k b (suc n) = …'): the shorter clause hides the longer one's
        ];
        _ => false,
        Arg {
        assert_eq!(
        assert_eq!(
        assert_eq!(con_paths(&pats, 2, &refutable), vec![vec![1, 0]]);
        assert_eq!(con_paths(&pats, 3, &refutable), vec![vec![1, 0], vec![2]]);
        assert_eq!(pat_at(&pats, &[0, 0]), None);
        assert_eq!(pat_at(&pats, &[1, 1]), Some(&Pattern::Var(1)));
        c: &QName,
        cl.body.as_ref().is_some_and(|b| go(self, b, q, cl, p0, 0))
        cl: &Clause,
        copattern: bool,
        copattern: bool,
        depth: usize,
        fields: &Fields,
        fn dots(p: &Pattern, d: usize, r: usize, con: &Rc<Term>) -> Pattern {
        fn go(em: &Emitter<'_>, t: &Term, q: &QName, cl: &Clause, p0: usize, d: usize) -> bool {
        for (_, name, ty) in fields {
        for (k, (info, _, _)) in fields.iter().enumerate() {
        for (u, b) in cl.tel.iter().enumerate().skip(t + 1) {
        for c in cons {
        for d in &rows[..drivers] {
        for k in 0..path.len() {
        go(&p.value, &mut vec![j], refutable, &mut out);
        if !copattern && rows.iter().any(|r| r.pats.len() != rows[0].pats.len()) {
        if args.len() != npars {
        if rows.is_empty() || depth > 64 {
        let (d, args, cons, npars) = loop {
        let body = cl
        let con = Rc::new(Term::Con(c.clone(), cargs));
        let copattern = clauses.iter().any(|c| proj_at(c).is_some());
        let d = &d;
        let d_body = n - 1 - t;
        let drivers = if copattern {
        let h = name
        let limit = clauses
        let mut cargs: Vec<Arg<Rc<Term>>> = pargs
        let mut fuel = 4;
        let mut out = Vec::new();
        let mut remap = |w: usize| -> Pattern {
        let mut rows = rows;
        let mut tel: Vec<Binder> = cl.tel[..t].to_vec();
        let mut ty = ty.clone();
        let n = cl.tel.len();
        let n2 = n + r - 1;
        let out = self.expand(rows.clone(), copattern, limit, &refutable, 0)?;
        let params: Vec<Rc<Term>> = args.iter().rev().map(|a| a.value.clone()).collect();
        let pats = cl
        let pats = vec![
        let Pattern::Var(v) = pat_at(&cl.pats, path)? else {
        let proj_at = |c: &Clause| {
        let r = fields.len();
        let refutable = |c: &QName| *c != q("pair");
        let refutable = |c: &QName| self.splits(c);
        let rows: Vec<Clause> = clauses.to_vec();
        let Some((path, _)) = self.split_position(&rows, copattern, limit, refutable) else {
        let sub = Pattern::Con(
        let suc_m = Rc::new(Term::Con(q("suc"), vec![vis(v(0))])); // over the field, innermost
        let t = n.checked_sub(1 + v)?;
        let t = Term::Var(2, vec![vis(v(1)), vis(v(0))]); // A n x
        let Term::Def(_, pargs) = params_of else {
        let zero = Rc::new(Term::Con(q("zero"), vec![]));
        limit: usize,
        limit: usize,
        match p {
        match p {
        None
        omega: true,
        other => other.clone(),
        params_of: &Term,
        path: &[usize],
        Pattern::Absurd(v) => match f(*v) {
        Pattern::Con(c, ps) => Pattern::Con(
        Pattern::Var(v) => f(*v),
        QName {
        Rc::new(Term::Var(i, vec![]))
        refutable: &dyn Fn(&QName) -> bool,
        refutable: &dyn Fn(&QName) -> bool,
        relevant: true,
        rows: &[Clause],
        rows: Vec<Clause>,
        self.ctors
        Some((ty, out))
        Some(Clause { tel, pats, body })
        Some(rows)
        visibility: Visibility::Visible,
        }
        }
        }
        }
        }
        }
        }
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
        },
        };
        };
        };
        };
        };
        };
        };
    #[test]
    #[test]
    ) -> Option<(Path, bool)> {
    ) -> Option<Clause> {
    ) -> Option<Vec<Clause>> {
    /// 'p0' (which is how a copattern clause projects the record being defined — not a call)?
    /// (for a copattern definition, of the clauses in order) at which some clause holds a
    /// Clause 'cl' with the variable at 'path' (which must hold Pattern::Var) instantiated to
    /// constructor 'c' over fresh fields: the telescope entry replaced by the fields', every
    /// constructors — a leaf.
    /// Does the clause body call 'q' other than on the clause's own patterns before position
    /// fields, then each field's clauses past it are treated as a definition of their own.
    /// Is this constructor one a case tree splits on (a data constructor, not a record's)?
    /// it), and ty unfolded to the data type applied (the constructor term takes its
    /// later type, dot pattern and the body rewritten, the pattern replaced by 'c ȳ'.
    /// None when the tree leaves them as they are, or they are beyond this pass. For clauses
    /// parameters from there): for a data type without indices or path constructors, all of
    /// telescopes instantiated at ty's parameters (each field's type under the fields before
    /// The clauses of a function as the leaves of Agda's case tree over them (module doc), or
    /// The constructors to specialize a variable of type 'ty' to, with their field
    /// them in declaration order; for a record, its constructor; otherwise None.
    /// variable — there or above it — or the clauses hold different constructors; and
    /// Where the case tree splits next: the first constructor position of the first clause
    /// whether a variable is involved. None: the clauses agree everywhere the drivers have
    /// with projection patterns the columns before the projection are made uniform across all
    const VISIBLE: ArgInfo = ArgInfo {
    db::subst(&widened, d, std::slice::from_ref(con))
    fn constructor_positions_are_listed_depth_first_and_record_constructors_do_not_split() {
    fn constructors_at(&self, ty: &Term) -> Option<Ctors> {
    fn expand(
    fn go(p: &Pattern, here: &mut Path, refutable: &dyn Fn(&QName) -> bool, out: &mut Vec<Path>) {
    fn q(name: &str) -> QName {
    fn replacing_a_split_variable_renumbers_around_the_new_fields() {
    fn specialize(
    fn split_position(
    fn splits(&self, c: &QName) -> bool {
    fn v(i: usize) -> Rc<Term> {
    fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
    for (j, p) in pats.iter().enumerate().take(limit) {
    for k in rest {
    let (first, rest) = path.split_first()?;
    let mut out = Vec::new();
    let mut p = &pats.get(*first)?.value;
    let widened = db::shift(t, r as isize, d + 1);
    match (t, p) {
    match p {
    out
    pub fn calls_self_elsewhere(&self, q: &QName, cl: &Clause, p0: usize) -> bool {
    pub fn exact_clauses(&self, clauses: &[Clause]) -> Option<Vec<Clause>> {
    Some(p)
    use super::*;
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! ('fst (h n A) = … ; snd (h zero A) = … ; snd (h (suc n) A) = …'). antt's clauses are an
//! A leaf is a clause of the source with some variables instantiated by constructors, so it
//! absurd or literal pattern at a split position, or an ordinary function whose clauses bind
//! Agda reads a function's clauses top to bottom and takes the first that matches: a variable
//! Agda's coverage checker (Agda.TypeChecking.Coverage) builds a case tree from such a list:
//! blocking the first clause that could still match. This module builds that tree for the
//! constructor and some clause a variable, specializes the variable clause to each
//! constructor of the column's data type, and drops clauses that can no longer match — and
//! copattern_body) wants one left-hand-side shape before the projection.
//! definition's clauses may split the arguments before the projection differently per field
//! different numbers of arguments, leaves the clauses as they were.
//! equalities of Agda's tree. Not a copattern definition: Agda splits on the projection first,
//! exact case tree (matches §4.5: every clause at a split column has a constructor
//! From Agda's first-match clause lists to antt's exact case trees.
//! hands back the leaves as the new clause list; past a projection, each field's clauses are
//! it matches the clauses in order against the case at hand and splits on the leftmost variable
//! later clause may refine a column an earlier one leaves variable, and a copattern
//! means what the source meant there, and an ordinary function keeps the definitional
//! pattern may follow constructor patterns in the same column ('f zero = a ; f n = b'), a
//! record per prefix case and computes 'h n A .fst' only once n is a constructor — a dependent
//! so 'fst (h n A)' computes at a neutral n, while antt, which has no copatterns, gets one
//! split (no indices, no path constructors) and records (their one constructor); a dot,
//! that relied on the former is then antt's to reject, visibly. Only plain data types are
//! there, no first-match, no catch-all), and its copattern translation (decl.rs
//! treated the same way again.
//! types it handles — it splits where the first clause (for copatterns: any clause) has a
/// (index d) by 'con' (a term over the r new field binders, which take its place) and make room
/// A constructor's fields, instantiated at a type's parameters: (how the pattern binds it, its
/// A position in a clause's patterns: a column, then constructor-argument indices below it.
/// A variable's type unfolded to a data type applied, with that type's constructors and their
/// Agda name, its type under the fields before it).
/// clause's only at dotted positions is taken for a self-projection — antt then meets the
/// constructor 'refutable' says a case tree splits on (a data constructor; every
/// constructor's sub-patterns are searched, a record's is just not itself a split) — or a
/// Does an argument term (under 'd' binders past the clause telescope) spell a pattern of
/// dot pattern accepts any argument (so a genuine call whose prefix arguments differ from the
/// Every path, depth-first left to right within columns < limit, at which the patterns hold a
/// fields (constructors_at).
/// for the fields: indices above d grow by r − 1.
/// literal, which no split here handles (expand gives up on meeting it).
/// name unbound, visibly).
/// Replace, in a term standing under 'd' binders above the variable being split, that variable
/// the clause's own left-hand side — the same variable, or the same constructor over such? A
fn con_paths(pats: &[Arg<Pattern>], limit: usize, refutable: &dyn Fn(&QName) -> bool) -> Vec<Path> {
fn map_pat_vars(p: &Pattern, f: &mut dyn FnMut(usize) -> Pattern) -> Pattern {
fn pat_at<'a>(pats: &'a [Arg<Pattern>], path: &[usize]) -> Option<&'a Pattern> {
fn replace(t: &Term, d: usize, r: usize, con: &Rc<Term>) -> Term {
impl Emitter<'_> {
mod tests {
pub(super) fn arg_is_pat(em: &Emitter<'_>, t: &Term, p: &Pattern, d: usize) -> bool {
type Ctors = (Term, Vec<(QName, Fields)>);
type Fields = Vec<(ArgInfo, String, Rc<Term>)>;
type Path = Vec<usize>;
use crate::syntax::{Arg, ArgInfo, Binder, Clause, Defn, Pattern, QName, Term, Visibility, db};
use std::rc::Rc;
use super::Emitter;
}
}
}
}
}
}
}
