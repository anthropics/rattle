





















































                                info: hidden,
                                value: v(1),
                            Arg {
                            info: a.info,
                            value: map_pat(&a.value, n, f),
                            vis(v(0)),
                            vis(v(2)),
                            || c.body.as_ref().is_some_and(|b| b.mentions(k + n))
                            },
                        .collect(),
                        .map(|a| Arg {
                        ],
                        c.tel.iter().enumerate().any(|(i, b)| b.ty.mentions(k + i))
                        f.clone(),
                        info: arg_info(&f[0])?,
                        info: hidden,
                        let n = c.tel.len();
                        Term::Lam(info.visibility, "x".into(), Rc::new(body))
                        value: qname(&f[1])?,
                        value: v(1),
                        vec![
                        })
                    "x".into(),
                    )),
                    .collect(),
                    .collect(),
                    .collect(),
                    .fold(Term::Def(c.clone(), all), |body, info| {
                    .iter()
                    .map(|c| map_clause(c, &mut |t, _| go(t)))
                    .map(|c| map_clause(c, &mut |t, under| shift(t, by, cutoff + under)))
                    .map(|c| map_clause(c, &mut |t, under| subst(t, depth + under, sigma)))
                    .rev()
                    // σ is indexed like de Bruijn: σ[0] replaces the innermost of the range
                    apply(&replacement, &args)
                    Arg {
                    assert!(matches!(&*args[0].value, Term::Var(0, a) if a.is_empty()));
                    assert_eq!(args.len(), 1);
                    body: None,
                    body: Some(Rc::new(term(&rest[2])?)),
                    c.clone(),
                    info: *info,
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    info: a.info,
                    let f = list(f, "field")?;
                    let replacement = shift(&sigma[*x - depth], depth as isize, 0);
                    map_args(&go_args(args), &mut |a| shift(a, k as isize, 0));
                    name: b.name.clone(),
                    Ok(Arg {
                    omega: true,
                    pats,
                    pats,
                    ps.iter()
                    Rc::new(Term::Def(
                    relevant: true,
                    tel,
                    tel,
                    Term::Var(*x - n, args)
                    Term::Var(*x, args)
                    ty: Rc::new(f(&b.ty, i)),
                    value: map_pat(&a.value, n, f),
                    value: Rc::new(go(&a.value)),
                    value: Rc::new(shift(&a.value, by, cutoff)),
                    value: Rc::new(subst(&a.value, depth, sigma)),
                    value: Rc::new(subst(&a.value, depth, sigma)),
                    value: Rc::new(Term::Var(k - 1 - i, Vec::new())),
                    vis(v(0)),
                    vis(v(2)),
                    visibility: Visibility::Visible,
                    Visibility::Visible,
                    || cs.iter().any(|c| {
                    })
                    })
                    })
                    },
                "absurd-clause" => Ok(Clause {
                "clause" => Ok(Clause {
                "erased ('@0') in Agda: antt has no such mark, and without it what Agda forbids of an erased thing is allowed. If the mark is no part of what is stated, take it out of the Agda source, or the flag that puts it there (--erase-record-parameters)",
                "irrelevant ('.') in Agda, where any two values at that place count as equal: antt has no such mark, and without it the type is another type. A hand-written override can supply what stands for it (tools/agda2antt/README.md, \"The port tree\")",
                "x".into(),
                "y".into(),
                (x as isize + by) as usize
                )),
                ),
                ..vis(v(0)).info
                .collect()
                .collect(),
                .collect(),
                .collect::<R<_>>()?;
                .enumerate()
                .iter()
                .iter()
                .iter()
                .map(|(i, b)| Binder {
                .map(|a| Arg {
                .map(|a| Arg {
                .map(|f| {
                .pats
                .tel
                ],
                _ => Err(bad("clause or absurd-clause", s)),
                all.extend(missing.iter().enumerate().map(|(i, info)| Arg {
                apply(&reduced, &args[1..])
                Arg {
                Arg {
                Arg {
                args_mention(args, k)
                assoc: Assoc::Non,
                con: qname(&rest[0])?,
                cons: rest[1..].iter().map(qname).collect::<R<_>>()?,
                cs.iter()
                cs.iter()
                cs.iter()
                data: qname(&rest[0])?,
                erased: atom(&rest[1])? == "0",
                eta_expand_calls(&other, &f, 1, &infos),
                f.clone(),
                fields,
                go_args(args),
                go_args(args),
                idx: 1,
                idx: 3,
                if *x < depth {
                info: a.info,
                info: arg_info(&a[0])?,
                info: arg_info(&a[0])?,
                info: arg_info(&rest[0])?,
                info: ArgInfo {
                let args = go_args(args);
                let k = missing.len();
                let missing = &infos[args.len()..];
                let mut all: Vec<Arg<Rc<Term>>> =
                let reduced = subst(body, 0, &[args[0].value.clone()]);
                map_args(args, &mut |a| shift(a, by, cutoff)),
                map_args(args, &mut |a| shift(a, by, cutoff)),
                missing
                module_hash: 2,
                module_hash: 2,
                name: string(&b[0])?,
                other => other.clone(),
                other => panic!("{other:?}"),
                pars: num(&rest[0])? as usize,
                Pattern::Con(c, ps) => Pattern::Con(
                Pattern::Dot(t) => Pattern::Dot(Rc::new(f(t, n))),
                prec: None,
                Rc::new(go(b)),
                Rc::new(shift(b, by, cutoff + 1)),
                Rc::new(subst(b, depth + 1, sigma)),
                Rc::new(Term::Lam(
                Rc::new(Term::Var(0, vec![vis(v(1))])),
                return Err(bad("(arg info term)", s));
                Term::Con(c.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
                Term::Def(c.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
                Term::Def(g, vec![vis(Rc::new(want))])
                Term::Meta(m.clone(), map_args(args, &mut |a| shift(a, by, cutoff)))
                Term::Var(0, args) => {
                text: "M.f".into(),
                text: "M.g".into(),
                ty: Rc::new(term(&b[2])?),
                value: pattern(&a[1])?,
                value: Rc::new(f(&a.value)),
                value: Rc::new(term(&a[1])?),
                value: Rc::new(term(&rest[2])?),
                value: t,
                var(*x, by, cutoff),
                vec![
                visibility: Visibility::Hidden,
                Visibility::Hidden,
                Visibility::Visible,
                x
                x.clone(),
                x.clone(),
                x.clone(),
                }
                }
                } else if *x < depth + n {
                } else {
                })
                })
                })
                })
                }));
                }),
                }),
                },
                },
                },
                },
            "(entry name (type T) defn (fixity ..) [(principal K)])",
            && (self.pats.iter().enumerate()).all(|(j, a)| a.value == Pattern::Var(p - 1 - j))
            (false, _) => Some(
            (true, false) => Some(
            (true, true) => None,
            ));
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            );
            .collect()
            .map(|a| Arg {
            // 'f (var 0)' under one binder becomes 'λ {x} x. f (var 2) {var 1} (var 0)'
            // (a call that stops before 'from' is left as it is)
            // (λ y. y 1) substituted for var 0 in  (var 0) (var 1), context of one outer var:
            // a clause's telescope entry i sees i earlier entries; its patterns and body see all n
            // a full call, and a call of another function, are left as they are; a short call
            // b[1] is the binder's arg-info; visibility is recoverable from the patterns
            // body = Var(0,[Var 1]) with σ = [λ y. Var 0 [Var 1]]  →  (λy. y (outer)) (outer')…
            // f takes: visible, hidden, visible
            // ill-typed application (of a Π, a sort, a literal): keep it visible as unknown
            // inside an argument is found
            // var 1 of body drops to var 0; the λ applied to it β-reduces to  (var 0) (var 0)
            _ => Term::Unknown,
            Arg {
            Arg {
            arg_info(&b[1])?;
            args.iter()
            args.iter().any(|a| a.value.mentions(k))
            assert_eq!(
            assert_eq!(eta_expand_calls(&full, &f, 1, &infos), full);
            assert_eq!(eta_expand_calls(&short, &f, 1, &infos), want);
            assert_eq!(eta_expand_calls(&short, &f, 2, &infos), short);
            body: c.body.as_ref().map(|b| Rc::new(f(b, n))),
            defn: Defn::Error,
            fixity: Fixity {
            idx: *i,
            if a.len() != 2 {
            if x >= cutoff {
            let a = list(s, "arg")?;
            let a = list(s, "arg")?;
            let b = list(s, "b")?;
            let body = Term::Var(0, vec![vis(v(1))]);
            let f = QName {
            let fields = rest[1..]
            let full = Term::Def(
            let g = QName {
            let hidden = ArgInfo {
            let infos = [vis(v(0)).info, hidden, vis(v(0)).info];
            let lam = Rc::new(Term::Lam(
            let other = Term::Def(g.clone(), vec![vis(Rc::new(short.clone()))]);
            let pats = arg_patterns(list(&rest[1], "pats")?)?;
            let r = subst(&body, 0, &[lam]);
            let rest = &s.as_list().unwrap()[1..];
            let rest = &s.as_list().unwrap()[1..];
            let rest = &s.as_list().unwrap()[1..];
            let rest = &s.as_list().unwrap()[1..];
            let short = Term::Def(f.clone(), vec![vis(v(0))]);
            let t = s.tag().ok_or_else(|| bad("a clause", s))?;
            let tel = telescope(list(&rest[0], "tel")?)?;
            let v = arg_info(&Sexp::Atom(format!("{}rw", atom(&rest[0])?)))?.visibility;
            let want = Term::Lam(
            match p {
            match r {
            match t {
            module_hash: *m,
            name,
            None => return Err(bad("(principal K)", p)),
            Ok(Arg {
            Ok(Arg {
            Ok(Binder {
            Ok(Defn::Data {
            Ok(Defn::DataCons {
            Ok(Defn::Record {
            pats: c
            principal: Principal::NotSaid,
            Rc::new(term(&rest[3])?),
            Rc::new(Term::Var(x, vec![]))
            return head.clone();
            s,
            Some("-") => Principal::None,
            Some("?") => Principal::Unknown,
            Some(k) => Principal::At(k.parse().map_err(|_| bad("(principal K)", p))?),
            string(&rest[1])?,
            tel: c
            Term::Con(_, args) | Term::Def(_, args) | Term::Meta(_, args) => args_mention(args, k),
            Term::Con(c, a) => Term::Con(c.clone(), [a.as_slice(), args].concat()),
            Term::Con(c, args) => Term::Con(c.clone(), go_args(args)),
            Term::Con(c, args) => Term::Con(c.clone(), go_args(args)),
            Term::Con(c, args) => {
            Term::Def(c, args) => Term::Def(c.clone(), go_args(args)),
            Term::Def(c, args) => {
            Term::Def(c, args) if c == f && (from..infos.len()).contains(&args.len()) => {
            Term::Def(f, a) => Term::Def(f.clone(), [a.as_slice(), args].concat()),
            Term::Def(f, args) => Term::Def(f.clone(), go_args(args)),
            Term::Lam(_, _, b) => b.mentions(k + 1),
            Term::Lam(_, _, body) => {
            Term::Lam(v, string(&rest[1])?, Rc::new(term(&rest[2])?))
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(go(b))),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(shift(b, by, cutoff + 1))),
            Term::Lam(v, x, b) => Term::Lam(*v, x.clone(), Rc::new(subst(b, depth + 1, sigma))),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::Lit(l) => Term::Lit(l.clone()),
            Term::Meta(m, a) => Term::Meta(m.clone(), [a.as_slice(), args].concat()),
            Term::Meta(m, args) => Term::Meta(m.clone(), go_args(args)),
            Term::Meta(m, args) => Term::Meta(m.clone(), go_args(args)),
            Term::Meta(m, args) => {
            Term::PatLam(cs, a) => Term::PatLam(cs.clone(), [a.as_slice(), args].concat()),
            Term::PatLam(cs, args) => Term::PatLam(
            Term::PatLam(cs, args) => Term::PatLam(
            Term::PatLam(cs, args) => Term::PatLam(
            Term::PatLam(cs, args) => {
            Term::Pi(a, _, b) => a.value.mentions(k) || b.mentions(k + 1),
            Term::Pi(a, x, b) => Term::Pi(
            Term::Pi(a, x, b) => Term::Pi(
            Term::Pi(a, x, b) => Term::Pi(
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => false,
            Term::Sort(_) | Term::Lit(_) | Term::Unknown => t.clone(),
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Sort(s) => Term::Sort(s.clone()),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(shift(l, by, cutoff)))),
            Term::Sort(Sort::Prop(l)) => Term::Sort(Sort::Prop(Rc::new(subst(l, depth, sigma)))),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(shift(l, by, cutoff)))),
            Term::Sort(Sort::Set(l)) => Term::Sort(Sort::Set(Rc::new(subst(l, depth, sigma)))),
            Term::Sort(Sort::Set(t) | Sort::Prop(t)) => t.mentions(k),
            Term::Unknown => Term::Unknown,
            Term::Unknown => Term::Unknown,
            Term::Var(x, a) => Term::Var(*x, [a.as_slice(), args].concat()),
            Term::Var(x, args) => *x == k || args_mention(args, k),
            Term::Var(x, args) => Term::Var(
            Term::Var(x, args) => Term::Var(*x, go_args(args)),
            Term::Var(x, args) => {
            text: t.as_str().into(),
            ty: Rc::new(Term::Unknown),
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            })
            },
            },
            };
            };
            };
        "char" => Literal::Char(atom(x).map(str::to_string).or_else(|_| string(x))?),
        "con" => Term::Con(qname(&rest[0])?, args(&rest[1..])?),
        "def" => Term::Def(qname(&rest[0])?, args(&rest[1..])?),
        "float" => Literal::Float(string(x)?),
        "inf" => Sort::Inf(num(x)?),
        "lam" => {
        "left" => Assoc::Left,
        "lit" => Term::Lit(literal(&rest[0])?),
        "lmeta" => Literal::Meta(string(x)?),
        "meta" => Term::Meta(string(&rest[0])?, args(&rest[1..])?),
        "nat" => Literal::Nat(num(x)?),
        "non" => Assoc::Non,
        "pabsurd" => Pattern::Absurd(num(&rest[0])? as usize),
        "pcon" => Pattern::Con(qname(&rest[0])?, arg_patterns(&rest[1..])?),
        "pdot" => Pattern::Dot(Rc::new(term(&rest[0])?)),
        "pi" => Term::Pi(
        "plam" => Term::PatLam(clauses(list(&rest[0], "clauses")?)?, args(&rest[1..])?),
        "plit" => Pattern::Lit(literal(&rest[0])?),
        "plit" => Sort::PropLit(num(x)?),
        "pproj" => Pattern::Proj(qname(&rest[0])?),
        "prop" => Sort::Prop(Rc::new(term(x)?)),
        "pvar" => Pattern::Var(num(&rest[0])? as usize),
        "qname" => Literal::Name(qname(x)?),
        "right" => Assoc::Right,
        "set" => Sort::Set(Rc::new(term(x)?)),
        "slit" => Sort::Lit(num(x)?),
        "sort" => Term::Sort(sort(&rest[0])?),
        "string" => Literal::String(string(x)?),
        "unknown" => Term::Unknown,
        "var" => Term::Var(num(&rest[0])? as usize, args(&rest[1..])?),
        "w64" => Literal::Word64(num(x)?),
        #[test]
        #[test]
        'h' => Visibility::Hidden,
        'i' => Visibility::Instance,
        'v' => Visibility::Visible,
        (&*self.text, self.idx, self.module_hash).cmp(&(&*o.text, o.idx, o.module_hash))
        ));
        ),
        .and_then(Sexp::as_atom)
        .and_then(Sexp::as_atom)
        .and_then(Sexp::as_atom)
        .and_then(Sexp::as_atom)
        .collect()
        .collect()
        .collect()
        .collect()
        .first()
        .first()
        .first()
        .first()
        .iter()
        .iter()
        .iter()
        .iter()
        .map(|s| {
        .map(|s| {
        .map(|s| {
        .map(|s| {
        .ok_or_else(|| bad("a literal", s))?;
        .ok_or_else(|| bad("a pattern", s))?;
        .ok_or_else(|| bad("a sort", s))?;
        .ok_or_else(|| bad("a term", s))?;
        _ => Err(bad("a [name]", s)),
        _ => Err(bad("a definition", s)),
        _ => Err(bad("a string", s)),
        _ => Err(bad(&format!("({tag} ...)"), s)),
        _ => return Err(bad("a literal tag", s)),
        _ => return Err(bad("a pattern tag", s)),
        _ => return Err(bad("a sort tag", s)),
        _ => return Err(bad("a term tag", s)),
        _ => return Err(bad("an associativity", s)),
        _ => return Err(bad("visibility", s)),
        args.iter()
        Clause {
        con: QName,
        cons: Vec<QName>,
        data: QName,
        defn: defn(&e[2])?,
        erased: bool,
        f.write_str(&self.text)
        fields: Vec<Arg<QName>>,
        fixity: fixity(&e[3])?,
        fn a_short_call_is_eta_expanded_and_a_full_one_is_left_alone() {
        fn args_mention(args: &[Arg<Rc<Term>>], k: usize) -> bool {
        fn map_pat(p: &Pattern, n: usize, f: &mut dyn FnMut(&Term, usize) -> Term) -> Pattern {
        fn substitution_beta_reduces_and_shifts() {
        fn v(x: usize) -> Rc<Term> {
        fn var(x: usize, by: isize, cutoff: usize) -> usize {
        fn vis(t: Rc<Term>) -> Arg<Rc<Term>> {
        if args.is_empty() {
        let go = |t: &Term| eta_expand_calls(t, f, from, infos);
        let go_args = |args: &[Arg<Rc<Term>>]| -> Vec<Arg<Rc<Term>>> {
        let go_args = |args: &[Arg<Rc<Term>>]| map_args(args, &mut |a| go(a));
        let n = c.tel.len();
        let n = sigma.len();
        let p = self.pats.len();
        match (self.relevant, self.omega) {
        match head {
        match self {
        match t {
        match t {
        match t {
        name,
        None => Principal::NotSaid,
        None => shown,
        omega: q == 'w',
        other => return Err(bad("a precedence", other)),
        pars: usize,
        principal,
        relevant: r == 'r',
        return Err(bad(
        return Err(bad("arg info (three letters)", s));
        return Ok(Entry {
        return Ok(Sort::Unknown);
        return Ok(Sort::Unknown);
        self.idx == o.idx && self.module_hash == o.module_hash
        self.idx.hash(h);
        self.module_hash.hash(h);
        self.tel.len() == p
        Sexp::Atom(a) if a == "unrelated" => None,
        Sexp::Name(t, i, m) => Ok(QName {
        Sexp::Str(x) => Ok(x.clone()),
        Sexp::Str(x) => Some(x.parse::<f64>().map_err(|_| bad("a precedence", s))?),
        Some("axiom") => Ok(Defn::Axiom),
        Some("data") => {
        Some("data-cons") => {
        Some("error") => Ok(Defn::Error),
        Some("function") => Ok(Defn::Function(clauses(&s.as_list().unwrap()[1..])?)),
        Some("prim") => Ok(Defn::Prim),
        Some("record") => {
        Some((at, _)) => format!("{}...", &shown[..at]),
        Some(items) if items.first().and_then(Sexp::as_atom) == Some(tag) => Ok(&items[1..]),
        Some(p) => match list(p, "principal")?.first().and_then(Sexp::as_atom) {
        Some(self.cmp(o))
        subst(body, 0, std::slice::from_ref(arg))
        ty: Rc::new(term(&ty[0])?),
        use super::*;
        visibility,
        write!(f, "dump decode error: {}", self.0)
        || e.get(1).and_then(Sexp::tag) == Some("error")
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }),
        });
        },
        };
    #[allow(dead_code)]
    #[cfg(test)]
    // cut at a character boundary: names and strings in a dump are full of non-ASCII
    /// 'infos' has an entry for each argument a full call of 'f' passes. Returns 't' with each
    /// 'λ x̄. f ā x̄', each new binder visible or hidden as its entry says (the same by η).
    /// A clause with 'f(term, binders-in-scope-above-the-clause's-context)' applied to every
    /// A constructor, with the data type (or record) it belongs to.
    /// Add 'by' to every variable >= cutoff.
    /// Agda would not elaborate the function's bare name
    /// Apply a term to arguments, β-reducing when the head is a λ.
    /// call that passes at least 'from' of them, and not all, completed: 'f ā' becomes
    /// counted from 0 among the binders of the function's type
    /// do. antt has neither mark: what has one is printed as a hole (README, "Translation rules").
    /// Does de Bruijn variable 'k' (counted from the innermost binder) occur free?
    /// getType/getDefinition failed inside Agda (reported, not fatal).
    /// Instantiate the outermost binder of 'body' (a λ or Π body) with 'arg'.
    /// local binders, so they are shifted up by depth), variables above that range drop by
    /// None = Agda's 'unrelated' (no declared precedence).
    /// None for an absurd clause.
    /// quantity-ω (true) or quantity-0 (false)
    /// Substitute: variables depth..depth+σ.len() become σ[i] (terms living OUTSIDE the 'depth'
    /// term inside it: telescope entry i under i binders, dot patterns and the body under n.
    /// the dump is older than this record
    /// variables, in order.
    /// What Agda's mark on a binder or a field says, if it has one, and what leaving it out would
    /// Whether the clause binds exactly the first binders of its function's type, by plain
    /// σ.len(), variables below depth are untouched.
    Absurd(usize),
    At(usize),
    atom(s)?.parse().map_err(|_| bad("a number", s))
    Axiom,
    Char(String),
    Con(QName, Vec<Arg<Pattern>>),
    Con(QName, Vec<Arg<Rc<Term>>>),
    Data {
    DataCons {
    DecodeError(format!("expected {what}, found {shown}"))
    Def(QName, Vec<Arg<Rc<Term>>>),
    Dot(Rc<Term>),
    Error,
    Float(String),
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
    fn eq(&self, o: &Self) -> bool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
    fn map_args(args: &[Arg<Rc<Term>>], f: &mut impl FnMut(&Term) -> Term) -> Vec<Arg<Rc<Term>>> {
    fn map_clause(c: &Clause, f: &mut dyn FnMut(&Term, usize) -> Term) -> Clause {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
    Function(Vec<Clause>),
    Hidden,
    if e.len() != 4 && e.len() != 5 {
    if e.len() == 2 && e[1].as_atom() == Some("(error)")
    if items.len() == 1 && items[0].as_atom() == Some("sunknown") {
    if s.as_atom() == Some("(sunknown)") {
    Inf(u64),
    Instance,
    items
    items
    items
    items
    Lam(Visibility, String, Rc<Term>),
    Left,
    let (Some(v), Some(r), Some(q), None) = (cs.next(), cs.next(), cs.next(), cs.next()) else {
    let a = atom(s)?;
    let assoc = match atom(&f[0])? {
    let e = list(s, "entry")?;
    let f = list(s, "fixity")?;
    let items = s.as_list().ok_or_else(|| bad("a literal", s))?;
    let items = s.as_list().ok_or_else(|| bad("a pattern", s))?;
    let items = s.as_list().ok_or_else(|| bad("a sort", s))?;
    let items = s.as_list().ok_or_else(|| bad("a term", s))?;
    let mut cs = a.chars();
    let name = qname(&e[0])?;
    let prec = match &f[1] {
    let principal = match e.get(4) {
    let rest = &items[1..];
    let rest = &items[1..];
    let shown = format!("{s:?}");
    let shown = match shown.char_indices().nth(200) {
    let tag = items
    let tag = items
    let tag = items
    let tag = items
    let ty = list(&e[1], "type")?;
    let visibility = match v {
    let x = items.get(1).ok_or_else(|| bad("a literal payload", s))?;
    let x = items.get(1).ok_or_else(|| bad("a sort payload", s))?;
    Lit(Literal),
    Lit(Literal),
    Lit(u64),
    match s {
    match s {
    match s.as_list() {
    match s.tag() {
    Meta(String),
    Meta(String, Vec<Arg<Rc<Term>>>),
    mod tests {
    Name(QName),
    Nat(u64),
    Non,
    None,
    NotSaid,
    Ok(ArgInfo {
    Ok(Entry {
    Ok(Fixity { assoc, prec })
    Ok(match tag {
    Ok(match tag {
    Ok(match tag {
    Ok(match tag {
    PatLam(Vec<Clause>, Vec<Arg<Rc<Term>>>),
    Pi(Arg<Rc<Term>>, String, Rc<Term>),
    Prim,
    Proj(QName),
    Prop(Rc<Term>),
    PropLit(u64),
    pub assoc: Assoc,
    pub body: Option<Rc<Term>>,
    pub defn: Defn,
    pub fixity: Fixity,
    pub fn apply(head: &Term, args: &[Arg<Rc<Term>>]) -> Term {
    pub fn binds_leading_binders(&self) -> bool {
    pub fn eta_expand_calls(t: &Term, f: &QName, from: usize, infos: &[ArgInfo]) -> Term {
    pub fn inst(body: &Term, arg: &Rc<Term>) -> Term {
    pub fn mark(&self) -> Option<&'static str> {
    pub fn mentions(&self, k: usize) -> bool {
    pub fn shift(t: &Term, by: isize, cutoff: usize) -> Term {
    pub fn subst(t: &Term, depth: usize, sigma: &[Rc<Term>]) -> Term {
    pub idx: u64,
    pub info: ArgInfo,
    pub module_hash: u64,
    pub name: QName,
    pub name: String,
    pub omega: bool,
    pub pats: Vec<Arg<Pattern>>,
    pub prec: Option<f64>,
    pub principal: Principal,
    pub relevant: bool,
    pub tel: Vec<Binder>,
    pub text: Rc<str>,
    pub ty: Rc<Term>,
    pub ty: Rc<Term>,
    pub value: T,
    pub visibility: Visibility,
    Record {
    Right,
    s.as_atom().ok_or_else(|| bad("an atom", s))
    Set(Rc<Term>),
    Sort(Sort),
    String(String),
    Unknown,
    Unknown,
    Unknown,
    use super::*;
    Var(usize),
    Var(usize, Vec<Arg<Rc<Term>>>),
    Visible,
    Word64(u64),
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
    })
    })
    })
    })
    })
    })
    },
    },
    },
    };
    };
    };
    };
    };
    };
#[allow(dead_code)]
#[allow(dead_code)]
#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Debug)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Agda's reflected syntax as the dump delivers it (Agda.Builtin.Reflection's Term, Pattern,
//! Clause, Definition, restricted to what agda/Agda2Antt.agda renders), and its decoding
//! from S-expressions.
/// 'Defn::Error' and an 'Unknown' type.
/// (index, module hash); 'text' is what primShowQName printed.
/// A qualified Agda name with its internal identity. Equality and hashing are by identity
/// de Bruijn machinery: shifting and simultaneous substitution with β-reduction of the redexes
/// Decode one '(entry ...)' record. An '(entry [name] (error))' record decodes to an entry with
/// Decoded faithfully; most literal kinds are reported, not translated.
/// Decoded faithfully; the emitter reads some variants only through Debug (in hole texts).
/// Dumped for a future infix printer; applications are printed prefix today.
/// substitution creates (Agda keeps internal syntax β-normal and so must we: antt refuses an
/// unannotated λ in function position).
/// Which argument of a function Agda treats it as a projection of (Agda2Antt.agda 'rprincipal').
fn arg_info(s: &Sexp) -> R<ArgInfo> {
fn arg_patterns(items: &[Sexp]) -> R<Vec<Arg<Pattern>>> {
fn args(items: &[Sexp]) -> R<Vec<Arg<Rc<Term>>>> {
fn atom(s: &Sexp) -> R<&str> {
fn bad(what: &str, s: &Sexp) -> DecodeError {
fn clauses(items: &[Sexp]) -> R<Vec<Clause>> {
fn defn(s: &Sexp) -> R<Defn> {
fn fixity(s: &Sexp) -> R<Fixity> {
fn list<'a>(s: &'a Sexp, tag: &str) -> R<&'a [Sexp]> {
fn literal(s: &Sexp) -> R<Literal> {
fn num(s: &Sexp) -> R<u64> {
fn pattern(s: &Sexp) -> R<Pattern> {
fn sort(s: &Sexp) -> R<Sort> {
fn string(s: &Sexp) -> R<String> {
fn telescope(items: &[Sexp]) -> R<Vec<Binder>> {
impl ArgInfo {
impl Clause {
impl Eq for QName {}
impl fmt::Display for DecodeError {
impl fmt::Display for QName {
impl Ord for QName {
impl PartialEq for QName {
impl PartialOrd for QName {
impl std::error::Error for DecodeError {}
impl std::hash::Hash for QName {
impl Term {
pub enum Assoc {
pub enum Defn {
pub enum Literal {
pub enum Pattern {
pub enum Principal {
pub enum Sort {
pub enum Term {
pub enum Visibility {
pub fn entry(s: &Sexp) -> R<Entry> {
pub fn term(s: &Sexp) -> R<Term> {
pub mod db {
pub struct Arg<T> {
pub struct ArgInfo {
pub struct Binder {
pub struct Clause {
pub struct DecodeError(pub String);
pub struct Entry {
pub struct Fixity {
pub struct QName {
pub(crate) fn qname(s: &Sexp) -> R<QName> {
type R<T> = Result<T, DecodeError>;
use crate::sexp::Sexp;
use std::fmt;
use std::rc::Rc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
