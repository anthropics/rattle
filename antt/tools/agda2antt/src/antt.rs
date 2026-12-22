

































                            EArg::Ex(e) => EArg::Ex(e.subst_dim(k, d)?),
                            EArg::Imp(n, e) => EArg::Imp(n.clone(), e.subst_dim(k, d)?),
                            other => other.clone(),
                        "{} → ",
                        Box::new(Lvl::Plus(Box::new(Lvl::Var("ℓ'".into())), 1)),
                        Box::new(Lvl::Var("ℓ".into())),
                        braced(&format!("{} : {}", b.names.join(" "), print(&b.ty, BINDER)))
                        EArg::Ex(e) | EArg::Imp(_, e) => e.mentions(n),
                        EArg::Lvls(_) => false,
                        EArg::Proj(_) => false,
                        implicit: p.implicit,
                        let _ = write!(s, ".{f}");
                        let parts: Vec<String> = ls.iter().map(lvl).collect();
                        names: p.names.clone(),
                        None
                        p.ty.clone()
                        p.ty.subst_dim(k, d)?
                        return None;
                        return None;
                        s,
                        s.push_str(&braced(&format!("{n} = {}", print(x, BINDER))));
                        s.push_str(&braced(&parts.join(", ")));
                        shadowed = true;
                        shadowed = true;
                        Some((c, x.clone(), e.clone()))
                        Some((c, x.clone(), e.subst_dim(k, d)?))
                        Some(match a {
                        t.clone()
                        t.subst_dim(k, d)?
                        ty,
                        })
                    && (p == "0" || p == "1") =>
                    && fs.iter().any(|(f, _)| f == p) =>
                    && let Some(EArg::Proj(p)) = args.first()
                    (**a).clone()
                    (**a).clone()
                    (**b).clone()
                    (**b).clone()
                    ),
                    );
                    .any(|(x, t)| binder_names(x).any(|w| w == n) || t.mentions(n))
                    .any(|LamB::Plain(x)| binder_names(x).any(&captures))
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == k))
                    .any(|LamB::Plain(x)| binder_names(x).any(|t| t == n))
                    .collect::<Option<Vec<_>>>()?,
                    .collect::<Option<Vec<_>>>()?,
                    .collect::<Option<Vec<_>>>()?,
                    .iter()
                    .iter()
                    .map(|(f, e)| Some((f.clone(), e.subst_dim(k, d)?)))
                    .map(|a| {
                    .map(|e| e.subst_dim(k, d))
                    // always by name with '=': a bare {x} at a call site is a level list
                    _ => s.push(' '),
                    a.subst_dim(k, d)?
                    a.subst_dim(k, d)?
                    b.subst_dim(k, d)?
                    b.subst_dim(k, d)?
                    Box::new(a2),
                    Box::new(a2),
                    Box::new(cap.subst_dim(k, d)?),
                    Box::new(e.subst_dim(k, d)?),
                    dim(r),
                    dim(r),
                    dim(s),
                    dim(s),
                    EArg::Ex(x) => s.push_str(&print(x, ATOM)),
                    EArg::Imp(n, x) => {
                    EArg::Lvls(ls) => {
                    EArg::Proj(_) => s = format!("({s})"),
                    EArg::Proj(_) if takes_a_dot => {}
                    EArg::Proj(f) => {
                    Ex::Ext(ds.clone(), Box::new(a.subst_dim(k, d)?), faces(fs)?)
                    Ex::Lam(bs.clone(), Box::new(b.subst_dim(k, d)?))
                    if !shadowed && captures(x) {
                    if !shadowed && p.names.iter().any(|x| captures(x)) {
                    if p.names.iter().any(|x| x == k) {
                    if x == k {
                    if x == k {
                    LamB::Plain(x) => x.clone(),
                    let _ = write!(
                    let _ = write!(s, "({x} : {}) × ", print(t, BINDER));
                    let _ = write!(s, "({} : {}) → ", b.names.join(" "), print(&b.ty, BINDER));
                    let _ = write!(s, "{} × ", print(t, APP));
                    let _ = write!(s, "{} → ", print(&b.ty, APP));
                    let t = if shadowed {
                    let ty = if shadowed {
                    Lvl::Max(
                    Lvl::Var("ℓ".into()),
                    out.push((x.clone(), t));
                    out.push(PiB {
                    p.names.iter().any(|x| binder_names(x).any(|t| t == n)) || p.ty.mentions(n)
                    return None;
                    return None;
                    return None;
                    return None;
                    self.clone()
                    self.clone()
                    tubes(ts)?,
                    x.clone(),
                    x.clone(),
                    xs.pop().unwrap()
                    xs.swap_remove(0)
                    || args.iter().any(|a| match a {
                    || b.mentions(n)
                    || b.mentions(n)
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if captures(x) {
                    } else {
                    } else {
                    } else {
                    })
                    })
                    });
                    };
                    };
                "({} : 𝕀) → {} {}",
                "coe {} {} ({i}. {}) {}",
                "hcom {} {} {} {}",
                "V {} {} {} {}",
                (i_is(Dim::One), Ex::name("b")),
                (i_is(Dim::Zero), Ex::name("a")),
                )
                )
                .any(|t| t == n || t.split('.').next_back() == Some(n))
                .any(|t| t == n)
                .collect()
                .collect()
                .collect();
                .collect();
                .filter(|(c, _)| !c.is_bot())
                .filter(|(c, _, _)| !c.is_bot())
                .iter()
                .iter()
                .map(|(c, e)| (cof_subst(c, &dim), e))
                .map(|(c, e)| Some((c, e.subst_dim(k, d)?)))
                .map(|(c, x, e)| (cof_subst(c, &dim), x, e))
                .map(|(c, x, e)| {
                .map(|(f, x)| format!("{f} = {}", print(x, BINDER)))
                .map(|b| match b {
                .split(|ch: char| " ()=∧∨".contains(ch))
                // (always behind a bracket: whether a bare name begins a path is not known here)
                ]),
                a.extend(args);
                args.iter()
                Box::new(a.subst_dim(k, d)?),
                Box::new(a.subst_dim(k, d)?),
                Box::new(a.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
                Box::new(b.subst_dim(k, d)?),
                Box::new(e.subst_dim(k, d)?),
                Box::new(h.subst_dim(k, d)?),
                bs.append(&mut inner);
                bs.append(&mut inner);
                bs.iter()
                bs.iter()
                bs.iter().any(|p| {
                Cof::And(a, b) => Cof::and(cof_subst(a, f), cof_subst(b, f)),
                Cof::Eq(a, b) => Cof::Eq(f(a), f(b)),
                Cof::Or(a, b) => Cof::or(cof_subst(a, f), cof_subst(b, f)),
                dim(r) || dim(s) || k == n || a.mentions(n) || cap.mentions(n) || tubes(ts)
                dim(r),
                dim(r),
                dim(r),
                dim(r),
                dim(r),
                dim(r),
                dim(s_),
                dim(s_),
                dims.join(" "),
                EArg::Imp("A".into(), Ex::name("A")),
                EArg::Imp("B".into(), Ex::Type(Lvl::Lit(0))),
                EArg::Lvls(vec![
                EArg::Proj("0".into()),
                Ex::App(h, a)
                Ex::app(picked, args[1..].to_vec())
                Ex::app(picked, args[1..].to_vec())
                Ex::apply(Ex::name("g"), [Ex::name("x")]),
                Ex::Coe(
                Ex::Com(
                Ex::Hcom(dim(r), dim(s), Box::new(cap.subst_dim(k, d)?), tubes(ts)?)
                Ex::Lam(bs, b)
                Ex::lam(vec![LamB::Plain("i".into())], Ex::name("i")),
                Ex::Pi(bs, b)
                Ex::Pi(out, Box::new(b))
                Ex::Sg(out, Box::new(b))
                faces(sys)
                for (x, t) in bs {
                for p in bs {
                fs.iter()
                h.mentions(n)
                if b.names.is_empty() {
                if bs
                if ds.iter().any(|x| x == k) {
                if let Some(EArg::Proj(p)) = args.first()
                if parent == 1 { format!("({s})") } else { s }
                if parent == 2 { format!("({s})") } else { s }
                if x == "_" {
                if xs.len() == 2
                implicit: false,
                let a2 = if x == k {
                let a2 = if x == k {
                let b = if shadowed {
                let b = if shadowed {
                let mut bs = binders;
                let mut bs = binders;
                let mut out = Vec::new();
                let mut out = Vec::new();
                let mut shadowed = false;
                let mut shadowed = false;
                let picked = fs.into_iter().find(|(f, _)| f == p).unwrap().1;
                let picked = if p == "0" {
                let s = format!("{} ∧ {}", go(a, 2), go(b, 2));
                let s = format!("{} ∨ {}", go(a, 1), go(b, 1));
                match a {
                match a {
                names: vec![],
                print(a, APP),
                print(a, ATOM),
                print(a, BINDER),
                print(b, ATOM),
                print(cap, ATOM),
                print(eq, ATOM)
                print(x, ATOM)
                takes_a_dot = matches!(a, EArg::Proj(_));
                tube(Cof::and(i_is(Dim::One), j_is_0.clone())),
                tube(Cof::or(i_is(Dim::One), j_is_0)),
                tube(i_is(Dim::One)),
                tubes(sys)
                ty: Ex::pi(vec![], Ex::name("A")),
                xs.iter()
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
                } else if b.implicit {
                } else if bs
                } else if captures(x) {
                } else if captures(x) {
                } else if ds.iter().any(|x| captures(x)) {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                } else {
                })
                })
                }) || b.mentions(n)
                };
                };
                };
                };
                };
            "(record { f = a ; g = c }).h"
            "c"
            "com {} {} ({i}. {}) {} {}",
            "hcom 0 1 ([ 0 = 0 ↦ a ]) [ 0 = 1 ∨ j = 0 ↦ z. a ]"
            ("f".into(), Ex::name("a")),
            ("g".into(), Ex::name("c")),
            )
            )
            )
            )
            ),
            ),
            ),
            ),
            ),
            ),
            // a binder-level or application head needs parentheses; ATOM handles both
            // a hole in head position cannot be inferred; the whole application is the hole
            // a projection of a pair or record literal is its component (antt cannot project a
            // bare literal, which has no type of its own; the emitter's Σ's are nested binary,
            // so only .0 / .1 occur on a pair)
            [
            ])),
            ],
            ],
            ],
            b => Ex::Lam(binders, Box::new(b)),
            b => Ex::Pi(binders, Box::new(b)),
            Box::new(Ex::Sys(vec![
            Cof::And(a, b) => a.is_bot() || b.is_bot(),
            Cof::And(a, b) => {
            Cof::Eq(a, b) => format!("{} = {}", dim(a), dim(b)),
            Cof::Eq(a, b) => matches!((a, b), (Dim::Zero, Dim::One) | (Dim::One, Dim::Zero)),
            Cof::Or(a, b) => a.is_bot() && b.is_bot(),
            Cof::Or(a, b) => {
            crate::antt::cof(c)
            dim(r),
            dim(s_),
            Dim::One,
            Dim::Var(v) if v == k => d.clone(),
            Dim::Zero,
            Ex::App(h, args) => Ex::App(
            Ex::App(h, args) => {
            Ex::App(h, mut a) => {
            Ex::Coe(r, s, k, a, e) => dim(r) || dim(s) || k == n || a.mentions(n) || e.mentions(n),
            Ex::Coe(r, s, x, a, e) => {
            Ex::Com(r, s, k, a, cap, ts) => {
            Ex::Com(r, s, x, a, cap, ts) => {
            Ex::Dim(d) => dim(d),
            Ex::Dim(x) => Ex::Dim(dim(x)),
            Ex::Ext(ds, a, fs) => ds.iter().any(|d| d == n) || a.mentions(n) || faces(fs),
            Ex::Ext(ds, a, fs) => {
            Ex::Hcom(r, s, cap, ts) => dim(r) || dim(s) || cap.mentions(n) || tubes(ts),
            Ex::Hcom(r, s, cap, ts) => {
            Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => false,
            Ex::Hole(h) => Ex::Hole(h),
            Ex::Lam(bs, b) => {
            Ex::Lam(bs, b) => {
            Ex::Lam(mut inner, b) => {
            Ex::name("B"),
            Ex::name("f"),
            Ex::name("map"),
            Ex::Name(_) if self.mentions(k) => return None,
            Ex::Name(_) | Ex::Hole(_) | Ex::Under | Ex::Type(_) | Ex::I => self.clone(),
            Ex::Name(s) => text(s),
            Ex::Partial(c, a) => cof(c) || a.mentions(n),
            Ex::Partial(c, a) => Ex::Partial(cof_subst(c, &dim), Box::new(a.subst_dim(k, d)?)),
            Ex::Pi(bs, b) => {
            Ex::Pi(bs, b) => {
            Ex::Pi(mut inner, b) => {
            Ex::Record(fs)
            Ex::Record(fs) => Ex::Record(
            Ex::Record(fs) => fs.iter().any(|(_, e)| e.mentions(n)),
            Ex::Sg(bs, b) => {
            Ex::Sg(bs, b) => {
            Ex::Sub(a, fs) => a.mentions(n) || faces(fs),
            Ex::Sub(a, fs) => Ex::Sub(Box::new(a.subst_dim(k, d)?), faces(fs)?),
            Ex::Sys(fs) => Ex::Sys(faces(fs)?),
            Ex::Sys(fs) => faces(fs),
            Ex::Tuple(mut xs)
            Ex::Tuple(xs) => Ex::Tuple(
            Ex::Tuple(xs) => xs.iter().any(|e| e.mentions(n)),
            Ex::V(r, a, b, e) => dim(r) || a.mentions(n) || b.mentions(n) || e.mentions(n),
            Ex::V(r, a, b, e) => Ex::V(
            Ex::Vin(r, a, b) => Ex::Vin(
            Ex::Vin(r, a, b) | Ex::Vproj(r, a, b) => dim(r) || a.mentions(n) || b.mentions(n),
            Ex::Vproj(r, a, b) => Ex::Vproj(
            for (x, t) in bs {
            for a in args {
            for b in bs {
            format!(
            format!(
            format!(
            format!(
            format!("({})", parts.join(" , "))
            format!("record {{ {} }}", parts.join(" ; "))
            format!("λ {}. {}", names.join(" "), print(body, BINDER))
            fs.iter()
            h => Ex::App(Box::new(h), args),
            let mut s = print(h, ATOM);
            let mut s = String::new();
            let mut s = String::new();
            let mut takes_a_dot = prec_of(h) < ATOM || matches!(**h, Ex::Tuple(_));
            let names: Vec<String> = bs
            let parts: Vec<String> = fs
            let parts: Vec<String> = xs.iter().map(|x| print(x, BINDER)).collect();
            match c {
            other => other.clone(),
            pair.clone(),
            print(a, BINDER),
            print(cap, ATOM),
            return body;
            return body;
            return head;
            s
            s
            s
            s.push_str(&print(body, BINDER));
            s.push_str(&print(last, APP));
            s.split(|c: char| c.is_whitespace() || "()[]{}|↦,;".contains(c))
            show(&at_0),
            show(&Ex::app(rec, vec![EArg::Proj("h".into())])),
            show(&Ex::app(rec.clone(), vec![EArg::Proj("g".into())])),
            ts.iter()
            tubes(sys)
            vec![
            vec![
            vec![EArg::Proj("1".into()), EArg::Ex(Ex::name("x"))],
            vec![PiB {
            {
            {
            |ts: &[(Cof, String, Ex)]| ts.iter().any(|(c, k, e)| cof(c) || k == n || e.mentions(n));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }],
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .filter(|t| !t.is_empty())
        .iter()
        .iter()
        .map(|(c, j, u)| format!("{} ↦ {j}. {}", cof(c), print(u, BINDER)))
        .map(|(c, u)| format!("{} ↦ {}", cof(c), print(u, BINDER)))
        // (a face the substitution makes false is dropped with its body: antt refuses text under a
        // (a Name may carry packed text, "(elim x [ … ])", and a variable kept as a Dim is spelled as
        // a field the literal lacks, or a one-element tuple (the subtype parenthesization), stay
        // a system standing as an argument is parenthesized: 'f [ φ ↦ u ]' would read as the
        // cofibration that cannot hold, docs/kernel/cubical.md "Dead positions")
        // cubical subtype 'f [ φ ↦ u ]' of the type 'f'
        // parent: 0 = top, 1 = inside or, 2 = inside and
        // text too, "(r).fst": scan the tokens)
        ]);
        _ => format!("({})", lvl(l)),
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(show(&e), "(map {ℓ, ℓ ⊔ (ℓ' + 1)} {A = A} {B = Type 0}).0");
        assert_eq!(show(&e), "b x");
        assert_eq!(show(&Ex::app(one, vec![EArg::Proj("0".into())])), "(a).0");
        assert_eq!(show(&Ex::app(pair, vec![EArg::Proj("0".into())])), "a");
        assert_eq!(show(&f), "f (g x) (λ i. i)");
        assert_eq!(show(&pi), "A → B");
        Cof::And(Box::new(a), Box::new(b))
        Cof::Eq(Dim::Zero, Dim::One)
        Cof::Eq(Dim::Zero, Dim::Zero)
        Cof::Or(Box::new(a), Box::new(b))
        Dim::One => "1".into(),
        Dim::Var(v) => v.clone(),
        Dim::Zero => "0".into(),
        Ex::App(..)
        Ex::App(_, args) if matches!(args.last(), Some(EArg::Proj(_))) => ATOM,
        Ex::App(h, args) => {
        Ex::app(head, args.into_iter().map(EArg::Ex).collect())
        Ex::Coe(r, s_, i, a, x) => {
        Ex::Com(r, s_, i, a, cap, sys) => format!(
        Ex::Dim(d) => dim(d),
        Ex::Hcom(r, s_, cap, sys) => {
        Ex::Hole(_) => "?".into(),
        Ex::I => "𝕀".into(),
        Ex::Lam(..) | Ex::Pi(..) | Ex::Sg(..) | Ext(..) | Ex::Partial(..) => BINDER,
        Ex::Lam(bs, body) => {
        Ex::Name(_)
        Ex::Name(n) => n.clone(),
        Ex::Name(s.into())
        Ex::Partial(c, a) => format!("[ {} ] → {}", cof(c), print(a, BINDER)),
        Ex::Pi(bs, body) => {
        Ex::Record(fs) => {
        Ex::Sg(bs, last) => {
        Ex::Sub(a, sys) => format!("{} {}", print(a, ATOM), faces(sys)),
        Ex::Sys(sys) => faces(sys),
        Ex::Tuple(xs) => {
        Ex::Type(l) => format!("Type {}", lvl_atom(l)),
        Ex::Under => "_".into(),
        Ex::V(r, a, b, eq) => {
        Ex::Vin(r, a, b) => format!("vin {} {} {}", dim(r), print(a, ATOM), print(b, ATOM)),
        Ex::Vproj(r, v, eq) => format!("vproj {} {} {}", dim(r), print(v, ATOM), print(eq, ATOM)),
        Ext(dims, a, sys) => {
        fn cof_subst(c: &Cof, f: &dyn Fn(&Dim) -> Dim) -> Cof {
        format!("({s})")
        format!("{{ {inner}}}")
        format!("{{{inner}}}")
        if args.is_empty() {
        if binders.is_empty() {
        if binders.is_empty() {
        let at_0 = e.subst_dim("i", &Dim::Zero).expect("nothing is captured");
        let captures = |x: &str| matches!(d, Dim::Var(v) if v == x);
        let cof = |c: &Cof| {
        let dim = |d: &Dim| matches!(d, Dim::Var(v) if text(v));
        let dim = |x: &Dim| match x {
        let e = Ex::app(
        let e = Ex::app(
        let e = Ex::Hcom(
        let f = Ex::apply(
        let faces = |fs: &[(Cof, Ex)]| -> Option<Vec<(Cof, Ex)>> {
        let faces = |fs: &[(Cof, Ex)]| fs.iter().any(|(c, e)| cof(c) || e.mentions(n));
        let i_is = |d: Dim| Cof::Eq(Dim::Var("i".into()), d);
        let j_is_0 = Cof::Eq(Dim::Var("j".into()), Dim::Zero);
        let one = Ex::Tuple(vec![Ex::name("a")]);
        let pair = Ex::Tuple(vec![Ex::name("a"), Ex::name("b")]);
        let pi = Ex::pi(
        let rec = Ex::Record(vec![
        let text = |s: &str| {
        let tube = |c: Cof| (c, "z".to_string(), Ex::name("a"));
        let tubes =
        let tubes = |ts: &[(Cof, String, Ex)]| -> Option<Vec<(Cof, String, Ex)>> {
        Lvl::Lit(n) => n.to_string(),
        Lvl::Max(a, b) => format!("{} ⊔ {}", lvl_atom(a), lvl_atom(b)),
        Lvl::Plus(l, n) => format!("{} + {n}", lvl_atom(l)),
        Lvl::Var(_) | Lvl::Lit(_) => lvl(l),
        Lvl::Var(v) => v.clone(),
        match body {
        match body {
        match c {
        match head {
        match self {
        match self {
        matches!(self, Cof::Eq(a, b) if a == b)
        return "[ ]".into();
        return "[ ]".into();
        s
        Some(match self {
        | Ex::Coe(..)
        | Ex::Com(..)
        | Ex::Dim(_)
        | Ex::Hcom(..)
        | Ex::Hole(_)
        | Ex::I
        | Ex::Record(_) => ATOM,
        | Ex::Sub(..)
        | Ex::Sys(_)
        | Ex::Tuple(_)
        | Ex::Type(_)
        | Ex::Under
        | Ex::V(..)
        | Ex::Vin(..)
        | Ex::Vproj(..) => APP,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
    #[test]
    #[test]
    #[test]
    #[test]
    /// '(λ k. self) d', which antt would not infer with the λ left in head position. None when
    /// 'k', or a binder inside would capture a variable 'd' (then the caller keeps the
    /// (a : A) × (b : B) × C ; a binder named "_" prints as a bare domain
    /// (i j : I) -> A [ sys ]
    /// .f / .0
    /// [ phi ] -> A
    /// A [ phi -> u | ... ]
    /// application). A binder that rebinds 'k' itself shadows it: nothing below is touched.
    /// disjunction of two.
    /// Does the expression mention the name free (conservatively: a rebinding counts as a
    /// empty = a non-dependent domain 'A ->'
    /// l + n
    /// mention)? Used to see that a line 'λ k. C' is constant.
    /// printed '?'; the text travels in a comment the declaration printer writes
    /// Putting a constant for a dimension drops the faces and tubes it makes false, and no other.
    /// Syntactically a false cofibration: 0 = 1, 1 = 0, a conjunction with such a side, a
    /// Syntactically the true cofibration (as 'top' builds it, or r = r).
    /// the substitution cannot be done safely on this representation: a packed Name mentions
    /// This expression with the dimension variable 'k' replaced by 'd' — the β-reduct of
    /// {l1, l2}
    /// {x = e}
    And(Box<Cof>, Box<Cof>),
    App(Box<Ex>, Vec<EArg>),
    Coe(Dim, Dim, String, Box<Ex>, Box<Ex>),
    Com(Dim, Dim, String, Box<Ex>, Box<Ex>, Vec<(Cof, String, Ex)>),
    Dim(Dim),
    Eq(Dim, Dim),
    Ex(Ex),
    Ext(Vec<String>, Box<Ex>, Vec<(Cof, Ex)>),
    fn a_projection_of_a_literal_is_its_component() {
    fn go(c: &Cof, parent: u8) -> String {
    fn parenthesizes_heads_and_arguments() {
    fn prints_levels_and_implicits() {
    fn substituting_a_dimension_drops_the_faces_it_makes_false() {
    format!("[ {} ]", parts.join(" | "))
    format!("[ {} ]", parts.join(" | "))
    go(c, 0)
    Hcom(Dim, Dim, Box<Ex>, Vec<(Cof, String, Ex)>),
    Hole(String),
    I,
    if inner.starts_with('-') {
    if prec_of(e) < min {
    if sys.is_empty() {
    if sys.is_empty() {
    Imp(String, Ex),
    Lam(Vec<LamB>, Box<Ex>),
    let parts: Vec<String> = sys
    let parts: Vec<String> = sys
    let s = print_raw(e);
    Lit(u64),
    Lvls(Vec<Lvl>),
    match d {
    match e {
    match e {
    match l {
    match l {
    Max(Box<Lvl>, Box<Lvl>),
    Name(String),
    name_runs(binder)
    One,
    Or(Box<Cof>, Box<Cof>),
    Partial(Cof, Box<Ex>),
    Pi(Vec<PiB>, Box<Ex>),
    Plain(String),
    Plus(Box<Lvl>, u64),
    print(e, BINDER)
    Proj(String),
    pub fn and(a: Cof, b: Cof) -> Cof {
    pub fn app(head: Ex, args: Vec<EArg>) -> Ex {
    pub fn apply(head: Ex, args: impl IntoIterator<Item = Ex>) -> Ex {
    pub fn bot() -> Cof {
    pub fn is_bot(&self) -> bool {
    pub fn is_top(&self) -> bool {
    pub fn lam(binders: Vec<LamB>, body: Ex) -> Ex {
    pub fn mentions(&self, n: &str) -> bool {
    pub fn name(s: impl Into<String>) -> Ex {
    pub fn or(a: Cof, b: Cof) -> Cof {
    pub fn pi(binders: Vec<PiB>, body: Ex) -> Ex {
    pub fn subst_dim(&self, k: &str, d: &Dim) -> Option<Ex> {
    pub fn top() -> Cof {
    pub implicit: bool,
    pub names: Vec<String>,
    pub ty: Ex,
    Record(Vec<(String, Ex)>),
    Sg(Vec<(String, Ex)>, Box<Ex>),
    Sub(Box<Ex>, Vec<(Cof, Ex)>),
    Sys(Vec<(Cof, Ex)>),
    text.split(|c: char| c.is_whitespace() || crate::names::DELIMITERS.contains(c))
    Tuple(Vec<Ex>),
    Type(Lvl),
    Under,
    use super::*;
    V(Dim, Box<Ex>, Box<Ex>, Box<Ex>),
    Var(String),
    Var(String),
    Vin(Dim, Box<Ex>, Box<Ex>),
    Vproj(Dim, Box<Ex>, Box<Ex>),
    Zero,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! '◌∙◌ p q'), which is always unambiguous; infix printing from the dumped fixities can come
//! A small abstract syntax for the antt surface text the emitter writes, with a printer that
//! decides parentheses. Applications are printed prefix (operators as their full names, e.g.
//! later.
/// 'inner' between braces: a hidden binder '{x : T}', a named hidden argument or pattern
/// '{x = v}', a level list '{ℓ ℓ'}'. antt reads '{-' as the start of a block comment, and a binder made from an Agda
/// a constructor's name among them: that errs on the safe side.
/// blanks and [`crate::names::DELIMITERS`].
/// Every name the text binds or mentions is a run; so are '=', 'λ', '[' and a field's, a module's
/// goes between the brace and such a name: '{ -≟- : T}'.
/// operator begins with '-' ('_≟_' is written '-≟-', names.rs sanitize_binder), so a space
/// or a label's name, so a caller that takes every run for a name errs on the safe side.
/// pattern's text standing where the name would. Every name run of a pattern counts as bound,
/// Print at a required minimum precedence: wrap in parentheses when the expression binds looser.
/// The name runs of a piece of antt text, cut as antt's lexer cuts them: what stands between
/// The names that a binder's text binds. A binder is one name, or a pattern: a pattern-matching
/// Top-level printing entry: an expression on the right of '=' or ':'.
/// λ whose patterns cannot fail is printed 'λ (a , p). …' or 'λ (mk a {n = b}). …', the
const APP: u8 = 1;
const ATOM: u8 = 2;
const BINDER: u8 = 0;
fn faces(sys: &[(Cof, Ex)]) -> String {
fn lvl_atom(l: &Lvl) -> String {
fn prec_of(e: &Ex) -> u8 {
fn print_raw(e: &Ex) -> String {
fn tubes(sys: &[(Cof, String, Ex)]) -> String {
impl Cof {
impl Ex {
mod tests {
pub enum Cof {
pub enum Dim {
pub enum EArg {
pub enum Ex {
pub enum LamB {
pub enum Lvl {
pub fn binder_names(binder: &str) -> impl Iterator<Item = &str> {
pub fn braced(inner: &str) -> String {
pub fn cof(c: &Cof) -> String {
pub fn dim(d: &Dim) -> String {
pub fn lvl(l: &Lvl) -> String {
pub fn name_runs(text: &str) -> impl Iterator<Item = &str> {
pub fn print(e: &Ex, min: u8) -> String {
pub fn show(e: &Ex) -> String {
pub struct PiB {
use Ex::Ext;
use std::fmt::Write;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
