



























                            "a record type with a label that cannot be written here",
                            *given,
                            break;
                            crate::elab::termmap::shifted(ts, *passed, 0, below as u32),
                            let binder = crate::names::written(&binder);
                            parts.push(format!("{label} as {binder} : {a}"));
                            return Err(why);
                            s,
                            self.named.truncate(depth);
                            self.scope.truncate(depth);
                            ts,
                            why = Some(no);
                        !written.contains(['.', ' ']) && !(self.names.no_value)(&written)
                        "`{path}` is refused here. Bring it in by a `use` line if a module passes it on, and ask again"
                        "a path constructor with fewer arguments than its data type has parameters",
                        "{} = {}",
                        )
                        ));
                        .to_string(),
                        alike_where_read(
                        any = true;
                        break;
                        crate::names::label(&f),
                        Err(no) => {
                        Err(why) => {
                        format!("({} : {dom}) → {}", crate::names::written(&n), cod?),
                        ix.ok_or(short.clone())? as u32
                        let a = self.term(*a, false)?;
                        let x = fresh("x", &self.scope);
                        Ok(a) => a,
                        Ok(a) => {
                        Ok(a) if binder == f => parts.push(format!("{label} : {a}")),
                        s.push(' ');
                        s.push_str(&a);
                        s.push_str(&b.given(a));
                        s.push_str(&format!("({x} : {a}) × "));
                        self.named.push(false);
                        self.scope.push(x);
                        self.term(v, false)?
                        true,
                        why = Some(Declined::Form(
                        }
                        }
                        }
                    "_".into()
                    "`{}`, which this file cannot name: {why}",
                    (
                    (format!("{} → {}", self.domain(a)?, cod?), true)
                    (terms.iter().zip(args)).all(|(passed, given)| {
                    )
                    )))
                    ));
                    ));
                    ),
                    .collect();
                    .copied();
                    .map(|i| self.term(ts.field(fs, i).1, false))
                    .or_else(|| self.names.rows.get(&KernelRef::Field(d)))
                    .or_else(|| self.names.rows.get(&KernelRef::Sealed(d)))
                    _ => false,
                    any = true;
                    at_a_limit: false,
                    binder: Default::default(),
                    blank: crate::elab::Blank::Underscore,
                    blocks: Default::default(),
                    bound_as: Vec::new(),
                    by_lines: Vec::new(),
                    crate::names::written(&n).into_owned()
                    Declined::Name("a variable that is not in scope at the blank".into()),
                    doubtful: Default::default(),
                    false => (format!("record {{ {} }}", parts.join(" ; ")), false),
                    g.name
                    head: None,
                    if *f == *"_" {
                    if last {
                    if self.implicits {
                    K::Def(..) | K::OutS(_) => {
                    K::Var(_) | K::Proj(..) => true,
                    leaf: &|_, _| String::new(),
                    let (_, a) = ts.field(fs, i);
                    let (f, a) = ts.field(fs, i);
                    let (f, v) = ts.field(fs, i);
                    let (label, binder) = (crate::names::label(&f), self.binder_like(&f));
                    let a = match self.term(a, last) {
                    let dom = self.term(a, false)?;
                    let f = ts.name_str(f).to_string();
                    let f = ts.name_str(f);
                    let ix = (self.scope.len()).checked_sub(1 + proofs + p as usize);
                    let last = i + 1 == fs.len();
                    level_names: Vec::new(),
                    match self.term(a, false) {
                    n = fresh(&format!("{n}'"), &self.scope);
                    name_as: Default::default(),
                    named: None,
                    no_value: Box::new(|_| true),
                    None => "its module does not export it, or the name means something else here"
                    None => (d, args),
                    of: String::new(),
                    parameters: &|_| 0,
                    parts.push(format!(
                    qualifier: &|_| None,
                    return Err(cannot_be_named(self.bound_as.get(at)));
                    return Err(Declined::Form(
                    return Err(why);
                    rows: super::super::rows_of(&c).by_item,
                    s.push(' ');
                    s.push_str(&self.term(*a, true)?);
                    self.items.truncate(before.1);
                    self.named.push(false);
                    self.scope.push(binder);
                    self.used.push(n.clone());
                    self.used.truncate(before.0);
                    shown: None,
                    site: Default::default(),
                    solution: None,
                    Some((h, wrapper)) => (h, self.at_all_its_parameters(&wrapper, &args)?),
                    Some(path) => format!(
                    stack,
                    String::new()
                    terms: c.globals.terms(),
                    true => ("record {}".to_string(), false),
                    ts.add(K::Var(antt_terms::syntax::Ix(
                    twin: &|_| None,
                    unreachable!("matched above")
                    whole: &|_| None,
                    written: Vec::new(),
                    |g: &Global, n: &str| antt_text::atoms::atoms(bare(&g.name)).any(|p| p == n);
                    }
                    }
                    }
                    }
                    }
                    } else {
                    })
                    };
                "a name of the enclosing `mod _` block applied to other parameters than the block's own",
                "in writing it as text: it is nested deeper than the {} MiB of stack that this runs with can hold",
                && !self.scope.iter().any(|bound| bound == first)
                && below.is_some_and(|below| alike(below).unwrap_or(false))
                (format!("({})", parts?.join(" , ")), false)
                (format!("let {n}{a} = {d} in {}", b?), true)
                (format!("record {{ {} }}", parts.join(" ; ")), true)
                (format!("λ {n}. {}", b?), true)
                (it.over).and_then(|over| self.scope.len().checked_sub(proofs + over as usize));
                (s, compound)
                (s, true)
                )));
                )?;
                // (a binder keeps the name it has in the solution; one that has none gets one only
                // (A mention of a sealed definition is the constant itself, wherever it stands; its row is keyed
                // (A twin has no name. It is written by its `abbrev`, with the blocks' own variable at each position that it lacks: what a mention
                // (a type that cannot be written is left to be inferred)
                // (the binder must be neither a declared name nor a part of an operator's)
                // `Sealed`, spec §4.14.)
                // if the text names it)
                // inside the blocks is elaborated from. Anywhere else that is a guess like any other here.)
                _ => {
                all.append(&mut args);
                all.append(&mut args);
                false => {
                for i in 0..fs.len() {
                for i in 0..fs.len() {
                for i in 0..fs.len() {
                if args.len() < parameters {
                if at < self.context && !self.used.contains(&n) {
                if let Some(why) = why {
                if n.is_empty() {
                if named || !(hint.is_empty() || *hint == *"_") {
                let (d, args) = match (self.names.twin)(d) {
                let (head, mut all) = ts.ext_app_parts(run);
                let (mut parts, depth) = (Vec::new(), self.scope.len());
                let (mut s, depth) = (String::new(), self.scope.len());
                let (n, b, _) = self.under(&n, b);
                let (n, b, named) = self.under(&hint, b);
                let (n, cod, named) = self.under(&hint, b);
                let a = a.unwrap_or_else(|_| {
                let a = self.term(a, false).map(|a| format!(" : {a}"));
                let at = (self.scope.len().checked_sub(1 + ix.0 as usize)).ok_or(
                let bare = match ts.get(r) {
                let before = (self.used.len(), self.items.len());
                let blank = crate::elab::Filled {
                let compound = s.contains(' ');
                let d = self.term(d, false)?;
                let e = self.term(head, true)?;
                let hint = ts.name_str(n);
                let hint = ts.name_str(n);
                let K::Def(d, _) = ts.get(c) else {
                let mut all = ts.arg_vec(run);
                let mut n = fresh(&ts.name_str(n), &self.scope);
                let mut parts = Vec::new();
                let mut why = None;
                let n = crate::names::written(&n);
                let n = if named || !(hint.is_empty() || *hint == *"_") {
                let n = self.scope[at].clone();
                let names = Names {
                let parameters = (self.names.parameters)(c);
                let part_of =
                let parts: Result<Vec<String>, Declined> = (0..fs.len())
                let row = (self.names.rows.get(&KernelRef::Def(d)))
                let row = self.names.rows.get(&KernelRef::Con(c)).copied();
                let row = self.names.rows.get(&KernelRef::Con(c)).copied();
                let row = self.names.rows.get(&KernelRef::Record(r)).copied();
                let row = self.names.rows.get(&KernelRef::Sealed(d)).copied();
                let row = self.names.rows.get(&KernelRef::Sort(s)).copied();
                let s = (self.names.leaf)(head, self.level_names);
                let text = crate::names::chain(&written, bare, &[ts.name_str(f)]);
                let why = match (self.names.whole)(g) {
                let written = self.term(r, true)?;
                match parts.is_empty() {
                None => g.name.clone(),
                outside_a_task(self.names.stack, |s| {
                return Err(Declined::Form("a coercion or composition"));
                return Err(Declined::Form("a cofibration or a proof"));
                return Err(Declined::Form("a V type or a term of one"));
                return Err(Declined::Form("an application whose head is not a name"));
                return Err(Declined::Form("an extension type, a subtype or a system"));
                return Err(Declined::Name(format!(
                self.applied(row, (0, Brought::Nothing), &all)?
                self.applied(row, (0, by_a_line), &args)?
                self.applied(row, (0, by_a_line), &args)?
                self.applied(row, (0, by_a_line), &args)?
                self.applied(row, (0, self.by_a_line(c, &args)), &args)?
                self.applied(row, (parameters, Brought::Nothing), &args)?
                self.named.truncate(depth);
                self.named.truncate(depth);
                self.named[at] = true;
                self.names.stack.bytes() >> 20
                self.scope.truncate(depth);
                self.scope.truncate(depth);
                self.spine(crate::names::written(&n).into_owned(), &args)?
                self.spine(e, &all)?
                self.spine(text, &args)?
                Some(q) => format!("{q}.{}", g.name),
                Some(Some(b)) => {
                true => *told.next().ok_or(short.clone())?,
                while (self.names.rows).any(|_, g| bare(&g.name) == n || part_of(g, &n)) {
                write(&names, false, &blank, body, false).map(|w| w.text)
                | K::CLam(..)
                | K::ExtLam(..)
                | K::ILam(..)
                | K::Lam(..)
                | K::Let(..)
                | K::RecTy(_)
                }
                }
                }
                }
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
                })
                });
                };
                };
                };
                };
                };
                };
                };
            ")".repeat(n)
            "a definition that antt generated, which has no name".into(),
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev big : ℕ\nbig = {}zero{}\n",
            "suc (".repeat(n),
            ))
            ))),
            .collect(),
            .count();
            .map(|w| w.as_ref().map_or(String::new(), |(name, _)| name.clone()))
            .take_while(|(a, b)| a.0 == b.0)
            // (a record type with no name. A label that would hide a variable gives up its binder)
            // (an explicit `out_s` around such a mention, which is what the kernel reads a mention as: the same name)
            // (the kernel applies a path constructor to its data type's parameters, which a file
            // (the least budget there is: 1 MiB to run in)
            // never writes; its row's telescope begins at its fields)
            0
            _ => None,
            _ => {
            _ if !args.is_empty() => {
            args.push(a);
            assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
            assert!(matches!(short, Err(Declined::Limit(_))), "{short:?}");
            assert_eq!(written(all), Err(Declined::Long));
            Brought::Fits(it) if !is_whole => Some(it),
            Declined::Form("a definition that antt generated, at fewer arguments than it takes");
            Err(Declined::Form(
            false => Ok(()),
            format!("({text})")
            head = f;
            head.push(' ');
            head.push_str(&self.term(*a, true)?);
            it.terms.len()
            K::Coe(..) | K::HCom(_) | K::FCoe(..) | K::TCoe(_) | K::Box(_) | K::Cap(_) => {
            K::Con(c, run) => {
            K::DataTy(s, _) => {
            K::Def(d, _) => {
            K::Elim(..) => return Err(Declined::Form("a compiled pattern match")),
            K::Ext(..) | K::ExtBody(..) | K::SubTy(..) | K::InS(_) | K::OutS(..) | K::Sys(_) => {
            K::ExtApp(run) => {
            K::I0 => ("0".to_string(), false),
            K::I1 => ("1".to_string(), false),
            K::IType => ("𝕀".to_string(), false),
            K::Lam(n, b) | K::ILam(n, b) | K::CLam(n, b) | K::ExtLam(n, b) => {
            K::Let(n, a, d, b) => {
            K::Meta(_) => return Err(Declined::Form("a metavariable")),
            K::OutS(c) if matches!(ts.get(c), K::Def(d, _) if self.names.rows.contains_key(&KernelRef::Sealed(d))) =>
            K::PathCon(c, _) => {
            K::Pi(..)
            K::Pi(n, a, b) => {
            K::Proj(r, f) => {
            K::Rec(fs) => {
            K::Rec(fs) if fs.is_empty() => ("record {}".to_string(), false),
            K::Rec(fs) if fs.len() >= 2 && self.positional(fs) => {
            K::RecordTy(r, _) => {
            K::RecTy(fs) => {
            K::RecTy(fs) if fs.len() >= 2 && self.positional(fs) => {
            K::The(..) => return Err(Declined::Form("a type ascription")),
            K::Type(_) | K::Lit(_) => {
            K::V(..) | K::VIn(..) | K::VProj(..) => {
            K::Var(ix) => {
            let (first, terms) = (antt_text::show::first_name(&it.name), &it.terms);
            let alike = |below: usize| {
            let below =
            let big = c.globals.lookup(&big).and_then(|d| c.globals.def(d));
            let big = crate::tests::own("big");
            let body = big.and_then(|d| d.body.term()).expect("big has a body");
            let c = check_file_with(&text, CheckOptions::under(limits));
            let limits = antt_terms::store::Limits::on(all);
            let short = written(StackBudget::at_thread_entry(2 * StackBudget::MARGIN));
            let written = |stack: StackBudget| {
            match g.telescope.get(i - skip) {
            n = fresh(&format!("{n}'"), &self.scope);
            NameAs::Declared | NameAs::Whole => self.inside_its_blocks(g).into(),
            NameAs::Qualified => match (self.names.qualifier)(g) {
            NameAs::Unwritable => {
            None => Brought::Nothing,
            Ok(params)
            return Err(Declined::Long);
            self.items.push((s.clone(), g));
            self.silent_parameters(g, args)?
            Some(_) => its.find(fits).map_or(Brought::Others, Brought::Fits),
            terms.len() <= args.len()
            text
            true => Err(Declined::Limit(format!(
            ts.get(a),
            whole.push(match wrapper.kept.contains(&p) {
            {
            |(i, a)| matches!(ts.get(*a), K::Var(ix) if ix.0 as usize + 1 + proofs + i == depth),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            };
            };
        "a variable that the text here cannot name{called}: a pattern binds it with `_` or omits it (`{{x = x}}` among a clause's or a constructor's patterns binds the implicit `x`, and `⦃x⦄` an instance argument), a nearer binder has its name, a tuple's or a record's pattern takes it apart (then write its parts, `a` or `(a, b)`), or a match has put another variable in its place; where it can be named, name it and ask again"
        "x".to_string()
        &mut self,
        &self,
        (0..fs.len()).all(|i| *ts.name_str(ts.field(fs, i).0) == *i.to_string())
        (n, text, named)
        (skip, brought): (usize, Brought<'_>),
        ))?;
        );
        );
        );
        // (a proof is never written)
        // (inside a `module _` block its names are written without the block's parameters: they are
        // (the block's parameters are the context's outermost entries, in order, after an `unfolding` line's proof)
        // (the whole path passes nothing)
        // left out here only if the arguments are those parameters themselves)
        antt_terms::with_large_stack(move |all| {
        args.retain(|a| !matches!(ts.get(*a), K::Prf));
        args.reverse();
        args: &[TmId],
        args: &[TmId],
        blocks: &blank.blocks,
        bound_as: &blank.bound_as,
        by_lines: &blank.by_lines,
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        context: context.len(),
        for (i, a) in args.iter().enumerate().skip(skip + silent) {
        for a in args {
        for p in 0..wrapper.lambdas {
        g.name.splitn(named + 1, '.').last().unwrap_or(&g.name)
        if !self.items.iter().any(|(_, i)| std::ptr::eq(*i, g)) {
        if own && args.len() >= params {
        if text.len() > LONGEST {
        implicits,
        items: Vec::new(),
        items: w.items,
        let (mut head, mut args) = (t, Vec::new());
        let (mut told, mut whole) = (args.iter(), Vec::new());
        let (text, compound) = text;
        let both = g.module.blocks.iter().zip(&*self.blocks.blocks);
        let by_a_line = match brought {
        let by_a_line = self.by_a_line(head, &args);
        let depth = self.scope.len();
        let fits = |it: &&ByALine| {
        let g = row.filter(named).ok_or(Declined::Name(
        let is_whole = name_as == Some(NameAs::Whole) || matches!(brought, Brought::Others);
        let loose = matches!(
        let mut any = false;
        let mut its = (self.by_lines.iter().filter(|it| it.item == head)).peekable();
        let mut n = fresh(hint, &self.scope);
        let mut s = whole.unwrap_or_else(|| crate::names::written(&name).into_owned());
        let n = 20_000;
        let n = self.binder_like(hint);
        let name = match name_as.unwrap_or(NameAs::Declared) {
        let name_as = self.names.name_as.borrow().get(&key(g)).copied();
        let named = self.named.pop().unwrap_or(true);
        let named = shared.filter(|it| it.0.0.module.is_named()).count();
        let named = |g: &&Global| Made::Generated.above(&g.name).is_none();
        let own = (args.iter().take(params).enumerate()).all(
        let params: usize = g.module.blocks[..shared].iter().map(|b| b.2 as usize).sum();
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let proofs = self.bound_as.iter().take_while(|b| *b == "*").count();
        let shared = (g.module.blocks.iter().zip(&*self.blocks.blocks))
        let shared = both.take_while(|(a, b)| a.0 == b.0);
        let short =
        let silent = if let Some(it) = by_a_line {
        let text = format!(
        let text = match ts.get(head) {
        let text = self.term(body, false);
        let ts = self.names.terms;
        let ts = self.names.terms;
        let ts = self.names.terms;
        let ts = self.names.terms;
        let ts = self.names.terms;
        let ts = self.names.terms;
        let whole = (self.names.whole)(g).filter(|_| is_whole);
        let whole = by_a_line.map(|it| it.name.clone()).or(whole);
        level_names: &blank.level_names,
        match its.peek() {
        match self.names.stack.exhausted() {
        n
        n = format!("{n}'");
        n.to_string()
        named: vec![false; context.len()],
        names,
        None | Some("" | "_" | "*") => String::new(),
        Ok((head, !args.is_empty()))
        Ok((s, any))
        Ok(if atom && compound {
        Ok(whole)
        reason = "read after the end, never inside a group's elaboration"
        row: Option<&'a Global>,
        scope: (context.iter())
        self.named.push(false);
        self.probe()?;
        self.scope.pop();
        self.scope.push(n.clone());
        self.term(a, loose)
        Some(x) => format!(" (antt calls it `{}`)", crate::names::shown(x)),
        text,
        use crate::elab::termmap::{alike_where_read, outside_a_task};
        used: Vec::new(),
        variables: w.used,
        while let K::App(f, a) = ts.get(head) {
        while n != hint && n.ends_with('\'') && (self.names.rows).any(|_, g| bare(&g.name) == n) {
        whole.extend(told);
        wrapper: &crate::elab::twin::Wrapper,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if skip == 0 && !matches!(g.kernel, KernelRef::Con(_)) {
        } else {
        } else {
        } else {
        })
        });
        };
        };
        };
        };
        };
    #[expect(
    #[test]
    ) -> Result<(String, bool), Declined> {
    ) -> Result<Vec<TmId>, Declined> {
    ))
    )]
    // (a solution is a graph, and its tree may have any size)
    /// `args`, the arguments of a twin, as the arguments of the `abbrev` whose body is `wrapper`.
    /// `atom`: the text stands where an application would need parentheses.
    /// `body` under one more binder ([`Self::binder_like`]): the binder's name, the text, and whether the text names the binder.
    /// `head` applied to `args`, all explicit; whether the text is compound.
    /// `hint`, if nothing in scope is called so, and else with primes until nothing in scope or declared has the name.
    /// A declared name applied to `args`, of which the first `skip` are never written.
    /// A term that nests deeper than the stack that is left can follow is declined for that. With
    /// a universe or a literal, which mention no variable, as the plain printer writes them
    /// as it was declared
    /// behind a qualifier of the header, `Nat.suc`, or, a constructor, behind its data type ([`Names::qualifier`])
    /// by its whole path ([`Names::whole`])
    /// count the proofs that lead the context
    /// Declines where the stack that is left is too short to go deeper. A solution nests as deep as it
    /// for a row of another file, its whole path as written; `None` if its module does not export it
    /// for a row of another file, what to write before the item's declared name: a qualifier of the header, or for a constructor its data type as
    /// for each of `scope`, whether the text has named it
    /// how each item's name is to be written; one that is not here: as declared
    /// How many leading arguments of `g` are the parameters of the `module _` blocks that it shares
    /// how many of `scope` are the blank's context; the rest are binders this text itself writes
    /// how many parameters the constructor's data type has
    /// inferred again
    /// likes, and [`LONGEST`] is looked at only on the way back up.
    /// name
    /// names that pass other arguments
    /// not at all: none of these means the item in this file
    /// of a twin: the `abbrev` whose body it holds, and what that one's own body says (`crate::elab::twin`)
    /// stack enough the same term is declined for its length.
    /// the `module _` blocks that the declaration holding the blank stands in
    /// The declared name, less the named blocks that it shares with the blank's declaration.
    /// the elaborator's row for each kernel item that has one
    /// the header writes it
    /// the items that it names, each as it is written
    /// the items whose declared name a later row has too: the bare name may mean that one
    /// The left side of an arrow: in parentheses if it is itself an arrow, a λ, a `let` or a Σ type.
    /// the names in scope, outermost first; empty for an entry of the context that the text cannot
    /// the names that the context's entries were bound with, `*` for a proof: for a reason's words, and to
    /// the stack of the thread that writes
    /// whether a definition's bare name is read otherwise before a dot
    /// Whether the fields are labeled `0`, `1`, …: a tuple's or a Σ type's.
    /// with the blank's declaration.
    /// write the implicit arguments inside the text, `f {A = ℕ} x`, instead of leaving them to be
    atom: bool,
    blank: &crate::elab::Filled,
    blocks: &'n ModulePrefix,
    bound_as: &'n [String],
    by_lines: &'n [ByALine],
    context: usize,
    crate::elab::termmap::size_at_most(names.terms, t, 16 * LONGEST).ok_or(Declined::Long)?;
    Declared,
    Declined::Name(format!(
    Fits(&'n ByALine),
    fn a_term_too_deep_for_the_stack_that_is_left_is_declined() {
    fn applied(
    fn at_all_its_parameters(
    fn binder_like(&self, hint: &str) -> String {
    fn by_a_line(&self, head: TmId, args: &[TmId]) -> Brought<'n> {
    fn domain(&mut self, a: TmId) -> Result<String, Declined> {
    fn inside_its_blocks(&self, g: &'a Global) -> &'a str {
    fn positional(&self, fs: antt_terms::syntax::Fields) -> bool {
    fn probe(&self) -> Result<(), Declined> {
    fn silent_parameters(&self, g: &Global, args: &[TmId]) -> Result<usize, Declined> {
    fn spine(&mut self, mut head: String, args: &[TmId]) -> Result<(String, bool), Declined> {
    fn term(&mut self, t: TmId, atom: bool) -> Result<String, Declined> {
    fn under(&mut self, hint: &str, body: TmId) -> (String, Result<String, Declined>, bool) {
    implicits: bool,
    implicits: bool,
    items: Vec<(String, &'a Global)>,
    let called = match bound_as.map(String::as_str) {
    let context = &blank.written;
    let mut n = if n == "_" || n.is_empty() {
    let mut w = Writer {
    let text = w.term(t, atom)?;
    level_names: &'n [std::sync::Arc<str>],
    n
    named: Vec<bool>,
    names: &'n Names<'a>,
    names: &Names<'a>,
    Nothing,
    Ok(Written {
    Others,
    pub doubtful: crate::hash::Set<ItemKey>,
    pub items: Vec<(String, &'a Global)>,
    pub leaf: &'a dyn Fn(TmId, &[std::sync::Arc<str>]) -> String,
    pub name_as: std::cell::RefCell<Map<ItemKey, NameAs>>,
    pub no_value: antt_text::copy::ItemsNamed<'a>,
    pub parameters: &'a dyn Fn(antt_terms::syntax::ConRef) -> usize,
    pub qualifier: &'a dyn Fn(&Global) -> Option<String>,
    pub rows: Map<KernelRef, &'a Global>,
    pub stack: antt_terms::StackBudget,
    pub terms: &'a Terms,
    pub text: String,
    pub twin: &'a dyn Fn(antt_terms::syntax::DefId) -> Option<Twin>,
    pub variables: Vec<String>,
    pub whole: &'a dyn Fn(&Global) -> Option<String>,
    Qualified,
    scope: Vec<String>,
    std::ptr::from_ref(g) as usize
    t: TmId,
    Unwritable,
    use antt_terms::StackBudget;
    use crate::session::{CheckOptions, Status, check_file_with};
    use super::*;
    used: Vec<String>,
    while scope.contains(&n) {
    Whole,
    }
    }
    }
    }
    }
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
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
) -> Result<Written<'a>, Declined> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A kernel term written as source text, as far as its forms allow.
//! is to stand and prints it only if the same items come back.
//! It may guess. It does not know which names are in scope where the text will stand, nor
//! like explicit ones and spells tuples as records. This one writes
//! names as they were declared, implicit arguments in braces by name, no level arguments, and
//! The plain printer does not write source: it qualifies every name, writes implicit arguments
//! tuples, records, projections and path applications as a file writes them.
//! whether an argument it leaves out will be inferred again: [`super`] elaborates the text where it
/// [`Names::twin`]'s answer.
/// `n`, primed until no binder in scope has the name.
/// `t`, the solution of `blank`, as source text; `atom`: it will stand as an argument.
/// A text longer than this many bytes (its own parentheses apart) is declined: it is not something
/// An item of the checked file's session, for as long as that is alive.
/// How one item's name is written, everywhere in an answer.
/// The reason for a variable that has no name at the blank. `bound_as`: the name that it was bound with.
/// The text of one term, and the variables of its context that it names.
/// to paste.
/// What `use` lines have brought for an item at its arguments.
/// What the writer knows of the checked file.
enum Brought<'n> {
fn fresh(n: &str, scope: &[String]) -> String {
impl<'a, 'n> Writer<'a, 'n> {
mod tests {
pub(crate) const LONGEST: usize = 4096;
pub(super) enum NameAs {
pub(super) fn cannot_be_named(bound_as: Option<&String>) -> Declined {
pub(super) fn key(g: &Global) -> ItemKey {
pub(super) fn write<'a>(
pub(super) struct Names<'a> {
pub(super) struct Written<'a> {
pub(super) type ItemKey = usize;
pub(super) type Twin = (antt_terms::syntax::DefId, crate::elab::twin::Wrapper);
struct Writer<'a, 'n> {
use antt_terms::syntax::{Terms, Tm as K, TmId};
use antt_text::names::{Made, bare};
use crate::elab::{ByALine, Global, KernelRef, ModulePrefix};
use crate::hash::Map;
use super::Declined;
}
}
}
}
}
}
}
}
}
}
}
