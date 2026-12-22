





































                                "a line or a tube binds a dimension: it is written `z. t`"
                            "variable index {} is bound by none of the binders in scope",
                            ),
                            .map_or_else(|| format!("#{}", lit.ext.index()), |n| format!("`{n}`"))
                            .name(lit.ext)
                            ch.tm,
                            ErrorKind::IllSorted,
                            format_args!(
                            i.0
                        "a literal of native extension `{}` whose payload is not in canonical form",
                        "a literal of native extension {} has no sort in this session (the extension is not enabled, or its module was not loaded)",
                        ),
                        );
                        ErrorKind::UnboundVariable,
                        format_args!(
                        natives
                        natives.name(lit.ext).unwrap_or("?")
                        return refused_at(
                        scope_check_under(ev, st, sc, Class::Dim, ch.tm, under)?
                        t,
                    "`{0}` is a proposition symbol, not a term: as a cofibration it is written `Υ {0}`",
                    "`Υ {0}`: `{0}` is not a proposition symbol; only a name declared with `symbol` may follow `Υ`",
                    "a proof variable, which may stand nowhere: a proof is written `*`",
                    "a variable bound as a cofibration",
                    "a variable bound as a dimension",
                    ),
                    ),
                    );
                    def.name
                    def.name
                    ErrorKind::IllSorted,
                    ErrorKind::InvalidLiteral,
                    ErrorKind::InvalidLiteral,
                    false,
                    format_args!(
                    format_args!(
                    format_args!("an extension type is n ≥ 1 binders over a body `A [φ ↦ u | …]`"),
                    matches!(place, Cof | CofInArg | Arg),
                    matches!(place, Dim | Arg),
                    None => then[(k - first.len()) % then.len()],
                    Part::At(Cof) if in_arg => scope_check(ev, st, sc, ch.tm, CofInArg)?,
                    Part::At(place) => scope_check(ev, st, sc, ch.tm, place)?,
                    Part::Line(_) => {
                    Part::Line(under) if ch.binder.is_some() => {
                    return refused_at(
                    Some(asked) => *asked,
                    t,
                    t,
                    t,
                    }
                    }
                " (the declaration's {}, then the motive's universe)",
                "`{0}` takes dimensions: it is written as the constant `{0}{{ℓ̄}}` applied to the parameters, its fields and its dimensions",
                "`{}` is a point constructor: it is written applied to exactly its fields, with no level arguments or parameters",
                "a metavariable (hole) reached the kernel; the kernel admits no term containing one"
                "a universe level beyond the kernel's bound of {} for written levels",
                "data declaration #{} does not exist or has no constructor #{}",
                "data declaration `{}` (#{}) has no sort #{}",
                "the level `{l}` mentions a parameter the definition does not have (it has {nlevels})"
                ),
                ),
                ),
                ),
                ),
                );
                );
                );
                c.data.0, c.con
                con.name
                con.name
                decl.sorts.first().map_or("?", |x| &x.name),
                ErrorKind::ExpectedCofibration,
                ErrorKind::ExpectedCofibration,
                ErrorKind::UnknownData,
                ErrorKind::UnknownDefinition,
                ErrorKind::UnknownDefinition,
                format_args!(
                format_args!(
                format_args!("definition #{} does not exist", d.0),
                format_args!("proposition symbol #{} does not exist", d.0),
                format_args!("record declaration #{} does not exist", r.0),
                let asked = match first.get(k) {
                let field = scope_check(ev, st, sc, ts.field(fs, k).1, Term)?;
                Level::INPUT_MAX
                None => Some(sc.entered[sc.entered.len() - 1 - i.0 as usize]),
                None => {
                reach = reach.max(field.outside(k));
                reach = reach.max(match asked {
                reach = reach.max(scope_check(ev, st, sc, r, Dim)?);
                reach = reach.max(scope_check(ev, st, sc, ts.arg(args, k), Term)?);
                reach = reach.max(scope_check(ev, st, sc, ts.field(fs, k).1, Term)?);
                return refused_at(
                return refused_at(
                return refused_at(
                s.data.0,
                s.sort
                sc.enter(st, Class::Term);
                Some(Class::Cof) => (
                Some(Class::Dim) => (
                Some(Class::Proof) => (
                Some(Class::Term) => ("a variable bound as a term", place.takes_terms()),
                Some(i) => (sc.outer)(st, i as u32),
                t,
                t,
                t,
                t,
                t,
                want - 1
                }
                });
                };
            !u64::MAX.checked_shr(by).unwrap_or(0)
            "a binder's sort, which stands only as the domain of a function type",
            "a pretype: a function type over `𝕀`, `𝔽` or `[φ]`",
            "the proof `*`, which stands only as an argument",
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            // (a step for each node passed: the further binders, and the body)
            // (every written literal passes here, one in a dead branch too)
            0
            _ => Class::Term,
            binder: root,
            bound => bound.saturating_sub(binders as u32),
            Class::Dim
            Class::Term
            e.kind,
            entered: Vec::new(),
            ErrorKind::ConstructorArity,
            ErrorKind::ConstructorArity,
            ErrorKind::LevelScope,
            ErrorKind::MetaInKernel,
            ErrorKind::UnknownData,
            ErrorKind::UnknownData,
            ErrorKind::UnknownData,
            ev.literal_iface(st, sort.data);
            false => Seen::Others(self.root, depth.min(reach.bound), word),
            for (k, ch) in (ts.shape(t).expect("a cubical form").1.into_iter()).enumerate() {
            for k in 0..args.len() {
            for k in 0..fs.len() {
            for k in 0..fs.len() {
            for r in dims {
            format!(
            format!("`elim {name}`"),
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!(
            format_args!("data declaration #{} does not exist", s.data.0),
            if !scalar.is_canonical(&lit.bytes) {
            index
            left &= left.wrapping_sub(1);
            let (class, a) = (Class::of_domain(ts, a), scope_check(ev, st, sc, a, domain)?);
            let (decl, con) = con_of(ev, st, t, c)?;
            let (decl, is_elim) = (sort_of(ev, st, t, s)?, matches!(ts.get(t), Tm::Elim(..)));
            let (e, dims) = ts.ext_app_parts(run);
            let (first, then) = parts_of(node, place.takes_pretypes());
            let (here, mut reach) = (sc.here(), Reach::NONE);
            let (Some(sort), Some(scalar)) = (bound, natives.scalar(lit.ext)) else {
            let a = a.max(scope_check(ev, st, sc, d, Term)?);
            let a = scope_check(ev, st, sc, a, Classifier)?;
            let a = scope_check(ev, st, sc, a, Classifier)?;
            let a = scope_check(ev, st, sc, a, Term)?;
            let bound = natives.sort_of(lit.ext).filter(|s| ev.has_data(s.data));
            let class = match past {
            let class = self.entered[(depth - 1 - index) as usize];
            let domain = if part == Classifier { Domain } else { Term };
            let f = scope_check(ev, st, sc, f, Term)?;
            let here = sc.here();
            let index = (left != 0).then(|| left.trailing_zeros());
            let lit = ts.get_lit(l);
            let mut reach = Reach::NONE;
            let mut reach = Reach::NONE;
            let mut reach = Reach::NONE;
            let mut reach = scope_check(ev, st, sc, e, Term)?;
            let natives = ev.items().natives();
            let past = (i.0 as usize).checked_sub(sc.entered.len());
            let phi = scope_check(ev, st, sc, phi, Cof)?;
            let reach = a.max(scope_check(ev, st, sc, sys, Term)?);
            let Some((names, a, sys)) = ts.ext_parts(t) else {
            let want = decl.level_params + u32::from(is_elim);
            let why = format_args!("the line of a `tcoe` must begin with the name of a data sort");
            levels_ok(&con.name, decl.level_params, ls)
            levels_ok(&decl.sort(s).name, want, ls)
            match class {
            names.iter().for_each(|_| sc.enter(st, Class::Dim));
            near: 0,
            nlevels,
            None => refused_at(
            None => refused_at(
            None => refused_at(
            Ok(a.max(scope_check(ev, st, sc, u, Term)?))
            Ok(a.max(scope_check_under(ev, st, sc, class, b, part)?))
            Ok(a.max(scope_check_under(ev, st, sc, Class::Term, u, part)?))
            Ok(f.max(scope_check(ev, st, sc, u, Arg)?))
            Ok(phi.max(scope_check_under(ev, st, sc, Class::Proof, b, Term)?))
            Ok(reach)
            Ok(reach)
            Ok(reach)
            Ok(reach)
            Ok(reach)
            Ok(reach.outside(names.len()))
            Ok(Reach::NONE)
            others: Vec::new(),
            outer,
            path_form(t, con)?;
            place == Arg,
            place == Domain,
            place.takes_pretypes(),
            Place::Arg => "an argument",
            Place::Classifier => "a type or a pretype",
            Place::Cof | Place::CofInArg => "a cofibration",
            Place::Dim => "a dimension",
            Place::Dim | Place::Cof | Place::CofInArg | Place::Spec
            Place::Domain => "the domain of a function type",
            Place::Spec => "the line of a `tcoe`, a data sort's name and its parameters,",
            Place::Term => "a term",
            point_form(t, con_of(ev, st, t, c)?.1, args.len())?;
            refused_at(t, ErrorKind::IllSorted, why)
            return level_arity(ts, t, name, want, ls.len());
            return Ok(Reach::NONE);
            root,
            sc.leave(here);
            sc.leave(here);
            self,
            Some(_) if !place.takes_terms() => ill_sorted(t, what, place),
            Some(decl) => levels_ok(&decl.name, decl.level_params, ls),
            Some(def) => levels_ok(def.name, def.level_params, args),
            Some(def) => refused_at(
            Some(def) if def.bound.is_some() => Ok(Reach::NONE),
            Some(def) if def.bound.is_some() => refused_at(
            st.step_by(names.len() as u64);
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            t,
            terms: terms as u32,
            Tm::CofType => Class::Cof,
            Tm::IType => Class::Dim,
            Tm::PrfType(_) => Class::Proof,
            true => Seen::Under(self.binder),
            ts.with_level(ts.level_arg_id(ls, k), level_ok)?;
            u32::MAX => u32::MAX,
            word = word << 16 | u64::from(index.min(FAR) << 2 | (class as u32 + 1));
            }
            }
            }
            }
            }
            }
            }
            };
            };
            };
        !matches!(
        (self.entered.len(), self.near, self.terms, self.binder)
        (self.near, self.terms, self.binder) = (near, terms, binder);
        )
        )
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        // (a metavariable and a symbol's bare name are refused below, wherever they stand, in words
        // (its interface is read as a reference's is, so that the trace holds the name)
        // (the indices rise, so the last is the largest)
        // (to count too few only makes a node go by [`Scope::seen`])
        // a metavariable is never admitted, not even in a dead branch
        // a native literal: its extension enabled AND bound to an admitted sort in this session,
        // binders, one or more, around `A [φ₁ ↦ u₁ | …]`
        // e, r₁, …
        // every other cubical form binds nothing but in a line or a tube: each part at its place
        // extension, e.g. the core format's parser, comes through)
        // its payload canonical (the extension's test — the one door a payload from outside the
        // of their own)
        // through the recording accessor, like every other reference to an admitted item
        _ => ("a term", place.takes_terms()),
        _ => (format!("`{name}`"), String::new()),
        _ => Err(e),
        _ => unreachable!("every other form has an arm of its own in `scope_check`"),
        _ if kept && let Some(reach) = st.met.meet(t, sc, lax) => return Ok(reach),
        Classifier
        ErrorKind::IllSorted,
        ErrorKind::LevelTooLarge => refused_at(
        for index in named.by_ref().take(4) {
        for k in 0..ls.len() {
        format_args!("{} is wanted here, and this is {what}", place.name()),
        if i < vars.dims {
        if ls.len() != want as usize {
        let (bound, named) = (index.saturating_add(1), 1u64.checked_shl(index));
        let (bound, named) = (self.bound.max(other.bound), self.named | other.named);
        let (depth, mut left) = (self.entered.len() as u32, self.near & reach.named);
        let (mut named, mut word) = (named.take_while(|it| *it < reach.bound), 0);
        let (name, fields) = (&con.name, con.fields.len());
        let (terms, root) = (terms.count(), st.met.binder());
        let bound = match self.bound {
        let by = binders.min(64) as u32;
        let bytes = st.met.pass(t, sc, lax, reach);
        let far = &self.others[..self.others.len() - self.near.count_ones() as usize];
        let named = named.unwrap_or(0);
        let named = near.chain(far.iter().rev().map(|at| depth - 1 - at));
        let named = self.named.checked_shr(by).unwrap_or(0) | unknown;
        let near = std::iter::from_fn(|| {
        let place = self.entered.len() as u32;
        let terms = (0..64).take_while(|&i| outer(st, i) == Some(Class::Term));
        let unknown = if self.bound > 64 {
        let why = format_args!("`{name}` takes {fields} field(s) but is given {given}");
        let why = format_args!("the level `{l}` is too large");
        match named.next().is_some() || word >> 2 & u64::from(FAR) == u64::from(FAR) {
        match self {
        match ts.get(a) {
        matches!(self, Place::Classifier | Place::Domain)
        nlevels: u32,
        node => {
        None => refused_at(
        None => refused_at(
        None => refused_at(
        Ok(())
        Ok(())
        Ok(Reach::NONE)
        outer: &'a dyn Fn(&Store<'v>, u32) -> Option<Class>,
        part == Classifier,
        place.takes_terms() && !formula || in_arg,
        Reach { bound, named }
        Reach { bound, named }
        Reach { bound, named }
        refused_at(
        refused_at(
        refused_at(t, ErrorKind::ConstructorArity, why)
        refused_at(t, ErrorKind::LevelTooLarge, why)
        return ill_sorted(t, what, place);
        Scope {
        self.binder = st.met.binder();
        self.entered.push(class);
        self.entered.truncate(depth);
        self.near = self.near << 1 | u64::from(class != Class::Term);
        self.others.extend((class != Class::Term).then_some(place));
        self.terms = (self.terms + 1) * u32::from(class == Class::Term);
        Some(decl) => refused_at(
        Some(decl) if (s.sort as usize) < decl.sorts.len() => Ok(decl),
        Some(found) => Ok(found),
        Some(path) => Ok(path),
        st.holds_outside(bytes);
        st: &mut Store<'v>,
        t,
        Term
        Tm::App(f, u) => {
        Tm::Bind(..) => ("a bare binder `z. t`", false),
        Tm::Bind(..) | Tm::ExtBody(..) => unreachable!("refused above"),
        Tm::Box(_) => (&[R, R, T, T], &[F, L, T]),
        Tm::CLam(_, b) => scope_check_under(ev, st, sc, Class::Cof, b, Term),
        Tm::Coe(..) | Tm::FCoe(..) => (&[R, R, L, T], &[]),
        Tm::CofAnd(..) | Tm::CofOr(..) => (&[F, F], &[]),
        Tm::CofEq(..)
        Tm::CofEq(..) => (&[R, R], &[]),
        Tm::CofEq(..) | Tm::CofAnd(..) | Tm::CofOr(..) | Tm::PrfType(_)
        Tm::CofSym(d) => match ev.has_def(d).then(|| ev.def_iface(st, d)) {
        Tm::Con(c, args) => {
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
        Tm::Def(d, args) => match ev.has_def(d).then(|| ev.def_iface(st, d)) {
        Tm::Elim(..) => (
        Tm::Ext(..) => {
        Tm::ExtApp(run) => {
        Tm::ExtBody(..) => ("the body of an extension type", false),
        Tm::HCom(_) | Tm::Cap(_) => (&[R, R, T, T], &[F, L]),
        Tm::I0 | Tm::I1 => ("a dimension", matches!(place, Dim | Arg)),
        Tm::I0 | Tm::I1 | Tm::CofTop | Tm::CofBot | Tm::IType | Tm::CofType | Tm::Prf => {
        Tm::ILam(_, b) | Tm::ExtLam(_, b) => scope_check_under(ev, st, sc, Class::Dim, b, Term),
        Tm::InS(_) | Tm::OutS(_) => (&[T], &[]),
        Tm::IType | Tm::CofType | Tm::PrfType(_) => (
        Tm::Lam(_, b) => scope_check_under(ev, st, sc, Class::Term, b, Term),
        Tm::LamP(phi, b) => {
        Tm::Let(_, a, d, u) => {
        Tm::Lit(l) => {
        Tm::Meta(_) => refused_at(
        Tm::Meta(_) | Tm::Def(..) => ("a term", true),
        Tm::PathCon(..) => (format!("the path constructor `{name}`"), String::new()),
        Tm::PathCon(c, ls) => {
        Tm::Pi(_, a, _) if Class::of_domain(ts, a) != Class::Term => (
        Tm::Pi(_, a, b) => {
        Tm::Prf => (
        Tm::PrfType(_) => (&[F], &[]),
        Tm::Proj(u, _) => scope_check(ev, st, sc, u, Term),
        Tm::Rec(fs) => {
        Tm::RecordTy(r, ls) => match ev.has_record(r).then(|| ev.record_iface(st, r)) {
        Tm::RecTy(fs) => {
        Tm::Spec(_) => ("the line of a `tcoe`", place == Spec),
        Tm::Spec(_) => (&[], &[T]),
        Tm::Spec(run) if !matches!(ts.get(ts.arg(run, 0)), Tm::DataTy(..)) => {
        Tm::SubTy(..) => ("the pretype `A [φ ↦ u]`", place.takes_pretypes()),
        Tm::SubTy(..) => (&[K, F, T], &[]),
        Tm::Sys(_) => (&[], &[F, T]),
        Tm::Sys(_) if pretypes => (&[], &[F, K]),
        Tm::TCoe(_) => (&[R, R, Part::Line(Place::Spec), T], &[T]),
        Tm::The(a, u) => {
        Tm::Type(l) => ts.with_level(l, level_ok).and(Ok(Reach::NONE)),
        Tm::V(..) => (&[R, T, T, T], &[]),
        Tm::Var(i) => return Ok(Reach::of(i.0)),
        Tm::Var(i) => {
        Tm::VIn(_) | Tm::VProj(_) => (&[R], &[T]),
        ts.get(t),
        while self.others.pop_if(|at| *at as usize >= depth).is_some() {}
        | Tm::CofAnd(..)
        | Tm::CofBot
        | Tm::CofOr(..)
        | Tm::CofSym(_) => ("a cofibration", matches!(place, Cof | CofInArg | Arg)),
        | Tm::CofTop
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        },
        },
        },
        };
        };
    )
    ) -> Self {
    );
    );
    // (A face is walked at each meeting: those who read it go by the tree, and this counts for them. Those who read an argument so count for themselves.)
    // A pretype is told by its shape: a system's components, a `let`'s body and a Π's codomain
    // a throwaway `Type ℓ` node gives the error something to point at
    // as many level arguments as `name` takes, each in scope and small
    // its own places
    // may be pretypes where the whole may.
    // may this stand here?
    /// `None` past that context's end.
    /// a bit for each of the first 64; those beyond count as named
    /// A line or a tube, `z. t`: a bare binder of a dimension around text of this class.
    /// All are below this. (`u32::MAX`: no bound is known.)
    /// D: those, and the binder sorts `𝕀`, `𝔽`, `[φ]`.
    /// How many level parameters are in scope.
    /// How many of the nearest variables are terms, and the numbers of the root and of the nearest binder ([`Met::binder`]).
    /// K: a term, or a pretype by its shape.
    /// N: a term, a dimension, a cofibration or `*`.
    /// Of the variable that a Π over the domain `a` binds: what `a`'s text shows.
    /// r: `0`, `1` or a dimension variable.
    /// S: a data sort's name and its parameters. No variable has this class.
    /// t: a term. A Kan type is one.
    /// The class of the variable at an index of the context that the walked term stands in.
    /// The classes of the binders entered since the root, outermost first.
    /// The places in `entered` of those that are no terms, and a bit for each of them among the nearest 64.
    /// the root, how many of the binders since then are in reach, and the index and class of each of those that is no term and may be named
    /// The same from outside so many binders.
    /// they are too many or too far to list: the number of the nearest binder
    /// To hand to [`Scope::leave`].
    /// What a node sees of this context. Two contexts that give the same have the same class at each index that it may name.
    /// φ, as a part of a cofibration that is an argument.
    /// φ: a cofibration.
    Arg,
    At(Place),
    binder: u32,
    bound: u32,
    c: ConRef,
    class: Class,
    Classifier,
    Cof,
    Cof,
    CofInArg,
    const F: Part = Part::At(Place::Cof);
    const K: Part = Part::At(Place::Classifier);
    const L: Part = Part::Line(Place::Term);
    const NONE: Reach = Reach { bound: 0, named: 0 };
    const R: Part = Part::At(Place::Dim);
    const T: Part = Part::At(Place::Term);
    Dim,
    Dim,
    Domain,
    entered: Vec<Class>,
    Err(Error::new(kind, words.to_string()).at(t))
    ev: &Ev<'_, 'v>,
    ev: &Ev<'_, 'v>,
    ev: &Ev<'_, 'v>,
    ev: &Ev<'g, 'v>,
    fn enter(&mut self, st: &mut Store<'v>, class: Class) {
    fn here(&self) -> (usize, u64, u32, u32) {
    fn leave(&mut self, (depth, near, terms, binder): (usize, u64, u32, u32)) {
    fn max(self, other: Reach) -> Reach {
    fn name(self) -> &'static str {
    fn new(
    fn of(index: u32) -> Reach {
    fn of_domain(ts: &Terms, a: TmId) -> Class {
    fn outside(self, binders: usize) -> Reach {
    fn seen(&self, reach: Reach) -> Seen {
    fn takes_pretypes(self) -> bool {
    fn takes_terms(self) -> bool {
    if !fits {
    if !l.params_below(nlevels) {
    if con.path.is_some() {
    if kept {
    let (kept, lax) = (
    let (what, fits) = match ts.get(t) {
    let (who, which) = match ts.get(t) {
    let class = |i| {
    let decl = ev.has_data(c.data).then(|| ev.data_iface(st, c.data));
    let formula = matches!(
    let here = sc.here();
    let in_arg = formula && matches!(place, Arg | CofInArg);
    let level_ok = |l: &Level| level_scoped(t, l, nlevels);
    let levels_ok = |name: &str, want: u32, ls: crate::syntax::LevelArgs| {
    let mut sc = Scope::new(st, &outer, nlevels);
    let nlevels = sc.nlevels;
    let outer = |_: &Store<'v>, i| (i < vars.all).then(|| class(i));
    let part = if place.takes_pretypes() {
    let reach = match ts.get(t) {
    let reach = scope_check(ev, st, sc, t, place)?;
    let t = ts.add(Tm::Type(ts.level(l.clone())));
    let ts = ev.terms();
    let why = format_args!("{who} takes {want} level argument(s){which} but is given {given}");
    level_scoped(t, l, nlevels).or_else(|e| match e.kind {
    Line(Place),
    match &con.path {
    match decl.and_then(|d| Some((d, d.cons.get(c.con as usize)?))) {
    match ev.has_data(s.data).then(|| ev.data_iface(st, s.data)) {
    match node {
    named: u64,
    near: u64,
    nlevels: u32,
    nlevels: u32,
    Ok(reach)
    Ok(reach.outside(1))
    Others(u32, u32, u64),
    others: Vec<u32>,
    outer: &'a dyn Fn(&Store<'v>, u32) -> Option<Class>,
    place: Place,
    place: Place,
    place: Place,
    Proof,
    pub(crate) all: u32,
    pub(crate) dims: u32,
    refused_at(
    refused_at(t, ErrorKind::LevelArity, why)
    root: u32,
    sc.enter(st, class);
    sc.leave(here);
    sc: &mut Scope<'_, 'v>,
    sc: &mut Scope<'_, 'v>,
    scope_check(ev, st, &mut sc, t, place).map(drop)
    Spec,
    st.probe_stack();
    st.step();
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    Term,
    Term,
    terms: u32,
    Under(u32),
    use Place::{Arg, Classifier, Cof, CofInArg, Dim, Domain, Spec, Term};
    vars: Vars,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if !l.is_small() {
    } else if given != con.fields.len() {
    } else {
    } else {
    } else {
    })
    };
    };
    };
    };
    };
    }?;
#[cold]
#[cold]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
) -> R<(&'g DataDecl, &'g ConDecl)> {
) -> R<Reach> {
) -> R<Reach> {
) -> Result<(), Error> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! exist, levels in scope. It types nothing.
//! The walk that holds a term to the grammar of raw terms (`docs/kernel/raw-terms.md`): bound variables of the right class, items that
///
/// ([`Level::is_small`] — which is what keeps level arithmetic away from its bound everywhere else, `level.rs` module doc).
/// (`docs/kernel/raw-terms.md`). Every variable index is bound and stands at a place for its
/// [`Scope::seen`]
/// [`scope_check`] of `t` under one more binder, of a variable of `class`.
/// [`scope_check`] of `t`, at a place for `place`, under `vars` and `nlevels` level parameters: the one pass
/// [`Terms::shape`]: its first parts, and then those of each component, tube, side or index, as
/// `Err` of [`Error::new`] at `t`, its words formatted here, out of line. [`scope_check`] recurses as
/// `t` is `c t̄` with `given` arguments: the form of a POINT constructor, applied to exactly its fields.
/// `t` is `c{ℓ̄}`: the form of a constructor with dimensions.
/// A context of a declaration, by its size: `all` variables, of which the innermost `dims` are
/// A level given outside a term (a declared universe): scoped and small.
/// A level occurring in the term `t`: it mentions none but the `nlevels` parameters in scope, and is small
/// An index has fourteen bits in [`Seen::Others`], and a class two: `Class::Term`, the last, is never listed.
/// and data declaration that is mentioned exists, with the right number of level arguments. Every
/// are read through the recording accessors (`def_iface`, `data_iface`, `record_iface`). It gives
/// at each of its own places. A point constructor has as many arguments as fields. Every definition
/// binder's class. Every former stands where the grammar lets it, and has text of the right class
/// constructor's face). After a refusal `sc` is not put back as it was. Items
/// deep as the term: built in place, each of its refusals took stack space of its own in every
/// dimensions (a constructor's, in its faces) and the others terms.
/// frame of that recursion.
/// letters. A system's components may be pretypes where `pretypes` says so.
/// level is well-scoped and small. There is no metavariable.
/// often as there is one. It is the table of `docs/kernel/raw-terms.md`, section 3, in that table's
/// on trust, it is the one test that text gets (beside the grammar of boundary terms, in a
/// that an item gets which is admitted on trust (`globals.rs`).
/// The class of a variable, which its binder writes (`docs/kernel/raw-terms.md`, section 2).
/// The constructor `c`, which `t` names, with its declaration: a recorded read.
/// The declaration of the sort `s`, which `t` names: a recorded read.
/// The free indices that a term may name.
/// The refusal of `t`, a reference to what is named `name` and takes `want` level arguments, which is given `given`.
/// The refusal of `t`, which is `what`, at a place for `place`.
/// The walk does not ask whether a face can hold: under a face that cannot, and in an item admitted
/// The walk: `t` is a raw term of the grammar, of the class that `place` asks for
/// What [`scope_check`] knows of where it stands.
/// what `t` may name of its context.
/// What a part of a cubical form asks for.
/// What a place in a raw term asks for (`docs/kernel/raw-terms.md`, section 2).
/// What each part of a cubical form that binds only in a line or a tube asks for, in the order of
const FAR: u32 = (1 << 14) - 1;
enum Class {
enum Part {
enum Seen {
fn con_of<'g, 'v>(
fn ill_sorted<T>(t: TmId, what: &str, place: Place) -> Result<T, Error> {
fn level_arity<T>(ts: &Terms, t: TmId, name: &str, want: u32, given: usize) -> R<T> {
fn parts_of(node: Tm, pretypes: bool) -> (&'static [Part], &'static [Part]) {
fn path_form(t: TmId, con: &ConDecl) -> R<&PathCon> {
fn point_form(t: TmId, con: &ConDecl, given: usize) -> R<()> {
fn refused_at<T>(t: TmId, kind: ErrorKind, words: std::fmt::Arguments<'_>) -> Result<T, Error> {
fn scope_check<'v>(
fn scope_check_under<'v>(
fn sort_of<'g, 'v>(ev: &Ev<'g, 'v>, st: &mut Store<'v>, t: TmId, s: SortRef) -> R<&'g DataDecl> {
impl Class {
impl Place {
impl Reach {
impl<'a, 'v> Scope<'a, 'v> {
mod met;
mod reads;
pub(crate) enum Place {
pub(crate) fn declared_level_ok(ts: &Terms, l: &Level, nlevels: u32) -> R<()> {
pub(crate) fn level_scoped(t: TmId, l: &Level, nlevels: u32) -> R<()> {
pub(crate) fn scope_ok_at<'v>(
pub(crate) struct Vars {
pub(crate) use met::Met;
struct Reach {
struct Scope<'a, 'v> {
type R<T> = Result<T, Error>;
use crate::data::{ConDecl, DataDecl, PathCon};
use crate::error::{Error, ErrorKind};
use crate::eval::Ev;
use crate::level::Level;
use crate::store::Tables;
use crate::syntax::{ConRef, SortRef, Terms, Tm, TmId};
use crate::value::Store;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
