
















































































































                    let dom = s.quote(*of)?;
                    s.pi(*x, dom, ty)
                    todo.push(named);
                con,
                con: *con,
                con: *con,
                fields.let_go(&mut named);
                if self.0.insert(named) {
                let mut named = Vec::new();
                levels,
                levels: levels.clone(),
                levels: levels.clone(),
                levels: levels.clone(),
                levels: levels.clone(),
                names: names.clone(),
                None => s.pi_dim(*x, ty),
                Place::Con(_, places) => todo.extend(places),
                Place::Field(k, _) => all = all.with(&FieldSet::of([*k])),
                Place::Other { names } => all = all.with(names),
                Place::Record(fields) => todo.extend(fields.iter().map(|(_, p)| p)),
                ps,
                ps: ps.clone(),
                ps: ps.clone(),
                ps: ps.clone(),
                scrutinee_fields,
                scrutinee_fields: scrutinee_fields.clone(),
                Some(of) => {
                sort: *sort,
                sort: *sort,
                target_fields,
                target_fields: target_fields.clone(),
                todo.extend(named.into_iter().map(|f| f.1));
                }
                }
            .enumerate()
            .find_map(|(nth, c)| self.con(*c).map(|(position, decl)| (nth, position, decl)))
            .iter()
            entries: Vec::new(),
            false => Ok(v),
            for named in fields[k].names.iter() {
            match place {
            p.let_go(&mut todo);
            Place::Con(_, places) => places.let_go(todo),
            Place::Con(c, places) => Place::Con(*c, places.clone()),
            Place::Field(..) | Place::Other { .. } => {}
            Place::Field(k, path) => Place::Field(*k, path.clone()),
            Place::Other { names } => Place::Other {
            Place::Record(fields) => Place::Record(fields.clone()),
            Place::Record(fields) => {
            proof = s.lam(*x, proof);
            return None;
            return;
            SegEntry::Cube(dims) => SegEntry::Cube(dims.clone()),
            SegEntry::Variable(b) => SegEntry::Variable(*b),
            Side::Scrutinee => JForm::J,
            Side::Scrutinee => Side::Target,
            Side::Target => JForm::JPrime,
            Side::Target => Side::Scrutinee,
            Subject::Type(ty) => ty,
            Subject::Value(t) => t.ty,
            TeleOf::Eqs {
            TeleOf::Fields { con, levels, ps } => TeleOf::Fields {
            TeleOf::Indices { sort, levels, ps } => TeleOf::Indices {
            TeleOf::Parameters { sort, levels } => TeleOf::Parameters {
            TeleOf::Record(ty) => TeleOf::Record(*ty),
            true => s.under(v, rho),
            ty = match of {
            ty: self.ty,
            value: self.value,
            }
            }
            }
            } => TeleOf::Eqs {
            },
            },
            },
            },
            },
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.puts
        (at == position).then_some(nth)
        (checks(self), false)
        /// [`TypeHead::Data`] has them. None at a record type with no declaration (a × type, `Unit`). A
        /// `record R {ℓ̄} ps` (2.2): which declared record it is, and its parameters, each with its type, as
        /// b̄, the fields of the target's side, which `Id` spells first.
        /// c.
        /// c.
        /// c.
        /// c.
        /// declared record is nominal, as a data type is: conversion and σ keep R, and take ps along.
        /// How many dimensions it binds: one or more.
        /// Its fields, in order.
        /// Its fields, then its dimensions.
        /// ps.
        /// ps.
        /// ps_Y.
        /// The codomain.
        /// The fields that occur free there, in the declaration's own term.
        /// The indices ē, each with its type.
        /// The parameters, each with its type.
        /// The path, outermost projection last.
        /// The variable.
        /// Their types, as a telescope.
        /// What it binds.
        /// X.
        /// X.
        /// X.
        /// ā, each with its type.
        /// ā, the fields of the scrutinee's side.
        /// ℓ̄.
        /// ℓ̄.
        /// ℓ̄.
        /// ℓ̄.
        /// ℓ̄.
        _above: (&[Var<Self>], &crate::state::Trail<Self::T>),
        _at: At<Self>,
        _at: At<Self>,
        _before: Var<Self>,
        _demanded: V<Self>,
        _face: Cof<Self>,
        _found: V<Self>,
        _from: &Segment<Self::T>,
        _goal: V<Self>,
        _if_not: Option<FailedOf<Self>>,
        _question: Question<Self::T>,
        _subject: Subject<V<Self>>,
        _ty: Tm<Self>,
        _yes: bool,
        a: Tm<Self>,
        all
        all.push(of_k);
        Asked { rule, premise }
        at: At<Self>,
        b: Tm<Self>,
        base: Tm<Self>,
        before: Var<Self>,
        body: Tm<Self>,
        Bound { var, value, ty }
        c: Con<Self>,
        c: Con<Self>,
        candidates
        check(self);
        client: Client,
        cod: T::Clo,
        con: T::Con,
        con: T::Con,
        con: T::Con,
        con: T::Con,
        declared: Option<(T::Record, Vec<Typed<T::V>>)>,
        dims: &[Var<Self>],
        dims: usize,
        dom: Dom<T>,
        e: Var<Self>,
        earlier: &[Tm<Self>],
        f(self);
        faces: (Cof<Self>, Cof<Self>),
        faces: Vec<(Cof<Self>, Tm<Self>)>,
        false
        false
        false
        family: Tm<Self>,
        FieldLabel::Place(k)
        fields: &[V<Self>],
        fields: Vec<T::Field>,
        fields: Vec<Tm<Self>>,
        fields: Vec<Typed<T::V>>,
        fields: Vec<Typed<T::V>>,
        FieldSet(BTreeSet::new())
        FieldSet(fields.into_iter().collect())
        for (x, of) in self.over.iter().rev() {
        form: JForm,
        from: &Segment<Self::T>,
        given: &[(Sort<Self>, Tm<Self>)],
        gone: &Segment<Self::T>,
        head: &ElimHead<Self::T>,
        head: &ElimHead<Self::T>,
        head: &ElimHead<Self::T>,
        head: &ElimHead<Self::T>,
        if !candidates.contains(&self.cons[position].con) {
        if !matches!(self, Place::Con(..) | Place::Record(_)) {
        indices: &[V<Self>],
        indices: Vec<Tm<Self>>,
        indices: Vec<Typed<T::V>>,
        k: usize,
        label: Option<At<Self>>,
        layers.ap.clone()
        let (mut all, mut todo) = (FieldSet::none(), vec![self]);
        let (mut ty, mut proof) = (self.id.clone(), s.refl());
        let (nth, at, _) = self.pick(candidates)?;
        let (var, value) = s.fresh(ty, hint);
        let _ = (record, k, label);
        let _ = (subject, gone);
        let _ = (subject, gone);
        let _ = (target, scrutinee);
        let _ = (which, levels);
        let _ = bytes;
        let _ = f;
        let _ = kappa;
        let _ = steps;
        let declared = self.declared_by(c, at)?;
        let mut todo = Vec::new();
        let mut todo: Vec<usize> = self.0.iter().copied().collect();
        let named: Vec<usize> = (0..k).filter(|&j| names(k, j)).collect();
        let of_k = (0..k).filter(through).collect();
        let rho = self.bind(puts);
        let through = |j: &usize| named.iter().any(|n| n == j || all[*n].contains(j));
        let value = self.eval(body)?;
        let value = self.under(value, &rho)?;
        levels: &[Lv<Self>],
        levels: Vec<T::Lv>,
        levels: Vec<T::Lv>,
        levels: Vec<T::Lv>,
        levels: Vec<T::Lv>,
        levels: Vec<T::Lv>,
        lv: &[Lv<Self>],
        lv: &[Lv<Self>],
        lv: &[Lv<Self>],
        make(self)
        make: impl FnOnce(&mut Self) -> Ask<Tm<Self>>,
        match *self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match solved {
        matches!(self, SortOf::Pretype)
        MayWrite::APattern
        methods: Vec<Tm<Self>>,
        methods: Vec<Tm<Self>>,
        motive: Tm<Self>,
        motive_level: Lv<Self>,
        names: FieldSet,
        None
        of: Subject<V<Self>>,
        of: T::Var,
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((ty, proof))
        Ok(declared.con(c).map_or(Vec::new(), |c| c.1.target.clone()))
        Ok(self.ascribe(ty, term))
        Ok(whole)
        path: Vec<T::Field>,
        ps: &[V<Self>],
        ps: Vec<T::V>,
        ps: Vec<T::V>,
        ps: Vec<T::V>,
        ps: Vec<Tm<Self>>,
        ps: Vec<Typed<T::V>>,
        q: Tm<Self>,
        record: <Self::T as Types>::Record,
        Rho { puts, number }
        Rho { puts, number: 0 }
        rho: &Rho<Self::T>,
        Rho::new(self.puts.clone())
        s: Sort<Self>,
        s: Sort<Self>,
        scrutinee: Tm<Self>,
        scrutinee_fields: Vec<T::V>,
        Segment {
        self
        self
        self
        self.0.contains(&k)
        self.0.extend(other.0.iter().copied());
        self.0.iter().copied()
        self.cons.iter().enumerate().find(|(_, d)| d.con == c)
        self.let_go(&mut todo);
        self.number
        self.puts.push((x, value));
        self.quote(ty)
        self.quote(value)
        self.scope(|s| match s.assume(faces.1)? {
        self.signature.len() > 1
        self.under(ty, rho)
        sort: T::Sort,
        sort: T::Sort,
        sort: T::Sort,
        subject: impl FnOnce(&mut Self) -> Ask<Option<Subject<V<Self>>>>,
        target_fields: Vec<T::V>,
        tele: &ConTele<Self::T>,
        tele: Tele<T>,
        trial(self);
        true
        ty: Tm<Self>,
        ty: Tm<Self>,
        ty_level: Lv<Self>,
        Typed {
        Typed { value: ty, ty }
        unreachable!("asked only where a check is made")
        unreachable!("asked only where a check is made")
        unreachable!("asked only where a check is made")
        v: V<Self>,
        Waited::Stands
        which: AtAFamily<Self::T>,
        which: Derived<Self::T>,
        while let Some(k) = todo.pop() {
        while let Some(mut p) = todo.pop() {
        while let Some(place) = todo.pop() {
        whole: Tm<Self>,
        }
        }
        }
        }
        }
        }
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
    ) -> Ask<()> {
    ) -> Ask<()> {
    ) -> Ask<()> {
    ) -> Ask<Tm<Self>> {
    ) -> Ask<Tm<Self>> {
    ) -> Ask<Tm<Self>>;
    ) -> Ask<V<Self>> {
    ) -> Ask<V<Self>>;
    ) -> Ask<V<Self>>;
    ) -> Ask<Vec<Typed<V<Self>>>>;
    ) -> MayWrite {
    ) -> Tm<Self>;
    ) -> Tm<Self>;
    ) -> Tm<Self>;
    ) -> Tm<Self>;
    ) -> Tm<Self>;
    ) -> V<Self>;
    ) -> Vec<Tm<Self>>;
    ) -> Waited {
    -> V<Self>;
    // ---- 19.2: the judgments
    // ---- 19.4: constructions. Binders and scopes
    // ---- 19.4: declarations instantiated
    // ---- 19.4: substitutions
    // ---- 19.4: the witness, and the context for a refusal
    // ---- 19.4: values from values
    // ---- 19.5: declared facts
    // ---- 19.6: emission is write-only
    // ---- 19.7
    // ---- section 13 and 20.7: two checks of antt's own work ([`crate::statement`]). Neither ever refuses the text.
    ///
    ///
    ///
    ///
    ///
    ///
    /// "A lives before w": one conversion, of types.
    /// "t : A lives before w": the type's conversion, then the value's.
    /// "This term is wanted in several places: admit it once, and give me a reference." 11.9.6 asks it
    /// (11.9.5: the motive of a sort that has several members). Its elements are [`Sem::tuple_tm`]'s
    /// (14.5). Beside what `checks` gives: whether a check that it noted as owed ([`Waited::Owed`]) is owed still when it
    /// (15.4).
    /// (19.1, "Why not even `Eq` or `Debug`").
    /// (2.11). **The deciding code cannot ask this:** it wants a [`Key`]. [`crate::judge::formed`] asks it
    /// (9.6, 11.8).
    /// ([`crate::split::split`]). So the refusal can list every clause that is wanted, and not the first alone. A case of an
    /// ([`crate::state::Carried`]). In a debug build the implementation holds that no face that [`Sem::assume`] has assumed is
    /// ([`crate::state::State::live`]). The implementation's context holds more: every binder that a
    /// ([`crate::why::Why::Internal`]) it tells it as one.
    /// (`seek_the_empty_arguments`), in [`crate::split::split`] and in [`crate::rec::together`]. What those meet goes to [`Sem::is_empty`] and
    /// (`ī ⊢ φₕ cof`: antt's docs/kernel/extension-types.md, 1) a face of its boundary is formed from the
    /// (a metavariable, a hole) is made over these and Γ alone, so that its solution need not be
    /// **BUT A HYPOTHESIS `[φ]` IS NEVER DROPPED, named or not:** it changes what converts beneath it with no name
    /// **How many rows there are is an answer:** whether a cube has a face is read by 3.4, 14.4 and 15.3. It is
    /// **It is answered only if every one of the constructor's dimension arguments is a dimension
    /// **Not told:** the equations of the parts that Heads and Record put; lists that live no longer than the function
    /// **Of the language, and asked in every run:** the `where` block of an absurd clause (4.8) is read, at the clause's
    /// **Of the language:** the clause takes the case at which it ends, a leaf or an absurd split (4.8). `covers` is as
    /// **The contract.** `term`, and `ty`, its type, name nothing but Γ and what they bind themselves: none
    /// **The implementation may close the question over fewer binders:** from the last one back, those that `id`, or the
    /// **Told:** at every step of sections 5, 7 and 8, Ξ as it stood and as it stands, the step's substitution, and a round
    /// *other*. It is asked of a value of which [`Sem::value_head_plainly`] has just said [`ValueHead::Other`], at a type with
    /// 11.3: whether this is the run in which a call may keep a place. It is asked only where the text allows one to.
    /// 11.8, 3 compares every column of a call, a dimension's too (15.3's third example).
    /// 13.4 owes.
    /// 13.6: hands a clause's body to the elaborator once more, to be read with the block's functions as opaque
    /// 13.7: a clause's question, for the implementation to keep, and to put to the kernel once the block's functions are
    /// 16.6 (b): "What rests on an owed face check is stood for." `whole` is `λ Ξ. M`, Ξ from the first of those cubes on,
    /// 16.6 (b): `checks` asks the faces of the cubes that one node has bound, of the term of the subtree beneath them
    /// 16.6 (b): the conversion of a face check (14.5) has stopped. One of three answers ([`Waited`]): the
    /// 17.5, tie (4): "a test runs the judgment and the walk together …; a disagreement is a bug that one
    /// 2.3b's head form, `ne x s̄`, answered plainly: see [`Neutral`]. `None`: the value is no such neutral, and stays
    /// 20.7's test, in a debug build: the clause over its own leaf; the left side is read off the state's label.
    /// 2^(k+1) − 2).
    /// 6.2: while a value is compared with its copy, or with the value that is to stand for it, two elements of an empty type are
    /// 6.4: a fast yes. `true` says that `v` mentions no variable of `seg`, so that the conversion
    /// 7.12's `headsⁿ` for these layers, or `sameⁿ`, at a motive in `Type kappa`. Asked only of what [`Sem::shared_layers`] gave.
    /// 7.12: both sides are literals that stand for `cⁿ a` and `cⁿ b`, at a type with one constructor `c` over itself and one with no field. It says n, a and b
    /// 7.9: it goes by where the solved variable is spelled.
    /// 9.6's `Eqs`, as 7.7 uses it: the types of Heads' parts q̄'', one for each field of c, each at
    /// [`Check::TheClause`]). Like [`Sem::seeking`] it is a fact of the run and no judgment: no value is asked about. As
    /// [`ConDecl::target`], followed down also where it names no field (7.3). As provided: the target itself.
    /// [`crate::judge::formed`] never sees this variant. Two kinds of place ask for another end, and go on
    /// [`crate::judge::one_element`].
    /// [`crate::judge::type_head_or_none`]. "None" is kept neither by σ nor by the cubical operations:
    /// [`crate::judge::value_head`] takes the type out of a token that says "more than one element".
    /// [`crate::rec::serve`] reads.
    /// [`crate::state::Label::copied`]); each node's record, at a split and at an opening; each copy of a clause at a case.
    /// [`crate::state::Label::plain_order`]
    /// [`crate::stop::finish`].
    /// [`crate::why::Failed`] holds one.
    /// [`Key`], and [`crate::judge::opened`] makes the dimensions itself.
    /// [`Leaf::covers`]. If a `pattern abbrev` of the clause is not its call there, the refusal comes back as a stop.
    /// [`Sem::apart`] forgets.
    /// [`Sem::debug_check`] of a subject that costs something to make: `subject` is called only in a run in which the
    /// [`Sem::fresh_dims`] or [`Sem::copy`]. A variable of Γ has none (3.2, 19.2). Where a match
    /// [`Sem::is_missing`], from inside, and neither answers.)
    /// [`Sem::pi_dim`] makes).
    /// [`Sem::pi_dim`]. Each λ is checked against its own former alone.
    /// [`Sem::quote`] of what the crate knows to be a TYPE. The term converts with [`Sem::quote`]'s.
    /// [`Sem::seeking`] answers no, and notes nothing. So a trial ends at the first case that is not refuted, tells of no
    /// [`Sem::the_function`], [`Sem::read_opaque`], [`Sem::to_confirm`] and [`Sem::silent`] is asked.
    /// [`Sem::type_head_plainly`] has just said [`TypeHead::Stuck`]. The yes is kept by conversion and by σ; the no is not,
    /// [`Sem::under`] of the value at a face, which is typed under that face alone. `faces`: the face, and the face under
    /// [`Sem::under`] of what the crate knows to be a TYPE: an entry's, an equation's, the goal. The answer converts with
    /// [`Sem::under`]'s. It is told apart for the implementation's sake, as [`Sem::quote_type`] is, and for the same reason:
    /// [`ValueHead::Other`], and whoever asked refuses (11.8, 2: `CallHasNoHead`). A path constructor as
    /// `(dims : 𝕀) → family [ face ↦ value … ]` (section 14's Notation, third line).
    /// `(x : dom) → cod`.
    /// `(x : 𝕀) → cod`: the Π at a dimension, which is a pretype, and no line. A body under a
    /// `(x₀ : P₀) × … × (x_{r−1} : P_{r−1})`: [`Sem::product`] where a part may name the earlier binders.
    /// `.(2i+1)` on a `Below` (7.4, 9.6, 11.8), where no [`Types::Field`] is in hand.
    /// `[a'/w , refl/q]` (7.9), `[x̂/x]` (5.1), `[⟨c̄⟩/x]` (8.1).
    /// `a ≡ b : ty` (2.4), answered plainly. Deciding code calls [`crate::judge::converts`], whose
    /// `A ≡ B type` (2.4), answered plainly; wrapped by [`crate::judge::types_convert`].
    /// `a ⊔ b` (9.5).
    /// `above`: the state's binders that stand above the place at which what comes back is put. The implementation's context
    /// `At_c`.
    /// `big ⊔ small` normalizes to `big` (2.5): the one judgment on levels. Its no may only refuse (2.9).
    /// `body[puts]`, as a term: `body` with each listed binder standing for the value beside it. A builder: it answers
    /// `body` with the second variable of each pair put for the first, which `body` names in its stead. It is a builder: nothing is asked.
    /// `c Δc`, for a slot (3.5). A path constructor's dimensions come after its fields.
    /// `Code_c`.
    /// `Component` mean something only at a type with more than one element** (2.3's last line): at a
    /// `data X {ℓ̄} ps ē`. `Id` is one: ps = (T, a), ē = (b).
    /// `e @ r₁ … rₙ`: all the dimensions of one extension type at once.
    /// `e @ r₁ … rₙ`: an element of an EXTENSION type at all its dimensions together. The boundary
    /// `earlier.len() == k`, the type of entry k. See [`Tele`]. Of a family's indices it reads only those values that the entry's declared type names.
    /// `elim_X {ℓ̄ κ} ps P m̄ ē x` (5.1, 9.4).
    /// `head n (cons k a v)` n's slot holds k, a variable, and n is no second name of k's binder. No
    /// `Id T[p̄σ] (f p̄σ) E[σ̂]`, a term over Γ, [`Sem::the_function`]'s variables and `over`. At a pretype goal both sides
    /// `Id {level} ty a b`, where `ty : Type level`.
    /// `Id {level} ty a b`, where `ty : Type level`.
    /// `ind y` (11.6).
    /// `Is_c`.
    /// `J {ty_level, motive_level} ty a motive base b q`, or J' (9.1): `a` is the end that stays, `b`
    /// `L[x]`. With one entry left it is that entry's type; with more, the record type of them, whose
    /// `let e : ty = elim_X {ℓ̄ κ} ps P m̄ in body` (9.4, at a function's root): the eliminator with its motive and its
    /// `let x : ty = value in body`. `x` was made by [`Sem::fresh`], and `body` names it. It is a builder: nothing is asked.
    /// `NoWitness` (17.2). Wrapped by [`crate::judge::witness`], which takes the yes of "lives
    /// `ps` at a recursion node (11.6).
    /// `P₀ × … × P_{r−1}`: the flat record TYPE, not dependent, of positional fields 0 … r − 1, r ≥ 2
    /// `rec y` (11.7).
    /// `refl : Id ty a a`.
    /// `refl`.
    /// `rho`. An implementation that substitutes by way of a read-back reads under the first and evaluates under the second.
    /// `T (p i)`, p a path of Δ and i a dimension of Γ, is stuck on p, and at `i := 0` it is `T` at the
    /// `t.f`: `H .(2i)` (11.8), `x.f₁` (8.1).
    /// `the ty t` (8.1).
    /// `Type lv`.
    /// `Type motive_level` (9.5: every level is read from the types in hand).
    /// `Type ℓ`.
    /// `Unit {lv}`, for `no_confusion`'s padding (9.5).
    /// `v.f` (4.7, 7.2).
    /// `X {lv} ps indices`: a data type at other indices than a head form gave. x' of 5.1, y' of 11.7
    /// `Y.ap_c`.
    /// `Y.Below`.
    /// `Y.no_confusion`, for a call whose target's side has this head constructor (7.7).
    /// `Y.no_confusion`.
    /// `Y.rec_below`.
    /// `λ x. body`; a dimension's binder too, at a function from 𝕀 ([`Sem::pi_dim`]; at an extension
    /// `Π Λ. id` and `λ Λ. refl`, over all of Λ: closed but for Γ and for [`Sem::the_function`]'s variables.
    /// `⟨c̄⟩` at the record type `ty` (8.1).
    /// `⟨dims⟩ body`: the abstraction at an EXTENSION type, over all its dimensions. The kernel has two
    /// A `Below` argument, H (11.7).
    /// A blank alone: the field takes implicit arguments, which a pattern's name would lose.
    /// A check could not be made of a clause, or found antt at fault: `why`. It is no refusal of the text. The
    /// a check of faces or at a recursion node, and each copy of a label ([`crate::state::State::copied`],
    /// A clause's body is read (9.7).
    /// A cofibration; the value is the domain 𝔽 itself, as a type, so that the binder can be made.
    /// A coherence α (7.2, 7.7).
    /// A composition.
    /// A constructor applied.
    /// A constructor applied. A path constructor's dimensions come after its fields.
    /// A constructor at levels and parameters (5.2): its fields as a telescope.
    /// A conversion (2.4).
    /// A cube's dimensions. Its faces name dimensions alone and it has no type (3.4), so a copy
    /// A cubical subtype.
    /// A declaration is read (19.5).
    /// A declared constructor.
    /// A declared data type.
    /// A declared record type.
    /// A derived definition at levels (9.6, 18.6 D1). Behind it stands the one door of 18.6, D3: a
    /// A dimension, 𝕀.
    /// a disagreement: a yes with no witness (17.5's completeness), or a no with one (17.1: "has a
    /// a disjunction handed over here is a fault.
    /// A face of a cube of origin (b): the goal's own boundary.
    /// A face under a substitution: a cube that is copied or bound again has its faces at the new
    /// A face: a cofibration (14.1).
    /// A fact of the implementation. As provided: no. Where this and [`Sem::states_clauses`] say no, none of
    /// A field itself, or a component of one: a *bare* place.
    /// A field of a record type.
    /// A function of the block as an opaque variable of its declared type (13.6): what heads the left side of a clause's
    /// a head is not kept by σ at any other dimension: `seg a b i`, i of Γ, is `pt` at `i := 0`.
    /// A Kan type, `Type ℓ`.
    /// A leaf (9.7).
    /// a leaf ([`Leaf::against`]).
    /// A level.
    /// a limit was met; or antt's own fault was found.
    /// A metavariable: only to be put into `WaitsOn` (18.3).
    /// A new binder in the context, at a type: its identity, and itself as a value.
    /// A path constructor applied. 2.3's `con` is a point constructor: to sections 4 and 7 this
    /// A path or extension type, of this many dimensions; [`crate::judge::opened`] opens it.
    /// A pattern at an indirect slot (4.7).
    /// A point constructor applied to fields.
    /// A pretype. Which one is not revealed (19.2).
    /// A proof; the domain `[φ]` as a type, and φ.
    /// A record type: a declared record, a × type.
    /// A record's value.
    /// A record's value; `record {}` at no field.
    /// A recursive field, bare or applied.
    /// A refusal or a stop was met on the way: the walk was stuck, the body could not be read with the function opaque,
    /// a rule could learn whether a question would stop, and go on: a road chosen by a stop, which 19.7 forbids. What a
    /// A span of text.
    /// A split (5.1).
    /// A split after a cube (14.4 (a)).
    /// A state is carried through a substitution (7.9).
    /// A term is built: a read-back, an evaluation, a derived definition (19.6).
    /// A term variable, at this type.
    /// A type as a value with its type, where what is told of a question wants one: it stands as its own
    /// A value under one binder, at an argument.
    /// A value under one binder.
    /// A value. No `Eq`, `Ord`, `Hash`, `Debug`, `Display` or `'static`: each would read a spelling
    /// A variable that [`Sem::fresh`] made. At a binder that was made at a PROOF's type, `[φ]`, the term
    /// A variable.
    /// A Π.
    /// a.
    /// abstractions over a dimension and two applications at one, and the term says which: this one
    /// absurd split that is not refuted is told likewise (4.8). It answers nothing. As provided it does nothing.
    /// absurd split, over the tree's own state there. Such a clause has no leaf and no body to read, and its block is
    /// admitted. **The kernel's "no" is antt's own fault, and no refusal of the text.** The question is handed over in the
    /// All of Λ's binders, live and dead, in Λ's order, each dimension by itself; at 20.7's test the leaf's Δ but its
    /// alone (4.8), and a body that the first run never came to can be refused for a reason of its own, or leave in the
    /// already emitted. It is read, by head forms, and never built (14.2).
    /// among the operations, answers after a stop too: nothing hangs on it).
    /// An `fcoe`.
    /// An absurd split (4.8).
    /// An absurd subtree (14.6).
    /// An earlier constructor applied: a *neighbor's*.
    /// An emitted term (19.6): made, never read.
    /// An equation.
    /// An extension type at dimensions, answered plainly: the family there, and **a row for each face that
    /// an implementation that substitutes by way of a read-back would write a tree here too.
    /// An index is read down (11.5).
    /// An invariant of the state (3.9).
    /// An opening at a tuple pattern (8.1).
    /// and [`Sem::ext_app`] go with [`Sem::ext`]; [`Sem::lam`] and [`Sem::app`] with
    /// and `ty` is `B(Ξ ; G)`, which `whole` has only if the checks that [`Sem::the_faces_of_a_node`] has just said to be
    /// and every carrying's motive (9.2) want it; [`Sem::quote`] gives the term.
    /// and its projections [`Sem::proj_nth`]'s.
    /// and only stops a reading (2.9). Wrapped by [`crate::judge::firm`] and [`crate::judge::no_eta`].
    /// and refuses at *none*, which is 2.2's rule; [`crate::judge::type_head_or_none`] is for the places
    /// and whose read-back names nothing of `from` (W1). None found is a stop, with the fault
    /// answer cannot be read here. An implementation that checks nothing keeps this body (which, alone
    /// answer is *other* (4, Open 3), and [`crate::judge::value_head`] says so for them: 11.8 alone sees
    /// answers are the tokens that a step's constructor takes (19.3, "Who makes a token").
    /// answers nothing, counts no step and picks no road. (The name is the one by which
    /// Any other former (𝕀, 𝔽, a proof type).
    /// Any pattern.
    /// Anything else, a variable of Γ among them: the deciding code cannot tell that from a stuck
    /// Anything else; the fields that it names (2.8).
    /// apart and is admitted ([`crate::tree`], `seek_the_empty_arguments`): `elim y [ ]` would do for the clause's body. The
    /// Application; at a dimension too, where `f` is a FUNCTION from 𝕀 (the pretype that
    /// Application; at a dimension too, where `f` is a function from 𝕀.
    /// are applied to Λᵍ, and the type is T'.
    /// As provided: nothing is asked.
    /// As that binder: for a copy, and for an entry that is bound again.
    /// As the declaration names field `.1` of constructor `.0`.
    /// As the declaration names index `.1` of data type `.0`.
    /// As the declaration names this field of a record: a component (8.1).
    /// As the hypothesis of that field's binder.
    /// As the pattern variable written at this span: that variable of that clause. (The span does not say how the name is
    /// As the Π's own binder is named: the root's telescope (3.8). The closure is that Π's.
    /// ask this:** it wants a [`Key`], which module `judge` alone can make, and
    /// Asked as the FIRST statement of a recursion of this crate's that goes as deep as a VALUE (an
    /// asked. **It answers nothing, and no rule reads it;** it does nothing unless an implementation
    /// at [`JForm::JPrime`], `q : Id ty b a`. `ty : Type ty_level`, and the motive lands in
    /// At a block of functions on a `mutual` signature (11.9): the motives of the OTHER sorts of X's
    /// At a dimension of Γ, or at an end, that is not so. **So the deciding code cannot ask this:** it wants a
    /// b.
    /// be read: the one in [`crate::statement`]; and three that are made for a refusal's words, in the second run of a refused
    /// before", so that this cannot be asked before that has been.
    /// being its slot's present value" (20.7a, rule 2); and the value alone does not say which: at
    /// Binder (7.6).
    /// binders are named by nothing. What is lost is that the kernel types the binders that nothing names.
    /// body binds again. For what a hole in the body shows; no verdict reads it.
    /// body's. As provided: nothing is read.
    /// but for a dimension, a cofibration or a proof; an eliminator's motives and methods. A projection adds nothing.
    /// c.
    /// call, so it cannot solve it (3.2).
    /// can give the comparison to a unifier of its own, which keeps it waiting on the hole.)
    /// can hold here**, with its value (14.1 (b), 14.2). `dims.len()` is the `dims` of its [`TypeHead::Ext`].
    /// check looks at what it is handed. `None`: there is nothing to check. An implementation that checks nothing keeps
    /// check meets goes to [`Sem::silent`] and [`Sem::to_confirm`], from inside, and neither answers. (rustc holds the
    /// check that had passed at the base. The face is one disjunct: the crate visits each (14.9), and
    /// comes from e's type.
    /// comes to it, in the tree's order: the one that the first run was refused for, and then each that stands after it
    /// constant, and no frame in its spine that can fire on any head. It is asked of a type of which
    /// constructor's method they stand in the order of [`ConDecl::faces`].
    /// constructor's name can be overloaded, and is resolved by the type that it is checked against.
    /// conversion was asked; deciding code asks through [`crate::judge::a_face_check_stopped`]. As
    /// CONVERT, as everywhere in these rules (Law 1); they need not be one term.
    /// deciding code must not have it (2.1, 6.5): it wants a [`Key`], which only [`crate::judge`] can
    /// declaration alone ([`Sem::seeking`]), once a missing case has refused the match: in [`crate::tree`]
    /// declared order; `earlier` likewise.
    /// Derived for this shape.
    /// dimension that 3.8's rider brought in is checked at `Π Δᵍ. G` (9.7, 15.4).
    /// dimensions (14.3).
    /// dimensions are not among them.
    /// do where no check is made. **It gives nothing back, and `check` is to carry nothing out:** with a value out of it
    /// drops binders holds that by an assertion on each that it drops, and does not lean on this sentence.)
    /// Each blank of the clause's patterns whose slot still has a binder of its own, by its place, with that binder. So that a refusal which
    /// Each face, in those dimensions, with the value that the type demands on it. At a path
    /// each part that stands at several places bound once by a `let`. **Whether a `let` is made then hangs on what is shared
    /// Each pattern variable of the clause with σx, the value that it stands for, over Γ , Λ.
    /// Each pattern variable of the clause, and each hypothesis that it names (12.4), with the
    /// elaborator what the first run's refusal did not have beside it. As provided it only runs it.
    /// elsewhere:
    /// ends, the implementation forgets that stop, and stands as it stood before. As provided it only runs it, which will
    /// ends. **It answers nothing that deciding code branches on:** [`crate::faces`] goes by it to say with which TERM
    /// equation, and what a call in [`Sem::read_opaque`]'s term is an application of.
    /// Evaluation under a substitution.
    /// false stays false at every instance, and one that turns false at an instance only drops a
    /// fault, [`crate::why::Fault::NothingStopped`]; so it does if it is asked again, where what it
    /// Field (7.5).
    /// fields, and not `c`. It answers nothing. As provided it does nothing.
    /// figure for the step's record with its equation ([`crate::state::State::bind_again`]); each copy of a state, for a case, for
    /// first half alone: a closure can still write to what it captures. So each call of this operation is a place to
    /// for 2.3c's reading, and the one for 2.3e's parts. So the typing of a spine's parts is paid for only in those two
    /// For a refusal's words: under a written motive the cases of `c` are gone through next (12.1). Their label holds `c`'s
    /// For each field of a declared record, on what its declared type rests (2.8, 5.4).
    /// For each index position, the earlier ones on which it *rests* (2.8, 9.2): [`rests_on`].
    /// For the implementation: by what it finds again whatever it has prepared for this substitution. 0: it has numbered none.
    /// For the implementation: the number that it gave.
    /// For the implementation: the substitution with these puts, under a number of its own, which is not 0.
    /// For the implementation: the substitution with these puts.
    /// For the same words, in the same run: at the missing case that is told next, an absurd split of `y` (4.8) was tried
    /// For the same words, in the same run: runs `f` with NO CLAUSE'S BODY READ: inside it [`Sem::body`] gives back, unread,
    /// For the same words, in the same run: runs `trial`, the trial of an absurd split, as a first run would make it: inside it
    /// For the words of 4.8's missing case, in the second run alone ([`Sem::seeking`]): `case` is a missing case, told as the tree
    /// FORGOTTEN: this one stop does not stick (19.7). Asked under the face, in the scope in which the
    /// form is asked in order to split, open or recurse at that type** (2.2): so whoever asks by
    /// Fresh copies of the listed entries, in order: each at its type under the part of the
    /// Freshly.
    /// functions and these; the implementation's context may hold more, which nothing that is made in this reading
    /// Functions declared together (11.9).
    /// give back what it was given before for these. As provided it is made each time.
    /// Hands a clause's body to the elaborator, at the leaf's state (9.7). Where the elaborator
    /// has held. Emission: **it answers nothing at all to deciding code.** As provided, `whole` itself.
    /// has one. "A pattern variable whose binder has left Δ is shown as a definition line, `m = t`, t
    /// have left Δ (3.9, (i) to (iii); 19.9, 2). A breach is a stop with an internal fault, so the
    /// Heads (7.7).
    /// held could only be given away once (a kernel's refusal has no clone). Its one reader is
    /// here: section 7's steps at an equation's type, and the reading down of 11.5 and 6.3; they ask by
    /// holds more: every binder that a step has removed or bound again stands there still ([`Leaf::live`]). The stand-in is
    /// How a call is served (11.8).
    /// How many binders w̄ the field's own type has: more than none at an infinitary field.
    /// How many dimensions it binds after them: none for a point constructor.
    /// How many dimensions it binds: none for a point constructor.
    /// How many entries it has.
    /// How many indices the declaration has.
    /// hypotheses and `Below` arguments: just what [`Question::over`] lists. The reading's context is Γ, the block's
    /// hypothesis and a `Below` argument are left out [of a goal's context] unless something shown names
    /// implementation answers with the kernel's own check of the stack: where too little is left it
    /// implementation counts it, by its kind and the clause's name; where what was met is antt's own fault
    /// implementation counts them against the task's limit, so that a search that does not end in time ends as at any limit (18.5).
    /// implementation that starts the inner match, and it answers for them as for Γ.
    /// In a debug build: the subject is well typed, and names nothing of `gone`, the variables that
    /// in B has `λ x. b` exactly when B has b, A being a type; so the kernel's answer is the same. After σ̂ most dead
    /// in force: there a substitution gives the value as the face restricts it.
    /// in memory, which two spellings that convert need not have alike.** So of two such spellings the emitted terms
    /// In which sort its type ends: a position in [`Declared::signature`].
    /// index read down through constructors and records, 11.5; 6.3's reading; 7.4's search). The
    /// is `*`: a proof's variable may stand nowhere in a term, and 9.7's `e Δᵍ` and 9.3's application to
    /// it by a `let`.
    /// It is the constructor's `nth` recursive field, counted from 0: r in `.(2r)` and `.(2r+1)`
    /// It is told apart because a value is a graph in memory and its plain read-back a tree: a goal of thirty `let`s, each
    /// it. What comes back CONVERTS WITH `term`, MAY STAND AT THE HEAD OF AN APPLICATION (it states its
    /// Its fields, in order.
    /// Its fields: a [`TeleOf::Fields`].
    /// Its identity.
    /// its number among the candidates, its position in the declaration, and its declaration. A
    /// Its slot's value.
    /// Its span.
    /// Its type, a value too.
    /// Its type.
    /// J', which generalizes the end that `Id` spells first. It serves the solution of a variable on
    /// J, which generalizes the end that `Id` spells second. It serves the solution of a variable on
    /// kept by σ if the dimensions are FRESH ones of the crate's own. For by the kernel's rule for the type
    /// levels of binding are the implementation's.
    /// live variable of Δ at a type that converts is tried by conversion (19.2). **`Variable` and
    /// looked into" (11.9.4).
    /// made over these and Γ alone: it may name nothing else, since nothing else need be bound above it. With them comes the state's trail, which gives what has left its present value.
    /// make, and the implementation only receives. ([`crate::depend::spelled_among`] reads it, and decides nothing.)
    /// Makes a binder at `ty` in the context.
    /// may name: a metavariable made here cannot name what the question is not closed over.
    /// meets a call of the function there, it calls [`crate::rec::serve`] back (19.8).
    /// member's term carries all of B, and the kernel checks B once for each.
    /// members' states (11.9). What the implementation holds for the crate (binders, emitted terms) is its own to count.
    /// members' terms convert with what they would have been. As provided, it is `the ty term`.
    /// methods, bound once, outside the λs of what it is applied to. `e` was made by [`Sem::fresh`] at `ty`'s
    /// missing case, and seeks nothing itself. As provided it only runs it.
    /// more than one element, firm or not, and by two wrappers of module `judge` alone: [`crate::judge::value_head_for_hanging`],
    /// more, so a stop that only lay in wait would be forgotten by [`Sem::apart`], and the clause neither confirmed nor counted.
    /// n, a value of the type itself.
    /// names a lifetime that the place where the elaborator keeps a [`Nodes`] does not have. Only a
    /// naming the one before it twice, has thirty nodes and a tree of 2³⁰. An implementation may read a large type back with
    /// needs no more of it.
    /// New dimensions in the context: one for each hint.
    /// None: neutral. `V` and a composite type too, blocked on their dimension or face (2.2). On
    /// normalizes it; an implementation does better to leave the body as it was read, and to bind each listed binder round
    /// Not derived for this shape.
    /// nothing. 13.7 makes `E[σ̂]` by it. As provided the body is evaluated, put under the substitution and read back, which
    /// nothing. For what the tools say of a pattern's variable (20.6); no verdict reads it.
    /// Nothing: the field cannot be named where the match stands.
    /// of `v` with its copy would hold; `false` says nothing. Its `false` hangs on a spelling, so the
    /// of a listed sort, and [`Sem::elim`] the methods of all their constructors, in the signature's
    /// of functions binds its parameter columns p̄ at it, "from the declaration; no type of the match is
    /// of the crate's binders stands free in them. `term` is handed over BARE, with no ascription round
    /// once, of `λ p̄. B` at its stated type, and each member of the block names the reference; else every
    /// One element (7.1).
    /// or it was such a wait, and the two differ whatever fills the hole. At the last two THE STOP IS
    /// other limit (18.5), with a verdict, and not with the process. Nothing is given back: what is freed when a case ends
    /// over fewer binders: see [`Question::over`]). `if_not` tells the "no", made where its values can still be read back: it is
    /// overrides it. One that is run for the tie has the walk run on the subject too, aside, and notes
    /// owed hold. What comes back is a stand-in that has the type `ty` outright, and that `whole` solves once each of them
    /// own fields answer to the telescope's later entries by position and are other `Field`s.
    /// path's end.
    /// pattern's at any depth, before any type is asked, and wants to know which fields of `c` are
    /// provided it does nothing.
    /// provided, every stop stands. (The values are handed over, and no closure: an implementation
    /// provided, nothing is ever owed.
    /// provided: no.
    /// ps.
    /// P̄ of 11.7: a motive for each sort of X's signature, padded as [`ElimHead::siblings`] says.
    /// read all the same: a refusal or a hole in it is the declaration's, and a refusal comes back as a stop, like a
    /// Read-back. What is read back can only be emitted.
    /// readings, and no other caller sees the form. A metavariable at the head stops with "waits" (2.11).
    /// reads values back. A stop must come back from here: after 20.7's test has handed its question over it asks nothing
    /// Record (7.2).
    /// recursive.
    /// refused where the type is written: so at fresh dimensions every face can hold, whatever σ puts for Γ.
    /// refuses a hypothesis wherever a match would bring it in, [`crate::state::State::bring_in`]. An implementation that
    /// refuses as at any face check that says no (14.5).
    /// Refute (7.4).
    /// Restricts the context to a face, for a face check (14.5) or to compute with the value there (14.1). `false`: the face cannot hold here;
    /// rules make no such search (4.8): it is made so that the refusal can say the whole clause. It answers nothing. As
    /// Runs `check` **apart**: with a stop state of its own (19.7). What stops in it does not stop the match: when it
    /// scope in which its binders live, which ends soon after: what is to be kept is closed here ([`Question::closed`], or
    /// Section 13's oracle, in a run that asks for it: the clause over a telescope Λ of its own, made from the text and
    /// shows the binder can say where the text passes it over. Nothing is carried for it, and no verdict reads it.
    /// signature that have a member, in the signature's order. Empty everywhere else. A sort of the
    /// signature that is neither X nor listed has the motive `λ ȳ y'. Unit {κ}` and trivial methods,
    /// something of the type that the body is checked against. Which cases are missing hangs on the patterns and the types
    /// something was left unsought, without which there is no second run. So it is asked exactly
    /// spelled: a name that a host made stands in no text, and its span is the place that messages about it point at.)
    /// standing anywhere, so the `refl` can hold under it and fail without it. (No binder of Λ is one today: 3.8
    /// stands inside another's body (section 12), the outer match's binders are of Γ⁺: it is the
    /// stays counted.
    /// step has removed or bound again stands there still. What the elaborator makes beneath the leaf
    /// stop stands; or it was a wait, in a sketch or after a leaf that was left open (9.7), and the check is owed;
    /// substitution made so far (6.1, 6.3).
    /// T lives before the solved variable (7.5; 7.6, 3).
    /// text must take the same steps in every build, so an implementation that counts steps says no
    /// text shows". Told of EVERY answer of "lives before" (6.2), the yes and the no, with what was
    /// that 2.2 excepts by name.
    /// that makes them; the copy of a state that the second run of a refused declaration makes for its words; a block's
    /// That value's type; a dimension has none.
    /// that variable has been solved, split or opened. For a named hypothesis: its own binder, where it
    /// The boundary `[ φₖ ↦ nₖ ]` of every cube of Δ, which a hole in the body carries (16.6 (b)).
    /// The check is noted as owed, told with the hole's goal; the stop is forgotten, and the tree goes on.
    /// The column (4.5).
    /// the constructor that stands there at this leaf, or none where a record was opened. Empty: the clause holds as it is written.
    /// The constructors, in the declaration's order.
    /// The context as it stands, for a refusal (18.2).
    /// The context's clone, for a refusal (18.2). It stands off the family, since the real one
    /// The copies, entry for entry, each variable at its type under ρ.
    /// The declaration is searched only if that constructor is a candidate.
    /// The declaration of `c` with its position, if `c` is one of this type's.
    /// The declaration of the data type WHOSE constructor `c` is: 11.2 compares a call's text with a
    /// the declared type.
    /// The earlier fields, by position, in order.
    /// The empty set.
    /// the end that is generalized, and the motive binds `(b', q')`. At [`JForm::J`], `q : Id ty a b`;
    /// The entries from `earlier.len()` on as ONE type, at values for the earlier ones: 7.2's
    /// The entries, in Δ's order.
    /// The face check (14.5).
    /// The family of its types.
    /// The family there.
    /// The fields of a constructor, at levels and parameters (5.2). A path constructor's
    /// The fields of this record type (7.2, 8.1).
    /// The fields that its declared type names (3.7).
    /// The fields that the declared target names here (3.7), before any closure.
    /// The function `apⁿ`, of a, b, an equation between them, and n.
    /// The function's eliminator, bound at its root ([`Sem::let_eliminator`]).
    /// The goal is a Kan type (15.4).
    /// The head form of a type (2.2), answered plainly. Blocked on a metavariable, it stops with "waits"
    /// The head form of a type (2.2).
    /// The head form of a value (2.3).
    /// The head form of an element at its type (2.3), answered plainly. The finder of a variable is complete: every
    /// The head form of the type that an `elim [ … ]` is checked against (12.2).
    /// The host that declared the type asked for no derived definitions.
    /// The identity of a binder that this crate itself made, by [`Sem::fresh`],
    /// The implementation counts them against the task's memory, so that a derivation that outgrows it ends as at any
    /// the implementation has prepared for those serves on wherever `x` is not named.
    /// The index in `candidates` of what [`Self::pick`] picks, if that is the constructor at `position`.
    /// The index telescope of a data type, at levels and parameters (5.1's ȳ).
    /// The indices ū of a constructor's target, at values for all its fields (5.2).
    /// The initial state (3.8).
    /// The kernel's question.
    /// The kernel's refusal, whole: only to be put into `KernelRefused` (18.4).
    /// The kind of each declared face (14.1).
    /// The label of `f`, field k of its type (8.1). Labels are part of the head form. As provided: its place.
    /// The leaf.
    /// The local `elim` (section 12).
    /// The lowering (section 9): a read-back, a level, a derived definition.
    /// The motive: a λ over all that it takes (9.3).
    /// The n-th component of a record whose type this crate has not asked for: `H .(2i)` and
    /// The name.
    /// The nodes above the leaf, with their entries' present values: what
    /// The other side lives before the solved variable (7.5; 7.6, 4).
    /// The other side.
    /// The parameters live before the reach (11.5, 1).
    /// The positions, ascending.
    /// The reading of the body.
    /// The rule and the premise.
    /// The rule's guard (7.0).
    /// The rule, by its name.
    /// the run and none about a term. **It notes as it answers:** a `false` also notes that
    /// The same substitution, which puts `value` for `x` too: for a telescope that is bound again entry by entry (7.9, 9.3). `x` is a
    /// the scrutinee's side, every carrying (9.2) and Record's `ap`.
    /// The search for recursion nodes (11.3).
    /// The segment with no entry.
    /// The set closed under "the fields that a field's declared type names" (3.7).
    /// The set of these positions.
    /// The slot's own variable, while the slot is direct ([`crate::state::SlotRow::own`]; 4.2); none once
    /// The solution a of Field or Binder (7.9).
    /// The sort of a type (2.5): Kan with its level, or a pretype; never which pretype.
    /// The sort of an entry's type (15.1).
    /// The sorts of its signature, itself among them: more than one in a `mutual` signature.
    /// The statement of a clause (section 13).
    /// The steps that `X.rec_below` takes before X's own, for the other sorts of its signature: those of `given`, and a trivial one at a sort that has the motive `Unit`.
    /// The stop stands: it was no wait, or no hole is written in the declaration's text.
    /// The substitution that puts these values for these variables, all at once, and is the identity
    /// the target's side and the step on a coherence α.
    /// the tree goes on; no state and no refusal hangs on it. As
    /// The two differ WHATEVER fills the hole. The stop is forgotten, and the face is not met: the crate
    /// The type has a path constructor.
    /// The type has an index.
    /// The type of a telescope's next entry, at values for all the earlier ones: with
    /// The type of an entry that stays (15.2).
    /// The type of c's method: the eliminator's declared type at `ps`, the motive and the methods
    /// The type of what a step leaves out of Ξ (6.3).
    /// The type of what stays lives before the variable in hand (15.2).
    /// The type of what the step leaves out lives before w (6.3).
    /// The type stands in a `mutual` signature that has a path constructor.
    /// The type that 6.2 asks first: the subject itself, or the value's type.
    /// The type that the body is checked against: `T[p̄σ]`; where 3.8's rider brought Λᵍ in, `Π Λᵍ. T'`, as at
    /// The type that the body is checked against: G, or `Π Δᵍ. G` where 3.8's rider brought Δᵍ in
    /// The union.
    /// The value of an emitted term.
    /// The value.
    /// The variable as a value with its type.
    /// The variable as a value.
    /// The walk's Λ grew to this many binders, and was given up (13.4: met from right to left, k columns give
    /// The walk.
    /// The wall (14.4 (b)).
    /// The witness (17.2).
    /// The witness of section 17, answered plainly: a value that converts with the subject (W2)
    /// them" (20.7a, rule 1). And, where the body is read against `Π Δᵍ. G`, the binders of Δᵍ, which the
    /// then NOTHING is asked under it: the check holds emptily, and the value stays as it is. It picks no road: a face that is
    /// there only in a run that is made for words ([`Sem::seeking`]). It gives back nothing, and can only stop: the closing
    /// this body.
    /// this variant, by [`crate::judge::value_head_for_a_call`].
    /// Those of `live` that are a hypothesis or a `Below` argument ([`crate::state::State::left_out`]): "a
    /// through the recorded reads; `at` is the text on whose account it is read.
    /// told apart, since a term that names one cannot be written without it.
    /// Told, and nothing is answered: on this match's account the crate has come to hold `bytes` more of memory of its own.
    /// Told, and nothing is answered: the crate has worked for about `steps` steps without asking anything that counts them. The
    /// Told, and nothing is answered: the crate is about to put through a value the substitutions of steps that are past
    /// tools/recursion-audit knows a function that checks the stack.)
    /// trace (no goal, no note, no definition that the text can name), and what it cannot read is a stop, which
    /// Two dimensions are equal, in the context as it is restricted. Section 2 has no row for it;
    /// Two fresh variables of `ty` convert (2.6), answered plainly; wrapped by
    /// type it is [`Sem::ext_lam`]). It abstracts a variable that [`Sem::fresh`] made; indices and
    /// type of a binder that is kept, names. That reads a spelling, and decides nothing by it: `Π (x : A). B` with x not
    /// type whose derived definitions were refused stops here with "rests on", and not before.
    /// type with one, which of its spellings is in hand decides the answer. **So the deciding code cannot
    /// type's own dimensions, 0 and 1 alone, no variable of Γ among them, and one that can never hold is
    /// type, or is a name that has one), and two copies of it are one head to conversion; it unfolds
    /// type.
    /// u: it comes from the scrutinee's type.
    /// Under a written motive column 0 is the matched value. No verdict of this crate's reads it.
    /// unless a tool has asked.
    /// unwinds, the declaration's task catches that, and the declaration is refused for a limit. It
    /// v IS a projection path, of one or more steps, on a live variable of Δ.
    /// v IS that live variable of Δ, up to η at functions and records.
    /// v: it comes from the constructor's target, and `Id` spells it first.
    /// value that it stands for: its slot's (3.5).
    /// value, and `body` names it. It is a builder: nothing is asked.
    /// values for the earlier parts. It is read off `Y.ap_c`'s declared type and never built anew:
    /// variable for which it puts nothing yet. It keeps its number, and its earlier puts stand first and as they stood: so what
    /// variable of Δ,** one of the crate's own binders; otherwise the answer is
    /// variables: no call is served. It is a reading for a check's sake, made after the leaf's own: it leaves no
    /// verdict reads it.
    /// What `f` binds or assumes ends with `f`.
    /// What `make` gives, a term that names nothing but Γ and may stand at the head of an application. It hangs on `which` and the levels alone, so an implementation may
    /// What a node generalizes (11.5).
    /// What a record's pattern may write at field k of a declared record (8.1). `label`: where it names that field, to be noted for an editor. As provided: any pattern.
    /// What conversion compares along the spine, each part with its type, in the spine's order: an application's argument,
    /// What each index of its target holds, as declared: one for each index.
    /// what it is stuck, or how, is not revealed. **A type with no head form refuses wherever its head
    /// What it puts, for which variable.
    /// What may be read of a data type's declaration (2.8), as data with no term in it. It goes
    /// What stopped the match first. Asked when nothing has stopped, it answers with an internal
    /// where a field's type depends on an earlier field, the part's type moves a side by `Prim.tr`.
    /// where a question would be asked for a refusal's sake alone, and nowhere else (19.4).
    /// Where the clause was copied at this name (4.6): the constructor of the case that the name catches here.
    /// wherever the members' own terms are looked through. So no verdict and no law hangs on it: the
    /// Whether `Below` and `rec_below` are (18.6, D2).
    /// Whether `no_confusion` and `ap_c` are derived for this shape (18.6, D2).
    /// Whether a constructor of some sort of its signature is one.
    /// Whether a debug build also makes those checks of the crate's own work that compute. They cost steps, and a
    /// Whether a type **that has no head form** is an inert neutral (2.3b): its head a live variable of Δ or an assumed
    /// Whether field `k` is in it.
    /// Whether it is a hypothesis that a case names, `(r → h)` (12.4), and no pattern's variable: it is matched at
    /// Whether it is a pretype: an entry at one stays (3.4, 1).
    /// Whether its signature is declared in `Type 0`, so that it lies there at all level arguments (9.5).
    /// Whether some constructor is a path constructor.
    /// Whether s̄ is empty, or holds projections alone (2.3d's Lemma V).
    /// Whether the declaration stands in a `mutual` signature.
    /// Whether the field is implicit: a pattern then gives it by name, or not at all (4.6).
    /// Whether the record's parameters are among it.
    /// Whether the two are one literal: a and b are both the constructor with no field.
    /// Whether this implementation can answer for 20.7's test ([`Check::TheLeaf`]), which a debug build makes at each leaf.
    /// Whether this is the second run of a refused declaration (18.2). It answers a question about
    /// Whether this run has each written clause stated from its text and confirmed (section 13: the oracle,
    /// Whether, and how, the field is recursive.
    /// Which case this copy of the clause covers (4.6): the places at which the clause has a name, a blank or nothing, each with
    /// Which check asks.
    /// Which clause.
    /// Which limit was met: only to be put into `Limit` (18.3).
    /// Which of a pattern's or a call's candidates is one of this type's constructors (4.6, 18.7):
    /// Which of its premises.
    /// Which telescope.
    /// which the implementation pads. With siblings, [`Sem::method_type`] takes a constructor of X or
    /// Whose body.
    /// Whose body.
    /// without going through the layers, or nothing. Either answer gives one verdict, but at a limit, and terms that convert. As provided: nothing.
    /// witness" implies "lives before").
    /// written out over the rest.
    /// X's DECLARED parameter telescope Φ, at levels: Φⱼ at values for the earlier parameters. A block
    /// x, if it is a variable; none for an assumed constant.
    /// X.
    /// Δ's LIVE binders, in the state's order: a variable's, each dimension of a cube
    /// κ, the motive's level (9.5).
    /// Λ, live and dead, in its order: each binder with its type; a dimension has none. Its length is the count that
    /// Ξ go over such binders as over any others.
    /// ρ: each listed entry to its copy.
    /// ℓ̄, from the head form of the scrutinee's type (9.5).
    ABlank,
    AbsurdSplit,
    AbsurdSubtree,
    all
    Ap(T::Con),
    ap,
    APattern,
    At(T::Con),
    Below,
    Below,
    Binder(T::Clo),
    Binder,
    Body,
    Call,
    Carrying,
    ClosedByShape(ClosedBy),
    Code(T::Con),
    Coercion,
    Cofibration(T::V),
    Coherence,
    Column,
    Component {
    Component(T::Field),
    Composite,
    Con {
    Con(T::Con, Kids<Place<T>>),
    Conversion,
    count,
    Cube(Vec<(T::Var, T::V)>),
    Data {
    Declared,
    Differs,
    Dimension,
    Eliminator,
    Emission,
    EntrySort,
    Eqs {
    Equation,
    Ext {
    Face,
    Field(T::Con, usize),
    Field(usize, Vec<T::Field>),
    Field,
    Fields {
    fn a_call_may_keep(&mut self) -> bool {
    fn a_face_check_waits(
    fn apart(&mut self, check: impl FnOnce(&mut Self)) {
    fn app(&mut self, f: Tm<Self>, args: Vec<Tm<Self>>) -> Tm<Self>;
    fn apply(&mut self, f: V<Self>, arg: V<Self>) -> Ask<V<Self>>;
    fn ascribe(&mut self, ty: Tm<Self>, t: Tm<Self>) -> Tm<Self>;
    fn assume(&mut self, face: Cof<Self>) -> Ask<bool>;
    fn bind(&mut self, puts: &[(Var<Self>, V<Self>)]) -> Rho<Self::T>;
    fn body(&mut self, leaf: Leaf<Self::T>) -> Ask<Tm<Self>>;
    fn carries_late(&mut self) {}
    fn checks_what_computes(&self) -> bool {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn compares_with_a_copy(&mut self, _does: bool) {}
    fn con(&mut self, c: Con<Self>, lv: &[Lv<Self>], ps: &[V<Self>], fields: &[V<Self>])
    fn con_target(
    fn con_tele(&mut self, c: Con<Self>, lv: &[Lv<Self>], ps: &[V<Self>]) -> Ask<ConTele<Self::T>>;
    fn con_tm(
    fn converts_plainly(&mut self, a: V<Self>, b: V<Self>, ty: V<Self>) -> Ask<bool>;
    fn copy(&mut self, seg: &Segment<Self::T>) -> Ask<Copied<Self::T>>;
    fn data_type(
    fn debug_check(&mut self, subject: Subject<V<Self>>, gone: &Segment<Self::T>) -> Ask<()> {
    fn debug_check_of(
    fn declared(&mut self, s: Sort<Self>, at: At<Self>) -> Ask<Rc<Declared<Self::T>>>;
    fn declared_by(&mut self, c: Con<Self>, at: At<Self>) -> Ask<Rc<Declared<Self::T>>>;
    fn derived(
    fn dims_equal(&mut self, a: V<Self>, b: V<Self>) -> Ask<bool>;
    fn drop(&mut self) {
    fn elim(
    fn eval(&mut self, t: &Tm<Self>) -> Ask<V<Self>>;
    fn ext(
    fn ext_app(&mut self, e: Tm<Self>, dims: Vec<Tm<Self>>) -> Tm<Self>;
    fn ext_apply(&mut self, e: V<Self>, dims: &[V<Self>]) -> Ask<V<Self>>;
    fn ext_at_plainly(&mut self, ty: V<Self>, dims: &[V<Self>], key: Key) -> Ask<ExtAt<Self::T>>;
    fn ext_lam(&mut self, dims: &[Var<Self>], body: Tm<Self>) -> Tm<Self>;
    fn fields_rest_on(&mut self, record: <Self::T as Types>::Record) -> Vec<FieldRests>;
    fn first_stop(&mut self) -> Stopped<Self::T>;
    fn fresh(&mut self, ty: V<Self>, hint: Hint<Self::T>) -> (Var<Self>, V<Self>);
    fn fresh_dims(&mut self, hints: &[Hint<Self::T>]) -> Vec<(Var<Self>, V<Self>)>;
    fn from(solved: Side) -> JForm {
    fn heads_at_once(&mut self, layers: &Layers<Self::T>, kappa: Lv<Self>) -> Tm<Self> {
    fn here(&self) -> Self::Here;
    fn holds(&mut self, bytes: usize) {
    fn id(&mut self, level: Lv<Self>, ty: Tm<Self>, a: Tm<Self>, b: Tm<Self>) -> Tm<Self>;
    fn id_type(&mut self, level: Lv<Self>, ty: V<Self>, a: V<Self>, b: V<Self>) -> V<Self>;
    fn in_a_trial(&mut self, trial: impl FnOnce(&mut Self)) {
    fn inst(&mut self, c: Clo<Self>, arg: V<Self>) -> Ask<V<Self>>;
    fn is_empty(&mut self, _y: WhyEntry<Self::T>) {}
    fn is_missing(&mut self, _case: FailedOf<Self>) {}
    fn j(
    fn label_of(&self, f: Field<Self>, k: usize) -> FieldLabel<Self::T> {
    fn lam(&mut self, x: Var<Self>, body: Tm<Self>) -> Tm<Self>;
    fn let_eliminator(
    fn let_go(&mut self, todo: &mut Vec<Place<T>>) {
    fn let_in(&mut self, x: Var<Self>, ty: Tm<Self>, value: Tm<Self>, body: Tm<Self>) -> Tm<Self>;
    fn lives_before_answered(
    fn lv_absorbs(&mut self, big: Lv<Self>, small: Lv<Self>) -> Ask<bool>;
    fn lv_join(&mut self, a: Lv<Self>, b: Lv<Self>) -> Lv<Self>;
    fn made_once(
    fn may_write(
    fn method_type(
    fn motives(&mut self, head: &ElimHead<Self::T>) -> Vec<Tm<Self>>;
    fn neutral_plainly(&mut self, v: Typed<V<Self>>, key: Key) -> Ask<Option<Neutral<Self::T>>>;
    fn one_element_plainly(&mut self, ty: V<Self>) -> Ask<bool>;
    fn pi(&mut self, x: Var<Self>, dom: Tm<Self>, cod: Tm<Self>) -> Tm<Self>;
    fn pi_dim(&mut self, x: Var<Self>, cod: Tm<Self>) -> Tm<Self>;
    fn probe_stack(&mut self);
    fn product(&mut self, parts: Vec<Tm<Self>>) -> Tm<Self>;
    fn proj(&mut self, t: Tm<Self>, f: Field<Self>) -> Tm<Self>;
    fn proj_nth(&mut self, t: Tm<Self>, n: usize) -> Tm<Self>;
    fn project(&mut self, v: V<Self>, f: Field<Self>) -> Ask<V<Self>>;
    fn put_in(&mut self, body: &Tm<Self>, puts: &[(Var<Self>, V<Self>)]) -> Ask<Tm<Self>> {
    fn quote(&mut self, v: V<Self>) -> Ask<Tm<Self>>;
    fn quote_type(&mut self, ty: V<Self>) -> Ask<Tm<Self>> {
    fn read_opaque(&mut self, _reading: Reading<Self::T>) -> Ask<Tm<Self>> {
    fn read_the_block(&mut self, _reading: Reading<Self::T>) -> Ask<()> {
    fn reading_no_body(&mut self, f: impl FnOnce(&mut Self)) {
    fn refl(&mut self) -> Tm<Self>;
    fn refl_at(&mut self, ty: V<Self>, a: V<Self>) -> V<Self>;
    fn renamed(&mut self, pairs: Vec<(Var<Self>, Var<Self>)>, body: Tm<Self>) -> Tm<Self>;
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R;
    fn seeking(&self) -> bool;
    fn shared(&mut self, term: Tm<Self>, ty: Tm<Self>) -> Ask<Tm<Self>> {
    fn shared_layers(&mut self, target: V<Self>, scrutinee: V<Self>) -> Option<Layers<Self::T>> {
    fn sigma(&mut self, parts: Vec<(Var<Self>, Tm<Self>)>) -> Tm<Self>;
    fn silent(&mut self, _check: Check, _clause: ClauseId, _why: Silent<FailedOf<Self>>) {}
    fn sort(&mut self, ty: V<Self>) -> Ask<SortOf<Lv<Self>>>;
    fn stands_for_what_is_owed(
    fn states_clauses(&self) -> bool {
    fn steps_beside(
    fn surely_free_of(&mut self, v: V<Self>, seg: &Segment<Self::T>, key: Key) -> bool;
    fn takes_steps(&mut self, steps: usize) {
    fn takes_the_case(&mut self, _clause: ClauseId, _covers: &Covers<Self::T>) -> Ask<()> {
    fn target_in_full(&mut self, c: Con<Self>, at: At<Self>) -> Ask<Vec<Place<Self::T>>> {
    fn tele_rest(&mut self, tele: &Tele<Self::T>, earlier: &[V<Self>]) -> Ask<V<Self>>;
    fn tele_type(&mut self, tele: &Tele<Self::T>, earlier: &[V<Self>]) -> Ask<V<Self>>;
    fn tests_leaves(&self) -> bool {
    fn the_faces_of_a_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
    fn the_function(&mut self, _of: FunctionId) -> Tm<Self> {
    fn to_confirm(
    fn tuple(&mut self, ty: V<Self>, fields: &[V<Self>]) -> V<Self>;
    fn tuple_tm(&mut self, fields: Vec<Tm<Self>>) -> Tm<Self>;
    fn turns_to_the_cases_of(&mut self, _c: Con<Self>) {}
    fn type_head_plainly(&mut self, ty: V<Self>, key: Key) -> Ask<TypeHead<Self::T>>;
    fn type_is_inert_plainly(&mut self, ty: V<Self>, key: Key) -> Ask<bool>;
    fn types_convert_plainly(&mut self, a: V<Self>, b: V<Self>) -> Ask<bool>;
    fn under(&mut self, v: V<Self>, rho: &Rho<Self::T>) -> Ask<V<Self>>;
    fn under_at_a_face(
    fn under_face(&mut self, face: Cof<Self>, rho: &Rho<Self::T>) -> Ask<Cof<Self>>;
    fn under_type(&mut self, ty: V<Self>, rho: &Rho<Self::T>) -> Ask<V<Self>> {
    fn unit(&mut self, lv: Lv<Self>) -> Tm<Self>;
    fn universe(&mut self, lv: Lv<Self>) -> Tm<Self>;
    fn value_head_plainly(&mut self, v: Typed<V<Self>>, key: Key) -> Ask<ValueHead<Self::T>>;
    fn var(&mut self, x: Var<Self>) -> Tm<Self>;
    fn witness_plainly(
    for k in 0..indices {
    Former,
    Goal,
    GoalHead,
    GoalSort,
    Guard,
    Heads,
    Host,
    Hypothesis(T::Var),
    Hypothesis,
    Ind,
    Index(T::Sort, usize),
    Index,
    Index,
    Indices {
    IndirectSlot,
    InsideACube,
    Invariant,
    Is(T::Con),
    J,
    JPrime,
    Kan(L),
    Leaf,
    Leaf,
    LeftOut,
    LeftOut,
    let mut all: Vec<Vec<usize>> = Vec::with_capacity(indices);
    levels,
    Like(T::Var),
    LocalElim,
    Lowering,
    Met(F),
    motive,
    motive_level,
    Mutual,
    Mutual,
    Neighbor(T::Con),
    NoConfusion,
    NoConfusionAt(T::Con),
    Nothing,
    Nothing,
    number: u64,
    OneElement,
    Open,
    Opening,
    Other {
    Other,
    OtherSide,
    Owed,
    Parameters {
    Parameters,
    Parameters,
    PathCon {
    PathConstructor,
    Pattern(T::At, ClauseId, PatVar),
    Pi {
    Pretype,
    Proof(T::V, T::Cof),
    ps,
    pub against: T::V,
    pub against: T::V,
    pub along_the_spine: Vec<Typed<T::V>>,
    pub ap: T::Tm,
    pub at: T::At,
    pub at_the_head: Option<T::Var>,
    pub below: Open,
    pub binders: usize,
    pub blanks: Vec<(T::At, T::Var)>,
    pub boundary: Vec<(T::Cof, T::V)>,
    pub catches: Option<T::Con>,
    pub check: Check,
    pub clause: ClauseId,
    pub clause: ClauseId,
    pub clause: ClauseId,
    pub con: T::Con,
    pub cons: Vec<ConDecl<T>>,
    pub copies: Segment<T>,
    pub count: T::V,
    pub covers: Covers<T>,
    pub dims: usize,
    pub dims: usize,
    pub entries: Vec<SegEntry<T>>,
    pub faces: Vec<(T::Cof, T::V)>,
    pub faces: Vec<FaceKind<T>>,
    pub family: T::V,
    pub fields: Tele<T>,
    pub fields: Vec<FieldDecl>,
    pub fn a_type(ty: V) -> Typed<V> {
    pub fn and(mut self, x: T::Var, value: T::V) -> Rho<T> {
    pub fn closed<S: Sem<T = T>>(&self, s: &mut S) -> Ask<(T::Tm, T::Tm)> {
    pub fn closed_under(mut self, fields: &[FieldDecl]) -> FieldSet {
    pub fn con(&self, c: T::Con) -> Option<(usize, &ConDecl<T>)> {
    pub fn empty() -> Segment<T> {
    pub fn fresh<S: Sem<T = T>>(s: &mut S, ty: T::V, hint: Hint<T>) -> Bound<T> {
    pub fn has(&self, k: usize) -> bool {
    pub fn is_pretype(&self) -> bool {
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
    pub fn mutual(&self) -> bool {
    pub fn names(&self) -> FieldSet {
    pub fn new(puts: Vec<(T::Var, T::V)>) -> Rho<T> {
    pub fn new(rule: Rule, premise: Premise) -> Asked {
    pub fn none() -> FieldSet {
    pub fn number(&self) -> u64 {
    pub fn numbered(puts: Vec<(T::Var, T::V)>, number: u64) -> Rho<T> {
    pub fn of(fields: impl IntoIterator<Item = usize>) -> FieldSet {
    pub fn other(self) -> Side {
    pub fn pick(&self, candidates: &[T::Con]) -> Option<(usize, usize, &ConDecl<T>)> {
    pub fn picks(&self, position: usize, candidates: &[T::Con]) -> Option<usize> {
    pub fn puts(&self) -> &[(T::Var, T::V)] {
    pub fn ty(&self) -> V {
    pub fn typed(&self) -> Typed<T::V> {
    pub fn with(mut self, other: &FieldSet) -> FieldSet {
    pub hypothesis: bool,
    pub id: T::Tm,
    pub implicit: bool,
    pub in_type_zero: bool,
    pub indices: usize,
    pub lambda: Vec<T::Var>,
    pub left_out: Vec<T::Var>,
    pub len: usize,
    pub levels: Vec<T::Lv>,
    pub live: Vec<T::Var>,
    pub member: usize,
    pub motive: T::Tm,
    pub motive_level: T::Lv,
    pub name: PatVar,
    pub names: FieldSet,
    pub names: Vec<LeafName<T>>,
    pub names: Vec<LeafName<T>>,
    pub no_confusion: Open,
    pub nodes: Nodes<T>,
    pub nth: usize,
    pub of: TeleOf<T>,
    pub on_fields: Vec<usize>,
    pub on_parameters: bool,
    pub over: Vec<(T::Var, Option<T::V>)>,
    pub own: Option<T::Var>,
    pub path_constructors: bool,
    pub paths_in_the_signature: bool,
    pub plain: Vec<T::Var>,
    pub premise: Premise,
    pub projections_only: bool,
    pub ps: Vec<T::Tm>,
    pub recursive: Option<Recursive>,
    pub rests_on: Vec<Vec<usize>>,
    pub rho: Rho<T>,
    pub rule: Rule,
    pub same: bool,
    pub scrutinee: T::V,
    pub siblings: Vec<(T::Sort, T::Tm)>,
    pub signature: Vec<T::Sort>,
    pub sort: T::Sort,
    pub target: T::V,
    pub target: Vec<Place<T>>,
    pub ty: Option<T::V>,
    pub ty: T::V,
    pub ty: V,
    pub value: T::V,
    pub value: T::V,
    pub value: V,
    pub var: T::Var,
    puts: Vec<(T::Var, T::V)>,
    Question,
    Reach,
    Reading,
    Rec,
    RecBelow,
    Record {
    Record(Kids<(T::Field, Place<T>)>),
    Record(T::V),
    Record,
    Refute,
    Root,
    same
    Scrutinee,
    scrutinee,
    Search,
    siblings
    Solution,
    sort,
    Split,
    Stands,
    Statement,
    Stays,
    Stays,
    Stuck,
    Subtype,
    Target,
    target,
    Term(T::V),
    TheClause,
    TheLeaf,
    TooLong(usize),
    type At: Copy;
    type Clo: Copy;
    type Cof: Copy;
    type Con: Copy + Eq;
    type Field: Copy + Eq;
    type Here: Clone;
    type Kernel;
    type Limit: Copy;
    type Lv: Copy;
    type Meta: Copy;
    type Record: Copy + Eq;
    type Sort: Copy + Eq;
    type T: Types;
    type Tm: Clone;
    type V: Copy;
    type Var: Copy + Eq;
    Type(V),
    Type,
    TypeHead,
    Universe,
    Value(Typed<V>),
    ValueHead,
    Variable(Bound<T>),
    Variable(T::Var),
    Walk,
    Wall,
    Witness,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, PartialEq, Eq, Debug, Default)]
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 19.2: what the judgments answer
// 19.4: what the constructions take and give
// 19.5: declared facts are plain data
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! **The operations of section 13 and of 20.7** are all provided. They serve two checks of antt's own work, neither of which
//! [`Sem::apart`], [`Sem::the_function`], [`Sem::read_opaque`], [`Sem::put_in`], [`Sem::to_confirm`] and [`Sem::silent`] are asked only
//! [`Sem::first_stop`] (19.7).
//! Everything that this crate learns of a core term, it learns by an operation of [`Sem`]. The
//! operations come in five kinds: the judgments (19.2), which answer; the constructions (19.4),
//! refuses a text ([`crate::statement`]): [`Sem::states_clauses`] and [`Sem::tests_leaves`] say which is made;
//! The seal: the trait [`Sem`], and the plain data that crosses it (sections 2 and 19).
//! where one is. [`Sem::read_the_block`] alone is of the language.
//! which build values from values and answer nothing; the declared facts (19.5), which are data
//! with no term in them; the builders (19.6), which write a term that nobody here can read; and
///
///
/// 2.3b's head form, `ne x s̄`: the value's weak head normal form is a neutral whose head x is a live variable of Δ or an
/// [`Sem::bind`] or [`Sem::copy`] and hands it to [`Sem::under`]. [`Rho::new`] is for the
/// [`Sem::read_the_block`].
/// [`Sem`], and takes data at `S::T`. The two are apart because the real implementation of [`Sem`]
/// `S`'s [`Types::At`].
/// `S`'s [`Types::Clo`].
/// `S`'s [`Types::Cof`].
/// `S`'s [`Types::Con`].
/// `S`'s [`Types::Field`].
/// `S`'s [`Types::Lv`].
/// `S`'s [`Types::Sort`].
/// `S`'s [`Types::Tm`].
/// `S`'s [`Types::V`].
/// `S`'s [`Types::Var`].
/// `Γ , Λ , each slot x ≔ σx , f̄ ⊢ e ⇐ T[p̄σ]`. For Λ read the leaf's Δ at 20.7's test, and the Δ of the absurd split at
/// A binder that [`Sem::fresh`] made: its identity, itself as a value, and its type.
/// A clause's question (13.7): whether `λ Λ. refl` has the type `Π Λ. id`, the block's functions being the admitted
/// A clone has no number: two substitutions of one number would be taken for one, and each can grow by itself ([`Rho::and`]).
/// A constructor at levels and parameters ([`Sem::con_tele`]).
/// A declared telescope at parameters: which one it is, said by data. Its entries' types are asked
/// A derived definition of a data type (9.6, 18.6 D1).
/// A list of entries in Δ's order: what the asking rule binds again, less what stays and less what
/// A name of a clause at its leaf, with what it stands for (9.7).
/// A premise of a rule, by what it asks (18.3).
/// A rule that asks a judgment, by its name and never by its number (18.3, rule C, 5).
/// A set of a constructor's fields, by position.
/// A side of an equation (3.6, 7.0). Never "left" or "right".
/// A substitution: the identity but at the variables listed. Deciding code makes one by
/// A value with its type (2.1: the deciding code holds a core term only so).
/// After the first stop of a match, every operation that returns an [`Ask`] stops again (19.7).
/// After what a new binder is to be named (9.3, 20.5). No verdict reads a name.
/// An entry of a [`Segment`].
/// An extension type opened at dimensions ([`crate::judge::opened`]).
/// and σ keep it (2.9).
/// any head. With an extension application in the spine, an unstable head (a `coe`, `hcom`, `cap`, `vproj` or `out_s` on a
/// assumed constant (a declared axiom: a definition that only stands by its signature, because it has holes, is none: to fill
/// back from inside a body (19.8): a `Nodes<Judge<'e>>` could not be handed to a `Judge<'s>`. A
/// call's argument).
/// change to the code that uses one.
/// definitions. It comes OPEN, over Λ's binders.
/// Every answer must be invariant under conversion of the arguments, and every yes preserved by
/// Every DATA type of this crate is generic over the family; every FUNCTION is generic over
/// family is implemented by a marker that holds no loan, and both have the same one. The seal holds:
/// For each of `indices` positions k, in order, the earlier ones that its declared type names, and those on which these rest. `names(k, j)`: k's type names the variable of position j.
/// Freed by a loop ([`Kids`]): a declared target nests as deep as the declaration writes it.
/// holds the elaborator on loan, and so has a lifetime that is shorter wherever the elaborator calls
/// How a field is recursive (11.2): its type ends in X, or in a sort of X's signature.
/// implementation, so that what a `Rho` holds can grow (a prepared environment, say) without a
/// In section 13, which stage was at work when a limit was met (18.3, `Limit`).
/// it chooses what stands for each entry (a fresh binder with its own [`Hint`], a projection, a
/// neutral) or a variable of Γ at the head there is no such form. σ does not touch x, and no frame can fire: so conversion
/// of the shape, or of a host's word, not of whether a derivation was refused.
/// On what the declared type of a record's field rests (5.4): what it names, and what those fields rest on.
/// one at a time, each at values for the earlier entries, by [`Sem::tele_type`]; so whoever walks
/// parameters, by the implementation. Neither conversion nor a substitution for Γ changes it.
/// parametricity is over these types.
/// read for it.
/// See [`Leaf::covers`].
/// substitution (2.9, 19.2). All the judgments are read-only: none solves a metavariable (16.4).
/// The family of types that cross the interface (19.1): the associated types alone.
/// The head form of a type (2.2, 19.2). It reveals the former, and its parts as values.
/// The head form of an element at a type (2.3, 19.2).
/// the hole is an instance in all but name), and whose spine s̄ holds applications, projections and eliminations only: no frame that can fire on
/// The interface between this crate and the one file that sees a term (19.1).
/// The kind of a face (14.1). It is fixed when the cube is made, and a copy keeps it; no value is
/// The rule and the premise that was being asked (18.3, 19.7).
/// The sort of a type (2.5, 15.1).
/// The sort, its levels, `ps` and the motive: made once for each split (19.6).
/// the step leaves out (6.3). It need not be all of a final segment (19.4).
/// The witness's clients on a verdict's path (17.3).
/// What [`Sem::a_face_check_waits`] answers of a face check whose conversion has stopped (16.6 (b)).
/// What [`Sem::body`] hands to the elaborator (9.7, 19.8).
/// What [`Sem::copy`] gives: the substitution, and the copies themselves.
/// What [`Sem::read_opaque`] and [`Sem::read_the_block`] hand to the elaborator (13.6):
/// What a question of dependence is asked of (6.2): a type, or a value with its type.
/// What a record's pattern may write at a field of a declared record (8.1).
/// What a target place holds, as declared (3.6, 19.5).
/// What a Π binds (2.5: the sort of a binder).
/// What an operation that can stop gives back (19.7). The only use of a [`Stop`] is `?`.
/// What may be read of a constructor's declaration (19.5).
/// What may be read of a data type's declaration (2.8, 19.5): read off it once, at generic
/// What may be read of a field's declaration (19.5).
/// What the lowering makes for a constructor of an indexed family (7.3).
/// What two literals share (7.12): the target's side is `cⁿ target`, the scrutinee's `cⁿ scrutinee`.
/// Whether a family of derived definitions is there for a declaration's shape (18.6, D2): a fact
/// Which declared telescope a [`Tele`] is.
/// Which of `Id`'s two eliminators (9.1).
/// Which of the two checks of a clause ([`crate::statement`]).
/// Why a check says nothing of a clause ([`Sem::silent`]). `F` is the implementation's [`FailedOf`].
/// Why a shape has no such definition (18.3, `NoBelow`; 18.6's table).
clone_struct!(ConTele { fields, dims });
clone_struct!(ElimHead {
clone_struct!(Layers {
clone_struct!(Segment { entries });
clone_struct!(Tele { of, len });
copy_type!(AtAFamily);
copy_type!(Bound);
copy_type!(Derived);
copy_type!(Dom);
copy_type!(FaceKind);
copy_type!(Hint);
copy_type!(LeafName);
impl Asked {
impl FieldSet {
impl From<Side> for JForm {
impl Side {
impl<L> SortOf<L> {
impl<T: Types> Bound<T> {
impl<T: Types> Clone for Place<T> {
impl<T: Types> Clone for Rho<T> {
impl<T: Types> Clone for SegEntry<T> {
impl<T: Types> Clone for TeleOf<T> {
impl<T: Types> Declared<T> {
impl<T: Types> Drop for Place<T> {
impl<T: Types> Place<T> {
impl<T: Types> Question<T> {
impl<T: Types> Rho<T> {
impl<T: Types> Segment<T> {
impl<V: Copy> Subject<V> {
impl<V: Copy> Typed<V> {
pub enum AtAFamily<T: Types> {
pub enum Check {
pub enum Client {
pub enum ClosedBy {
pub enum Derived<T: Types> {
pub enum Dom<T: Types> {
pub enum FaceKind<T: Types> {
pub enum Hint<T: Types> {
pub enum JForm {
pub enum MayWrite {
pub enum Open {
pub enum Place<T: Types> {
pub enum Premise {
pub enum Rule {
pub enum SegEntry<T: Types> {
pub enum Side {
pub enum Silent<F> {
pub enum SortOf<L> {
pub enum Stage {
pub enum Subject<V> {
pub enum TeleOf<T: Types> {
pub enum TypeHead<T: Types> {
pub enum ValueHead<T: Types> {
pub enum Waited {
pub fn rests_on(indices: usize, mut names: impl FnMut(usize, usize) -> bool) -> Vec<Vec<usize>> {
pub struct Asked {
pub struct Bound<T: Types> {
pub struct ConDecl<T: Types> {
pub struct ConTele<T: Types> {
pub struct Copied<T: Types> {
pub struct Declared<T: Types> {
pub struct ElimHead<T: Types> {
pub struct ExtAt<T: Types> {
pub struct FieldDecl {
pub struct FieldRests {
pub struct FieldSet(BTreeSet<usize>);
pub struct Layers<T: Types> {
pub struct Leaf<T: Types> {
pub struct LeafName<T: Types> {
pub struct Neutral<T: Types> {
pub struct Question<T: Types> {
pub struct Reading<T: Types> {
pub struct Recursive {
pub struct Rho<T: Types> {
pub struct Segment<T: Types> {
pub struct Tele<T: Types> {
pub struct Typed<V> {
pub trait Sem: Sized {
pub trait Types {
pub type Ask<T> = Result<T, Stop>;
pub type At<S> = <<S as Sem>::T as Types>::At;
pub type Clo<S> = <<S as Sem>::T as Types>::Clo;
pub type Cof<S> = <<S as Sem>::T as Types>::Cof;
pub type Con<S> = <<S as Sem>::T as Types>::Con;
pub type Covers<T> = Vec<(PatPlace<T>, Option<<T as Types>::Con>)>;
pub type Field<S> = <<S as Sem>::T as Types>::Field;
pub type Lv<S> = <<S as Sem>::T as Types>::Lv;
pub type Sort<S> = <<S as Sem>::T as Types>::Sort;
pub type Tm<S> = <<S as Sem>::T as Types>::Tm;
pub type V<S> = <<S as Sem>::T as Types>::V;
pub type Var<S> = <<S as Sem>::T as Types>::Var;
use crate::judge::Key;
use crate::state::Nodes;
use crate::stop::{Stop, Stopped};
use crate::text::{ClauseId, FieldLabel, FunctionId, Kids, PatPlace, PatVar};
use crate::why::{FailedOf, WhyEntry};
use std::collections::BTreeSet;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
});
