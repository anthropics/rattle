














































                        return Ok(went);
                    (Reads::Rigid, ne.at_the_head)
                    _ => ControlFlow::Continue(()),
                    earlier.push(value);
                    earlier.push(value);
                    if went.is_break() {
                    let cod = s.inst(cod, x)?;
                    let ty = s.inst(cod, x)?;
                    let ty = s.tele_type(&tele, &earlier)?;
                    let ty = s.tele_type(tele, &earlier)?;
                    let value = s.apply(t.value, x)?;
                    let value = s.project(t.value, *f)?;
                    let value = s.project(t.value, f)?;
                    let went = each_part(s, st, Typed { value, ty }, path, see)?;
                    path.pop();
                    path.push(*f);
                    reading.read(s, Typed { value, ty })
                    reading.read_a_type(s, cod)
                    return Ok(no);
                    return Ok(Ok(Shut { t }));
                    return self.find(s, y);
                    return self.find(s, y);
                    self.find(s, x)?;
                    self.read(s, Typed { value, ty })?;
                    Some(y) if y != w && in_question.contains(&y) => ControlFlow::Break(()),
                    }
                (Reads::Rigid, None)
                ..
                .asked(s, declared, Premise::Declared, t)?
                .is_break()
                .path_constructors
                break;
                cod,
                cod,
                continue;
                could_be: z,
                declared: Some((_, ps)),
                dom: Dom::Term(dom),
                dom: Dom::Term(dom),
                Err(more) => more,
                for f in fields {
                for f in fields {
                former => self.read_a_former(s, former),
                free: free.first().copied(),
                if holds_before(s, *part, z, &from_z_on)?.is_some() {
                if let Some(x) = neutral.at_the_head {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                if no.is_some() {
                leaves.enter(TargetStep::Con(con, i));
                leaves.leave();
                let mut earlier = Vec::new();
                let mut earlier = Vec::new();
                let no = read_down(s, leaves, field, at)?;
                None => (Reads::Free, None),
                Ok(())
                Ok(_) => return Ok(None),
                return leaves.no(s, t);
                return leaves.no(s, t);
                return Ok(());
                return Ok(ControlFlow::Continue(()));
                return Ok(no);
                ruled_out = true;
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                self.joined.pop();
                self.joined.push(x);
                self.read_a_type(s, dom)?;
                self.read_all(s, indices)
                self.read_all(s, neutral.along_the_spine)
                self.read_all(s, ps)?;
                Some(ne) => (Reads::Free, ne.at_the_head),
                Some(ne) if !ne.projections_only || ne.at_the_head.is_none() => {
                TypeHead::Stuck => self.read_by_its_head(s, t.value, &firm),
                || each_part(s, st, a, &mut Vec::new(), &mut |part| match part.on {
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
                })?
            !reading.found.is_empty()
            !reading.found.is_empty()
            .expect("what is in question is a variable");
            .st
            .variable(y)
            // a declared record type: its parameters.
            // a × type: each field's type, under fresh variables for the earlier fields.
            // A ⇓ record: row 3 first: if t IS y, or a component of y, that is all; else each field at its type. (Row 3 must
            // A ⇓ Type ℓ, and t has a head form. (A type that has one IS no variable, so row 3 does not come first.)
            // A ⇓ Π from a Kan type, which "firm" has asked: row 3; else t x at C[x], x fresh.
            // Another former: the reading stops.
            // come first for the cost's sake alone: the fields of y would each find y again, through the whole tree of a nested
            // con c ā: each field at its type.
            // data X ps ē: ps and ē, at the declared types.
            // ne x s̄: x, if it is a variable; then what conversion compares along the spine.
            // record's fields, for as long as the copy cannot shrink.)
            // var y, comp y π: y.
            // Π (x : B). C: B, then C under a fresh x.
            // σ can change it: the reading stops.
            _ => match neutral_of_a_part(s, t.value, &more_than_one)? {
            _ => Ok(()),
            _ => self.read_by_its_head(s, t.value, &firm),
            before: w,
            continue;
            continue;
            ControlFlow::Continue(())
            ControlFlow::Continue(())
            copied = st.segment(&keys);
            earlier.push(value);
            earlier.push(x);
            Err(more) => more,
            Err(no) => return Ok(Err((*x, no))),
            for (i, field) in fields.into_iter().enumerate() {
            for part in &free {
            free.push(part.value);
            from: from.clone(),
            Hanging::Con(fields) => self.read_all(s, fields),
            Hanging::Is(y) => self.find(s, y),
            Hanging::Neutral(neutral) => {
            Hanging::Other => Ok(()),
            Head::Other
            if holds(s, Subject::Type(entry.bound.ty), self.w, &from)?.is_none() {
            if holds(s, Subject::Value(*part), z, &copied)?.is_some() {
            if joins {
            if joins {
            if leaves
            if no.is_some() {
            if self.left.contains(x) {
            keys.push(x.bound.var);
            leaves.enter(TargetStep::Field(*f));
            leaves.leave();
            let declared = s.declared(sort, at);
            let entry = self.st.variable(*x).expect("what is found is a variable");
            let from = self.all_but(&left[..k]);
            let from_z_on = whole_from(st, z);
            let no = read_down(s, leaves, Typed { value, ty }, at)?;
            let one = one_element(s, of);
            let ty = leaves.asked(s, ty, Premise::Index, t)?;
            let ty = s.tele_type(tele, &earlier);
            let TypeHead::Data { sort, .. } = head else {
            let value = leaves.asked(s, value, Premise::Index, t)?;
            let value = s.project(t.value, *f);
            let went = go_on(self, s, x.value);
            let x = Bound::fresh(s, ty, hint);
            match leaves.asked(s, one, Premise::Index, t)? {
            names.push((y, front));
            None => !st.is_dead(z.bound.var) && could_have_components(s, z.bound.ty)?,
            None => (Reads::Rigid, Some(of)),
            Ok(_) => return Ok(ControlFlow::Continue(())),
            Ok(None)
            Ok(yes) => yeses.push(yes),
            reading.read(s, a)?;
            reading.read_a_type(s, ty)?;
            reading.read_the_fields(s, tele, earlier)
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(Err(NotShut {
            return self.st.copy_from(self.w, self.q, left);
            SegEntry::Cube(_) => None,
            SegEntry::Cube(dims) => dims[0].0,
            SegEntry::Variable(b) => b.var,
            SegEntry::Variable(b) => Some(b.var),
            self.read(s, part)?;
            self.read_at_level(s, ty, level)?;
            Some(front) => (Reads::Names(of, front.to_vec()), Some(of)),
            Some(y) => z.bound.var == y,
            SortOf::Kan(level) => self.read_at_level(s, ty, level),
            SortOf::Pretype => Ok(()),
            subject: Subject::Value(t),
            TypeHead::Data { ps, indices, .. } => {
            TypeHead::Pi {
            TypeHead::Pi {
            TypeHead::Record {
            TypeHead::Record { fields, tele, .. } => {
            TypeHead::Record { fields, tele, .. } if !fields.is_empty() => {
            TypeHead::Record { tele, .. } => self.read_the_fields(s, &tele, Vec::new()),
            TypeHead::Universe => match type_head_or_none(s, t.value)?.0 {
            TypeHead::Universe if !matches!(type_head_or_none(s, t.value)?.0, TypeHead::Stuck) => {
            went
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
            } => self.read_all(s, ps),
            } => {
            } => {
            }));
            },
            },
            };
        &mut self,
        &self,
        .collect()
        .collect();
        .collect();
        .delta
        .entries
        .expect("w is live (3.4)");
        .filter(|x| st.position(*x).is_some_and(|at_x| at_x < at_q) && st.variable(*x).is_some())
        .filter_map(|entry| match entry {
        .iter()
        .iter()
        .map(|entry| match entry {
        .position(|entry| keys.contains(&entry.key()))
        // (In a statement a binder of Λ can be dead, 13.2: that is no live variable of Δ.)
        // (what is movable stands at a Kan type: 3.4)
        // 3. A constructor of a data type with no path constructor: go on at each argument.
        // 4. A bare variable, or a projection path on one, that a leaf may be.
        // 5. Any other leaf.
        // answer: by Lemma H a part that hangs on an entry that the copy takes cannot say yes, so nothing that is still in
        // It goes as deep as a value does.
        // It goes as deep as the type has fields.
        // question is lost below a yes; and a no refuses nothing: the reading goes on.
        // Row 1, asked as a guard asks: t lives before w under the copy. It only ever STOPS the reading, and changes no
        // Row 2: A is not firm: the part may stop counting at σ.
        answer
        answer: Ask<R>,
        any_will_do: false,
        any_will_do: false,
        any_will_do: true,
        by,
        copies,
        Elements::MoreThanOne(more) => more,
        Elements::MoreThanOne(more) => more,
        Elements::NotAsked(of) => match one_element(s, of)? {
        Elements::NotAsked(of) => {
        for (k, x) in left.iter().enumerate() {
        for f in fields {
        for part in &free {
        for part in parts {
        found.extend(named);
        found: Vec::new(),
        found: Vec::new(),
        found: Vec::new(),
        from
        from.entries.extend(joined);
        go_on: impl FnOnce(&mut Self, &mut S, V<S>) -> Ask<()>,
        Hanging::Con(_) => true,
        Hanging::Is(_) | Hanging::Other => false,
        Hanging::Neutral(neutral) => !neutral.projections_only,
        Head::Component { of, path: whole } => match whole.strip_suffix(&path[..]) {
        Head::Con { .. } => (Reads::Rigid, None),
        Head::Con { con, fields } => {
        Head::Other => match &ty_head {
        Head::Variable(_) | Head::Component { .. } | Head::Other => leaves.no(s, t),
        Head::Variable(x) | Head::Component { of: x, .. } if leaves.may_name(x) => Ok(None),
        Head::Variable(y) => (Reads::Rigid, Some(y)),
        Head::Variable(y) if path.is_empty() => (Reads::Names(y, Vec::new()), Some(y)),
        Head::Variable(y) | Head::Component { of: y, .. } if st.position(y).is_none() => {
        hint: Hint<S::T>,
        if !in_question {
        if !ruled_out {
        if !self.in_question.contains(&y) || self.found.contains(&y) {
        if among.is_empty() || !names(&among) {
        if earlier.len() == tele.len {
        if holds(s, Subject::Type(x.bound.ty), z, &copied)?.is_none() {
        if holds(s, Subject::Value(t), self.w, &self.copied())?.is_some() {
        if let SortOf::Kan(level) = sort {
        if self.any_will_do && !self.found.is_empty() {
        if self.any_will_do {
        if self.q.is_some() {
        if std::mem::take(&mut first) {
        in_question: among,
        in_question: between(st, w, q, left),
        in_question: in_question.clone(),
        joined: Vec::new(),
        joined: Vec::new(),
        joined: Vec::new(),
        known => known,
        left,
        left,
        left.extend(st.copies_of(node));
        left.sort_by_key(|x| self.st.position(*x));
        left: &[],
        let (ty, sort) = (entry.bound.ty, entry.sort);
        let copied = what_hangs_on(s, st, z)?;
        let entry = self
        let entry = st.variable(*x).expect("what is left out is a variable");
        let Entry::Variable(x) = entry else { continue };
        let Entry::Variable(z) = entry else { continue };
        let from = st.copy_from(w, Some(q), &left[..k]);
        let in_question = match named {
        let joined = self.joined.iter().copied().map(SegEntry::Variable);
        let joins = holds(s, Subject::Type(ty), self.w, &self.copied())?.is_none();
        let keys = self.st.delta.iter().map(Entry::key);
        let mut earlier = Vec::new();
        let mut from = self.of_delta.clone();
        let mut left: Vec<Var<S>> = self.left.iter().chain(&self.found).copied().collect();
        let mut names = |these: &[Var<S>]| !s.surely_free_of(v, &st.segment(these), Key(()));
        let mut ruled_out = false;
        let named: Vec<Var<S>> = among.extract_if(.., |x| names(&[*x])).collect();
        let rest: Vec<Var<S>> = keys.filter(|x| !left.contains(x)).collect();
        let Some((firm, ty_head)) = firm(s, t.ty)? else {
        let ty = s.eval(&universe)?;
        let ty = s.tele_type(tele, &earlier)?;
        let universe = s.universe(level);
        let z = z.bound.var;
        match former {
        match s.sort(ty)? {
        match super::ask(s, Subject::Type(entry.bound.ty), w, by, &from)? {
        match ty_head {
        match value_head_for_hanging(s, t, at)? {
        None => Ok(LivesBefore {
        of_delta: copied.clone(),
        of_delta: Segment::empty(),
        of_delta: under.from().clone(),
        Ok(())
        Ok(())
        Ok(holds_before(s, t, self.w, &self.wider)?.is_some())
        Ok(lives_before(s, leaf, self.w, self.by, &self.wider)?.err())
        on,
        premise: Premise,
        q: None,
        q: Some(q),
        q: Some(q),
        reads,
        Reads::Free => {
        Reads::Names(y, front) => {
        Reads::Rigid => ControlFlow::Break(()),
        return Ok(None);
        return Ok(None);
        return Ok(Ok(Shut { t }));
        return Ok(true);
        return Ok(Vec::new());
        s.probe_stack();
        s.probe_stack();
        s.scope(|s| {
        s: &mut S,
        s: &mut S,
        self.beneath(s, ty, Hint::Nothing, |reading, s, x| {
        self.copies.contains(&x)
        self.found.push(y);
        self.narrow(s)
        self.of_delta = self.all_but(&left);
        self.read(s, Typed { value, ty })
        self.read_a_type(s, ty)?;
        self.st.segment(&rest)
        Side::Scrutinee => st.block(equation, Some(w)),
        Side::Target => Vec::new(),
        Some(no) => Err(no),
        st,
        st,
        st,
        Subject::Type(ty) => reading.read_a_type(s, ty)?,
        Subject::Type(ty) => {
        Subject::Value(a) => {
        Subject::Value(t) => reading.read(s, t)?,
        t: Typed<V<S>>,
        todo.extend(named.iter().filter_map(|x| Some(st.variable(*x)?.bound.ty)));
        ty: at.ty(),
        ty: V<S>,
        unreachable!("w and q are live (3.4)")
        value: a,
        value: t,
        w,
        w,
        w,
        w: st.delta[0].key(),
        wider: whole_from(st, st.delta[first].key()),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        },
        },
        },
        };
        };
    (st.movable_after(at_w, left).into_iter())
    ) -> Ask<()> {
    ) -> Result<R, Self::Stopped>;
    // (At a type with NO head form the reading goes on, to steps 4 and 5. 2.2's law is about whoever asks a head form
    // 1. A "no" here refuses nothing yet: the reading goes on.
    // 1a. The type has one element: every term of it converts with every variable of it, so the part's value tells
    // 2. The type's head form is a record type: go on at each field.
    // at parameters and at earlier parts. (As at 7.1, it is not asked at a data type or a universe, which have no η.)
    // copy that skipped it would not be a well-typed substitution; a copy of a final segment always is one (6.1).
    // in order to split, open or recurse at that type; here it is asked only to know whether to go down. An index at a
    // It goes as deep as a type does.
    // It goes as deep as a value does.
    // nothing, and is not read (2.3). What the TYPE hangs on has been read already: it is a declared telescope's type
    // stays and any entry that stands between a copy of Σ° and w. Such an entry can be typed over the copy, so a
    // The wider copy is a whole final segment of Δ: everything from the first of those entries on, including what
    // type variable is such a part. Only "IS a variable that may be named" says yes there, and an instance keeps it.)
    ///
    ///
    /// (18.5): there is no bound of its own, and no silent stop.
    /// **The copy shrinks only if 6.3's premise holds of what is then left out,** asked as a guard asks: the type of each
    /// **x joins row 1's copy, while its scope lasts, unless its type lives before w under that copy.** Left alone at a type
    /// a copy leaves alone, asked as a guard asks. Its no only widens the copy, and so only moves where the reading stops,
    /// A Kan type, read as a value of its universe. At a pretype the reading stops.
    /// A live variable of Δ that no part rules out: for all that the parts tell, t becomes it, or a component of it, at an
    /// A stop goes up as it came: the step that asked settles it.
    /// All of Δ from the first entry on that ρ_w copies or that is of Σ°.
    /// An answer to one of the walk's own questions, asked about `t` (19.7).
    /// closure: the type read as a value of a universe).
    /// D. (Of what stays, and of what the step leaves out already, the step has had the yes under its own, wider copy, and a
    /// found, the next part stops the reading, and the rest of a, however large, is never gone through.
    /// Goes on beneath a fresh binder x at `ty`. A fresh x is no entry of Δ, and counts for nothing.
    /// instance. Where more than one is left, the first in Δ's order.
    /// is the same; were it a yes, the leaf would live before w, as at step 1.
    /// member, in Δ's order, lives before w, with the copy leaving out the earlier ones. Without it the narrower copy is no
    /// never D (Lemma H, as at row 1).
    /// Of nothing: with this part where it stands, t answers neither `var` nor `comp` at any σ.
    /// Of this variable alone, and at this path π' alone: the part, which stands at ρ, IS its component `.π'ρ`.
    /// Of Δ, what row 1's copy takes: the step's copy, less what has been found ([`Reading::narrow`]).
    /// R(t : A), read top down by head forms (2.3c). Each part that is read asks judgments, which spend the task's steps
    /// Rows 3 and 10 to 13: at a type with no η, by t's own head form.
    /// Rows 6 to 9: a type that has a head form, read as a value of a universe.
    /// See [`Leaves::enter`].
    /// Step 1's question, which the walk has just asked of this same leaf and had answered no, asked again
    /// Step 1: the part names nothing that matters, however it is spelled: it is read no further.
    /// Step 4: the leaf IS x, or a projection path on x: whether x is one that a leaf may be.
    /// Step 5: any other leaf. None: it is no "no" after all.
    /// that entry's type, and so its copy never shrinks.
    /// that hangs on a copied y, it would make the copy ill typed: `c {y} x` would go to `c {y'} x`. It is 6.1's premise on what
    /// The equation in hand; with none, all of Δ is copied but what is left out.
    /// The first part that an instance can change, at its type; none if every part names `could_be`.
    /// The live variable of Δ that the part IS, or is a component of, or is a neutral on (2.3b), if there is one.
    /// The members of D so far, in the order in which they were found.
    /// The part, at its type.
    /// The reading has come to y. If y is in question it is a member of D, and so is all that its type hangs on (6.3's
    /// The reading is asked only WHETHER it finds an entry ([`hangs_past`]): it ends at its first find, with no closure over
    /// the reading stops, never D (Lemma H, as at row 1); whether the STEP's premise on D holds is asked by the step, of all of
    /// The reading's own fresh binders that row 1's copy takes as well, while their scopes last ([`Reading::beneath`]).
    /// The step's copy, with `left` left out.
    /// The walk goes down into a part, and comes back up: for a caller that tells where a leaf stands.
    /// through [`lives_before`], whose no carries the refusal's words (19.4). It is one question, so the answer
    /// well-typed substitution (y : F n, F of Γ, with n not yet found). At a no the copy stays as it was. That only moves where
    /// What a leaf's "no" is.
    /// What a stop becomes: the stop itself, or the refusal that it makes where it is settled at once.
    /// What has been found is no longer in question, so row 1's copy need not take it: once every entry that a needs has been
    /// What row 1's copy takes.
    /// What the step leaves out already.
    /// yes under a wider copy gives one under a narrower: 6.3.)
    /// Ξ₁.
    /// σ can change the part.
    a: V<S>,
    AllStay, Elements, Firm, Hanging, HangsPast, Head, Key, LivesBefore, NoEta, NotBefore, Shut,
    among: Vec<Var<S>>,
    any_will_do: bool,
    Ask, Asked, At, Bound, Dom, Field, Hint, Lv, Premise, SegEntry, Segment, Sem, Side, SortOf,
    at: &NoEta<S::T>,
    at: At<S>,
    at: At<S>,
    by: Asked,
    by: Asked,
    by: Asked,
    copied: &Segment<S::T>,
    copies: &'a [Var<S>],
    copies: &[Var<S>],
    equation: &Equation<T>,
    firm, holds, holds_before, lives_before, neutral_of_a_part, one_element, type_head_or_none,
    fn all_but(&self, left: &[Var<S>]) -> Segment<S::T> {
    fn asked<R>(
    fn asked<R>(&self, _: &mut S, answer: Ask<R>, _: Premise, _: Typed<V<S>>) -> Ask<R> {
    fn beneath(
    fn copied(&self) -> Segment<S::T> {
    fn enter(&mut self, _step: TargetStep<S::T>) {}
    fn find(&mut self, s: &mut S, y: Var<S>) -> Ask<()> {
    fn leave(&mut self) {}
    fn may_name(&mut self, x: Var<S>) -> bool {
    fn may_name(&mut self, x: Var<S>) -> bool;
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<bool> {
    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Result<bool, Self::Stopped>;
    fn narrow(&mut self, s: &mut S) -> Ask<()> {
    fn no(&mut self, s: &mut S, leaf: Typed<V<S>>) -> Ask<Option<NotBefore<S::T>>> {
    fn no(&mut self, s: &mut S, leaf: Typed<V<S>>) -> Result<Option<Self::No>, Self::Stopped>;
    fn read(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<()> {
    fn read_a_former(&mut self, s: &mut S, former: TypeHead<S::T>) -> Ask<()> {
    fn read_a_type(&mut self, s: &mut S, ty: V<S>) -> Ask<()> {
    fn read_all(&mut self, s: &mut S, parts: Vec<Typed<V<S>>>) -> Ask<()> {
    fn read_at_level(&mut self, s: &mut S, value: V<S>, level: Lv<S>) -> Ask<()> {
    fn read_by_its_head(&mut self, s: &mut S, t: V<S>, at: &Firm<S::T>) -> Ask<()> {
    fn read_the_fields(&mut self, s: &mut S, tele: &Tele<S::T>, mut earlier: Vec<V<S>>) -> Ask<()> {
    for (k, x) in left.iter().enumerate() {
    for entry in &st.delta {
    for entry in &st.delta[position + 1..] {
    found
    found.sort_by_key(|x| st.position(*x));
    found: Vec<Var<S>>,
    Free,
    from: &Segment<S::T>,
    if !is_never_a_variable(s, a, at)? {
    if at.universe && !matches!(type_head_or_none(s, a.value)?.0, TypeHead::Stuck) {
    if leaves.names_nothing(s, t)? {
    if let Some(node) = node {
    if let TypeHead::Record { fields, tele, .. } = &head {
    if went.is_break() || names.windows(2).any(|two| two[0] != two[1]) {
    in_question: Vec<Var<S>>,
    joined: Vec<Bound<S::T>>,
    keys.extend(copies);
    leaves: &mut L,
    left
    left.retain(|x| st.position(*x) > at_w);
    left.sort_by_key(|x| st.position(*x));
    left: &'a [Var<S>],
    left: &[Var<S>],
    left: &[Var<S>],
    left: &[Var<S>],
    let (head, elements) = leaves.asked(s, head, Premise::TypeHead, t)?;
    let (mut found, mut todo) = (Vec::new(), vec![v]);
    let (reads, on) = match known {
    let (Some(at_w), Some(at_q)) = (st.position(w), st.position(q)) else {
    let (ty_head, elements) = type_head_or_none(s, t.ty)?;
    let a = Typed {
    let at_w = st.position(w);
    let first = st
    let hangs = match x {
    let head = type_head_or_none(s, t.ty);
    let head = type_head_or_none(s, ty)?.0;
    let in_question: Vec<Var<S>> = (copied.entries.iter())
    let known = match value_head(s, t.value, &more_than_one)? {
    let more_than_one = match elements {
    let more_than_one = match elements {
    let mut copied = st.segment(&[z]);
    let mut first = true;
    let mut found = reading.found;
    let mut free: Vec<Typed<V<S>>> = Vec::new();
    let mut keys = vec![z];
    let mut keys: Vec<Var<S>> = from
    let mut leaves = ButForTheCopies {
    let mut left = match side {
    let mut names: Vec<(Var<S>, Vec<Field<S>>)> = Vec::new();
    let mut reading = Reading {
    let mut reading = Reading {
    let mut reading = Reading {
    let mut yeses = Vec::new();
    let named = names.first().map(|(y, _)| *y);
    let position = st.position(z).expect("the variable is live (3.4)");
    let value_head = value_head(s, t.value, &more_than_one);
    let went = each_part(s, st, t, &mut Vec::new(), &mut |part| match part.reads {
    match leaves.asked(s, value_head, Premise::ValueHead, t)? {
    match t {
    mut among: Vec<Var<S>>,
    Names(T::Var, Vec<T::Field>),
    node: Option<NodeId>,
    of_delta: Segment<S::T>,
    Ok(copied)
    Ok(found)
    Ok(hangs.then_some(HangsPast { x, w }))
    Ok(match read_down(s, &mut leaves, t, at)? {
    Ok(match value_head_for_hanging(s, a.value, &at.firm())? {
    Ok(matches!(head, TypeHead::Record { .. } | TypeHead::Stuck))
    Ok(Ok(Shut { t }))
    Ok(Ok(yeses))
    Ok(reading.found)
    Ok(see(Part {
    on: Option<T::Var>,
    path: &mut Vec<Field<S>>,
    pub could_be: T::Var,
    pub free: Option<Typed<T::V>>,
    q: Option<Var<S>>,
    q: Var<S>,
    q: Var<S>,
    q: Var<S>,
    reading.of_delta = reading.all_but(left);
    reading.read(s, a)?;
    reads: Reads<T>,
    Rigid,
    s.probe_stack();
    s.probe_stack();
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    see: &mut dyn FnMut(Part<S::T>) -> ControlFlow<()>,
    side: Side,
    st: &'a State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<T>,
    Subject, Tele, TypeHead, Typed, Types, V, Var,
    t: Subject<V<S>>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    type No = NotBefore<S::T>;
    type No;
    type Stopped = Stop;
    type Stopped;
    under: &AllStay<S::T>,
    v: V<S>,
    value: Typed<T::V>,
    value_head, value_head_for_hanging, variable_for_hanging, whole_from,
    w: T::Var,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    while let Some(v) = todo.pop() {
    wider: AllStay<S::T>,
    x: Subject<V<S>>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }))
    })?;
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
) -> Ask<ControlFlow<()>> {
) -> Ask<Option<HangsPast<S::T>>> {
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
) -> Ask<Result<Shut<S::T>, NotShut<S::T>>> {
) -> Ask<Result<Vec<LivesBefore<S::T>>, (Var<S>, NotBefore<S::T>)>> {
) -> Ask<Vec<Var<S>>> {
) -> Ask<Vec<Var<S>>> {
) -> Result<Option<L::No>, L::Stopped> {
) -> Vec<T::Var> {
) -> Vec<Var<S>> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 2.3e: the parts of a side of an equation at a record type; shut; hangs past w
// 6.3's third left-out: what the other side hangs on (2.3c, 2.3d)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (2.3c), where the premise on the other side has said no.
//! [`hangs_past`] that the other side's no holds at every instance: on those two yeses an equation is taken apart (7.2b; 7.5
//! [`left_out`] says which entries the first two are at a step; [`types_live_before`] is the premise on all
//! [`LivesBefore`]: "lives before w but for Σ°" is a yes of that kind, and 7.5's and 7.6's steps take
//! and 7.6 at a record type).
//! At a record type nothing more is left out. There [`shut`] says that a side can become no variable at any instance, and
//! it as they take 6.2's. It is seen from outside as `crate::depend`.
//! left out: **the equation's block**, **a node's own copies Σ°** and **what the other side hangs on, D**.
//! Some steps leave movable entries after w out of Ξ, and then out of ρ_w as well. Three things are
//! This module is a child of [`crate::judge`], and so the one place outside it that can make a
//! three; [`lives_before_but_for`] is the premise on the other side where Σ° is left out; [`hung_on`] reads D
//! What a step leaves out (6.3). All of 6.3 is here; and the two judgments on a side of an equation at a record type (2.3e).
///
///
///
///
///
///
///
///
///
///
///
///
///
///
///   node's own case; (b) at Binder, at an equation that a `rec` node has put, or a part of one, where
///   other side is then the target's, which is what names the constructor's fields, and a field on the
///   part of that copy ("a yes under a wider copy gives one under a narrower": 6.3). That is tried first: one conversion a part.
///   target's side is never a candidate. (Field's w is on the target's side.)
///   w is that node's index variable, or a component of it.
/// (B's head form is asked only to know whether to go down, and nothing is split, opened or recursed on at B: so it is asked
/// **C(z)** (2.3e): z, and, going through the later variables of Δ in order, each whose type does not convert with itself under
/// **D, what the other side hangs on** (6.3): the least set of entries of Ξ₁ that holds R(a : T) ∩ Ξ₁ and, with each member
/// **Every member is a yes that conversion and σ keep** (2.9: Lemma H's induction, over head forms that are kept). That an
/// **It asks less than "for every z" reads,** and answers the same:
/// **Lemma S: the yes is kept.** At no σ at which every part's type keeps more than one element does t\[σ\] answer `var` or
/// **The parts of t : A** (2.3e), read top down and shown to `see` in the fields' order, until it breaks off. `path` is ρ,
/// **The yes is kept, and with it the premise's no:** what x hangs on is copied, so by Lemma H x does not live before w at σ. For
/// **Whether t is shut** (2.3e): for every live variable z of Δ whose type's head form is a record type, or none, at least one
/// **Whether x hangs past w** (7.5 and 7.6 at a record type): R(x) (2.3c; a type is read as a value of its universe) names a
/// *t lives before w but for Σ°* (6.3): t, read down through records and head constructors as 11.5
/// - **The equation's block** (3.7) is left out by Binder **where w is on the scrutinee's side**: the
/// - **Σ°**, the own copies of `node`: the caller names the node (a) at Field, in the
/// - a free part that lives before the FIRST z in question, under the copy of all from it on, is free of each: every C(z) is a
/// - a rigid part rules every z out, so the walk ends there;
/// - if all the parts that name anything name one (y, π'), every z but y is ruled out by them, so only y is in question;
/// - two parts that name two variables, or one variable at two paths, rule every z out between them;
/// 1.4's. The no is not kept, and only leaves the premise's refusal standing. At a pretype R stops, so the answer is no.
/// 2.3c's reading, as it goes.
/// 2.3d's Lemma V: T has no η, so a answers `var` or `comp` only if it is a neutral whose spine is empty, or projections
/// 6.1 takes, every entry of Σ°, wherever it stands; or IS a copy of Σ°, or a projection path on one.
/// 6.3's leaves: one that lives before w under the wider copy, or IS a copy of Σ°.
/// 6.3's premise, asked before the step's own premises on T and on the other side: for each entry
/// `comp`. The no is not kept, and only refuses (7.2b; the pass on of 7.5 and 7.6).
/// `from` is what ρ_w copies, with Σ° left out of it; `copies` is all of Σ° that is live, also what
/// `left`: the parameter columns so far.
/// `t ≡ t[ρ_w]` alone, with Σ° left out of ρ_w, would admit a neutral over a copy, which a
/// a component of one, or is `ne y s̄` on one. It is asked where the premise "x lives before w" has said no under `copied`.
/// a part at a type that is not firm the same holds at every σ at which that type keeps more than one element; the others are
/// A part of t (2.3e).
/// A value read down through records and head constructors (11.5, "By the indices", steps 1 to 5; 6.3 reads the
/// account a declaration is read.
/// alone. If a's head form is `con`, a type former, or `ne x s̄` with something in s̄ other than projections, a answers
/// by 2.2's named exception. At *none* the part is read by its own head form.)
/// by each σ at which B keeps more than one element (Con, Var, Head, Inert); one at which it does not gives a field of the
/// Each row is a head form or a conversion, so two spellings of t have parts that read alike. Every reading but *free* is kept
/// entry is NOT a member is kept by neither, and fires nothing: what is not in D is copied, so the step's premise on the
/// equation's type one element, and is 1.4's. **"Firm" is not asked here.**
/// How a part of t reads (2.3e's table): of what t could be a component at an instance, as far as this part tells.
/// It is asked where the step's premise on the other side has said no under `under`, the step's own copy, and the step
/// it is left out, 17.1). The no is the [`NotBefore`] of the leaf that failed.
/// leaves no Σ° out (7.5; 7.6, 4). T comes out of the token of 2.3d: it has no η at any instance. Empty: a's head form is
/// neither at any σ. That is the reason that 6.3 asks of every left-out: a never IS an entry of D.
/// not as 2.3d asks, or the reading finds nothing; then the premise's no stands.
/// of these holds: some part of t is rigid; some part names a variable other than z; two parts name z at two different paths;
/// one under a narrower). A cube has no type, and is left alone.
/// other side so too). It ends at the first leaf that says no; `None`: every leaf says yes. `at` is the text on whose
/// other side, asked again with D left out, refuses.
/// out by a yes, which σ keeps; so at σ C(z) can only shrink, and "free of z: yes" is kept (6.3: a yes under a wider copy gives
/// question: what stands before it is left alone by position.
/// R is read here only until it finds something: which entries it would find beyond the first is not asked.
/// reads an index, has leaves each of which lives before w under the copy that takes, beside what
/// some free part is free of z ([`what_hangs_on`]). A variable at any other head form has no component, and stands at no record
/// stands before w. The wider copy must be made in Δ's order, so the state is asked for it. `at` is
/// substitution can turn into the copy itself (6.3).
/// That copy is well typed: what it leaves alone is typed over nothing that it takes. Each variable that is left out is left
/// that is left out, in order, its type lives before w, with ρ leaving out the earlier ones of them.
/// The answer of [`shut`] when t is not shut: what a refusal reports.
/// the copy of C(z) so far. **r is free of z** if r converts with itself under the copy of C(z), asked as a guard asks.
/// The entries of `among` on which `t` hangs (2.3c), with those on which their types hang, in the order in which they are found (11.9.3, 3 (c)).
/// the fields taken so far. A field's type is the telescope's at t's own earlier fields.
/// the text on whose account a declaration is read (11.5, 3: "no path constructor").
/// The variables of `among` that `v` spells, with those that their types spell. It turns on a spelling, so no rule reads it: it is for [`crate::state::Label::plain_order`] alone.
/// The yes is a [`LivesBefore`] of the whole t, before w, from `from` (Σ° is not in section 17's C:
/// to leave a variable out of the question: at *none* it stays in, which can only refuse more. This is 2.2's named exception.)
/// type, at any σ (Head). (A z at a type with one element converts with its copy, so every part is free of it.)
/// variable that `copied` takes, w among them. Where x is a value, also: some part of it (2.3e) IS such a variable other than w, or
/// What [`read_down`] leaves to whoever has a value read down: 11.5 for an index, 6.3 for the other side.
/// What a solution of w leaves out of Ξ and of ρ_w, in Δ's order. Only what stands after w is in
/// Whether a variable at `ty` is in [`shut`]'s question: `ty`'s head form is a record type, or none. (The head form is asked only
/// which the step leaves out already. R(t : A), **the entries on which t hangs at every instance,** is 2.3c's reading.
/// With it ρ_w is well typed. The no names the entry.
/// x, R(the type of x) ∩ Ξ₁, in Δ's order. Ξ₁ is the movable variables between w and the equation in hand q, less `left`,
/// | answers *other*, and is `ne x s̄` (2.3b) with something other than projections in s̄, or with x an axiom | rigid |
/// | answers *other*, B ⇓ `Type ℓ`, and the part has a head form | rigid |
/// | answers *other*, B ⇓ a record type with a field | its fields, each at ρ.f |
/// | answers `comp y π` | it names (y, π') if π = π'ρ; otherwise rigid |
/// | answers `con` | rigid |
/// | answers `var y` | rigid if ρ is not empty; otherwise it names (y, ε) |
/// | any other | free |
/// | B has one element (2.6; not asked at a data type or a universe) | no part |
/// | the part at ρ, at type B | reading |
/// |---|---|
/// Ξ₁ (6.3): the movable variables between w and the equation in hand q, less `left`, which the step leaves out already.
enum Reads<T: Types> {
fn between<T: Types>(st: &State<T>, w: T::Var, q: T::Var, left: &[T::Var]) -> Vec<T::Var> {
fn could_have_components<S: Sem>(s: &mut S, ty: V<S>) -> Ask<bool> {
fn each_part<S: Sem>(
fn is_never_a_variable<S: Sem>(s: &mut S, a: Typed<V<S>>, at: &NoEta<S::T>) -> Ask<bool> {
fn what_hangs_on<S: Sem>(s: &mut S, st: &State<S::T>, z: Var<S>) -> Ask<Segment<S::T>> {
impl<S: Sem> Leaves<S> for ButForTheCopies<'_, S> {
impl<S: Sem> Reading<'_, S> {
pub fn hangs_past<S: Sem>(
pub fn hung_on<S: Sem>(
pub fn left_out<T: Types>(
pub fn lives_before_but_for<S: Sem>(
pub fn read_down<S: Sem, L: Leaves<S>>(
pub fn shut<S: Sem>(
pub fn spelled_among<S: Sem>(
pub fn those_it_hangs_on<S: Sem>(
pub fn types_live_before<S: Sem>(
pub struct NotShut<T: Types> {
pub trait Leaves<S: Sem> {
struct ButForTheCopies<'a, S: Sem> {
struct Part<T: Types> {
struct Reading<'a, S: Sem> {
use crate::sem::{
use crate::state::{Entry, Equation, NodeId, State, TargetStep};
use crate::stop::Stop;
use std::ops::ControlFlow;
use super::{
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
