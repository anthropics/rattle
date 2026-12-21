



























                        .at(self.tree.at(t.cod)))
                        binders,
                        cod,
                        declared,
                        e,
                        known,
                        var,
                        || el.is_written_as_a_pretype(a)
                    (0..b.positions()).map(|k| (vars.get(k).copied(), b.ty))
                    .extend(all.blanks.iter().map(|&k| blank(self, k)));
                    _ => return self.term_as_type(cx, e),
                    _ if self.is_plain_elim(e) => "`elim`",
                    _ if self.is_printed_blank(e) => "blank",
                    actual: el.show(cx, of),
                    component_is,
                    cx,
                    Err(ExpectedType::CodomainOfAFunctionType { codomain_is }
                    labeled,
                    let (binder, at) = (self.tree[b.vars].first().map(named), self.tree.at(b.ty));
                    let instance = b.kind == BinderKind::Instance;
                    let named = |&x: &Var| Thing::Label(self.tree[x].name, instance);
                    let vars = &self.tree[b.vars];
                    matches!(el.tree[a], Text::I | Text::F | Text::Prf(_))
                    Ok(el.type_or_pretype(cx, face.body)?.0.tm)
                    return Err(Unsupported::ImplicitBinderInsideAType { binder }.at(at));
                    return Ok(true);
                    self.hold_written_level(l, None, at);
                    self.mark_read_as(e, tm);
                    Telescope {
                    term,
                    Text::Hcom { .. } => "composition",
                    Text::Sys(_) => "system",
                    ty,
                    TypeMismatch::ProofOfACofibrationNamed { name, domain }.at(self.tree[x].at)
                    |b: &&Binder| matches!(b.kind, BinderKind::Implicit | BinderKind::Instance);
                    || self.is_written_as_a_pretype(cod)
                    },
                && self.m.type_at(cx.k, cx.index(ix)) == Val::COF_SORT
                &mut |el, face| el.cof(cx, face.cof, face.at),
                &mut |el, face| el.own_face(inner, (at, dims.len() as u32, a.tm), face),
                &ty,
                &ty,
                (_, (cod, _)) => (cod, Sort::Pre),
                (self.mk(Node::PrfSort(phi.tm)), Sort::Proof)
                (self.system_of_pretypes(cx, e, faces)?, Sort::Pre)
                (self.tree[faces].iter()).any(|f| self.is_written_as_a_pretype(f.body))
                (Sort::Kan(a), (cod, Sort::Kan(b))) => (cod, Sort::Kan(self.m.level_max(a, b))),
                );
                )?
                .0;
                .at(at),
                .at(self.tree.at(e))
                .bind(cx, x.map_or(Called::Hint(Name(0)), Called::Var), a.val)
                all.joined = true;
                all.params
                cx,
                el.meets_earlier((cx, at, Val::TOP), &mut pieces, row, (&what, true), &none)?;
                Err(TypeMismatch::PretypeAsATerm { ty }.at(at))
                ExpectedType::ComponentInNoUniverse {
                faces,
                faces,
                false => self.now.in_a_let,
                Former::ExtensionType,
                Former::Subtype,
                goal,
                goal,
                if !all.blanks.is_empty() {
                if !declared && let Some(b) = self.tree[binders].iter().find(implicit) {
                if !self.branches(phi.val).is_empty() {
                if !self.m.terms.has_blank(l) {
                inner,
                known = None;
                let (_, out, l) = self.type_blank(cx, at, BlankOrigin::Written, Role::Free);
                let (l, least) = (self.m.level(0, vec![one]), self.m.level(least, all.params));
                let (name, domain) = (Thing::Var(x), self.tree.at(b.ty));
                let (phi, at) = (el.cof(cx, face.cof, face.at)?, el.tree.at(face.body));
                let (tm, val) = (self.mk(Node::Type(l)), self.m.universe_at(l));
                let (var, known) = (0, None);
                let (what, row) = (|it| Meeting::Parts(Former::System, it), [phi, Out::term(a)]);
                let a = el.type_under(cx, phi.val, (face.body, at), false, &mut |el, cx| {
                let dom = |el: &mut Self, a| {
                let each = self.tree[parts].iter().flat_map(|b| {
                let fields = &self.tree[fields];
                let form = match text {
                let implicit =
                let l = self.level(cx, l, at)?;
                let l = self.m.level(all.number, all.params);
                let labels = self.m.out().labels(&[]);
                let labels = self.m.out().labels(&names);
                let labels = self.product_labels(parts.len());
                let level = self.level_blank(at, LevelOrigin::OfAForm(form));
                let names = Vec::from_iter(fields.iter().map(|f| self.name(f.label.name)));
                let none = |_: &mut El, _| Val::NONE;
                let one = blank(self, k);
                let out = self.check(cx, e, Goal::part(self.m.universe_at(level)))?;
                let parts = self.tree[t.binders].iter().map(|b| b.ty).chain([t.cod]);
                let parts = Vec::from_iter(each);
                let parts = Vec::from_iter(fields.iter().map(|f| (Some(f.var), f.ty)));
                let phi = self.cof(cx, face.cof, face.at)?;
                let phi = self.cof(cx, phi, at)?;
                let ty = self.show_tm(cx, a.tm);
                let ty = self.show_tm(cx, out.tm);
                None => all.params.push((p, plus)),
                None => ExpectedType::NotAType {
                None => Ok((cod.tm, sort)),
                Ok(el.pi(cx, t)?.0)
                Ok(l)
                Ok(l)
                return el.meet(cx, e, out, of, Goal::part(universe));
                return Err(
                return Err(CannotInfer::EmptySystemAsAType.at(at));
                return Ok((Out { tm, val }, sort));
                return Ok((Out { tm, val }, Sort::Kan(self.m.level_succ(l))));
                return Ok((out, Sort::Kan(l)));
                return Ok((out, Sort::Kan(level)));
                self.binders_passed_over(inner, phi, [rest, t.e], Dead::Telescope, parts);
                self.hold_written_level(l, Some(least), at);
                self.hover(cx, || crate::hover::Noted::Written(at, out.tm));
                self.pi(
                self.record_type(cx, labels, &[], true)?
                self.record_type(cx, labels, &parts, false)?
                self.record_type(cx, labels, &parts, true)?
                self.serves_another(first);
                self.summands(a, plus, all);
                self.summands(b, plus, all);
                self.summands(bound, plus, &mut all);
                self.tree[binders].iter().any(|b| dom(self, b.ty))
                Some(codomain_is) => {
                Some(it) => it.1 = it.1.max(plus),
                Some(sort) => CannotInfer::WhetherItIsAType { term, sort }.at(at),
                true => !self.born_before(mark, On::Blank(b)),
                Val::TOP,
                Val::TOP,
                }
                }
                }
                }
                }
                }
                }
                });
                })?;
                };
                };
            (_, Some(written)) => Err(ExpectedType::BinderSortAsATerm { written }.at(at)),
            (cod, Sort::Pre)
            (el.m.terms.level_scope(l) - 1, k)
            (Sort::Kan(l), _) => Ok((out, self.m.universe_at(l))),
            (t.binders, t.var, t.known) = (t.binders.skip(1), 0, None);
            )
            )
            .chain(all.blanks.iter().copied());
            .iter()
            .iter()
            .map(|x| x.1)
            .params
            .rev()
            // (a face may have been assumed between the names, under which a call sees other types)
            // (a form is a text around the term, and solves nothing older)
            _ => FaceMentionsAnOuterDimension { of, face, family },
            _ => false,
            _ => None,
            _ => self.no_check_can_wait(b),
            _ => {
            _ => {
            _ if (n..loose).any(cof) => FaceMentionsACofibrationVariable { of, face, family },
            _ if loose <= n => DeadFaceOfAnExtensionType { face },
            _ if self.in_an_entry(cx) => false,
            _ if self.now.began.is_none() => match self.ambient(cx).in_a_form {
            all.params.extend(all.blanks.drain(..).map(|k| (one, k)));
            any.unwrap_or_else(|| self.mk(Node::Bot)),
            binder: Thing::None,
            cx = self
            earlier = Some(val);
            el.faces(
            el.faces(
            Err(it) => Err(refuse(it, self.show_tm(cx, out.tm)).at(self.tree.at(e))),
            Err(match el.stuck_on(head) {
            ExpectedType::FamilyOfAnExtensionTypeInNoUniverse { family_is, ty }
            fields.push(a.tm);
            for face in &el.tree[faces] {
            if !t.binders.is_empty() {
            if k > 0 && parts[k - 1].1 != e {
            if let Some(&(_, plus)) = all.params.iter().find(|it| it.0 == p) {
            if let Some(x) = x {
            if let View::Type(_) = el.m.view(head) {
            if self.is_written_as_a_pretype(face.body) {
            if there || !self.has_calls_alone(e)? {
            let (a, sort) = self.type_of_group(cx, e, &mut known)?;
            let (cod, sort) = self.type_within(cx, t.cod, t.declared)?;
            let (out, sort, from) = self.records.groups[k as usize];
            let (phi, at) = (self.m.part(dom.val, 0), self.tree.at(t.e));
            let cod = self.type_under(inner, phi, (rest, at), true, &mut |el, cx| {
            let head = el.m.former(of);
            let l = el.level_blank(at, LevelOrigin::Written);
            let l = sort.kan().map_err(|component_is| {
            let one = *one.get_or_insert_with(|| blank(self, 0).0);
            let out = self.meet(cx, e, out, of, Goal::part(universe))?;
            let rest = self.tree[t.binders].first().map_or(t.cod, |b| b.ty);
            let term = el.show_tm(cx, out.tm);
            let there = self.ambient(from).assumed == self.ambient(cx).assumed;
            let tm = self.weaken(out.tm, from, cx);
            let val = if there { out.val } else { self.eval(cx, tm) };
            level = self.m.level_max(level, l);
            match (sort, self.pi(inner, t)?) {
            None => (self.horizon(mark, Ends::TheText)).and_then(|()| go(self, When::Last)),
            None => Ok((out, sort)),
            Ok(())
            Ok(l) => Ok((out, l)),
            return Err(ExpectedType::BaseOfASubtype { base_is }.at(self.tree.at(base)));
            return Err(ExpectedType::CofibrationAsATerm.at(at));
            return Err(LevelTooLarge::BeyondTheBoundForWrittenLevels { most }.at(at));
            return match sort.binder() {
            return Ok((out, Sort::Kan(l)));
            return Ok((out, Sort::Kan(level)));
            return Ok(phi);
            return Ok(self.m.level_nat(n));
            Role::Free if self.origin(b).what == of_a_step => true,
            Role::Hole => false,
            self.calls_give_one_type(cx, e, [earlier, out.val])?;
            self.m.terms.mentions(phi.tm, ix, ix + 1)
            self.mk(Node::Sys(&rows)),
            self.records.groups.len() as u32 - 1
            self.records.groups.push((out, sort, cx));
            Some(&k) if all.joined && all.params.iter().all(|x| x.1 >= k) => {
            Some(_) => self.wait(cx, universe, at, Until::Head(head), Speaks::Refuses, go),
            Some(written) => Err(ExpectedType::BinderSortAsATerm { written }.at(self.tree.at(e))),
            Sort::Cof => Err(Sortless::Cofibrations),
            Sort::Cof => Some(BinderSort::Cofibrations),
            Sort::Interval => Err(Sortless::Interval),
            Sort::Interval => Some(BinderSort::Interval),
            Sort::Kan(l) => Ok(l),
            Sort::Pre => Err(Sortless::Pretype),
            Sort::Proof => Err(Sortless::Proofs),
            Sort::Proof => Some(BinderSort::Proofs),
            text => {
            Text::Blank => {
            Text::Ext(dims, family, faces) => self.extension_type(cx, at, dims, family, faces)?,
            Text::F => (self.mk(Node::CofSort), Sort::Cof),
            Text::Hole { .. } => return Ok(self.type_hole(cx, e)),
            Text::I => (self.mk(Node::Interval), Sort::Interval),
            Text::Let { .. } => return self.type_let(cx, e),
            Text::Let { body, .. } | Text::Unfold(_, body) => self.is_written_as_a_pretype(body),
            Text::Pi(binders, cod) => {
            Text::Pi(binders, cod) => {
            Text::Prf(phi) => {
            Text::RecordLit(fields) if fields.is_empty() => {
            Text::RecTy(fields) => {
            Text::Sub(..) => true,
            Text::Sub(base, faces) => (self.subtype(cx, base, faces)?, Sort::Pre),
            Text::Sys(faces) => {
            Text::Sys(faces) if faces.is_empty() => {
            Text::Sys(faces) if self.a_face_is_a_pretype(cx, faces)? => {
            Text::Times(parts) => {
            Text::Type(l) => {
            Text::Unfold(names, body) => return self.unfold_type(cx, e, names, body),
            Written::Blank => all.blanks.push(plus),
            Written::Max(a, b) => {
            Written::Num(n) => all.number = all.number.max(plus.saturating_add(n.into())),
            Written::Param(p) => match all.params.iter_mut().find(|it| it.0 == p) {
            Written::Plus(l, n) => self.summands(l, plus.saturating_add(n), all),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })?;
            })?;
            },
            },
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        );
        *known = Some((kept, first, before));
        .at(at))
        // (a bound names earlier parameters alone)
        at: Place,
        at: Place,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dims: List<Var>,
        e: TmId,
        Err(match () {
        faces: List<Face>,
        family: TmId,
        for &(p, bound) in self.tree[self.tree[self.has_the_levels(cx)].bounds]
        for (k, &(x, e)) in parts.iter().enumerate() {
        for face in &self.tree[faces] {
        if least > most {
        if let (Some(one), false) = (one, all.blanks.is_empty()) {
        if let Some((Some(k), first, _)) = *known {
        if let Some(base_is) = sort.binder() {
        if let Some(earlier) = earlier.filter(|_| self.group_holds(crate::text::UNFOLD)) {
        if let Text::Cof(_) = self.tree[e] {
        if let View::Type(l) = self.m.view(head) {
        if let Written::Num(n @ ..=64) = self.tree[l] {
        if loose <= n && !self.branches(phi.val).is_empty() {
        if open.is_some_and(taken) {
        if t.var == b.positions() {
        l: LevelId,
        labeled: bool,
        labels: Labels,
        let (a, level) = self.kan_type(inner, family, true, |family_is, ty| {
        let (a, sort) = self.ty(cx, base, true)?;
        let (at, (out, of)) = (self.tree.at(e), self.synth(cx, e, false)?);
        let (cod, whole) = if sort == Sort::Proof {
        let (cx, outer) = (self.arrived(cx, e), self.told.in_hand.replace(e));
        let (dom, sort) = self.type_of_group(cx, b.ty, &mut t.known)?;
        let (face, family) = (self.show_tm(cx, phi.tm), self.show_tm(cx, family));
        let (inner, mark) = (tree[dims].iter().fold(cx, bind), self.mark());
        let (least, most) = (offsets.fold(all.number, u64::max), MAX_WRITTEN);
        let (loose, at) = (self.m.terms.loose(phi.tm), face.at);
        let (mut fields, mut level) = (Vec::with_capacity(parts.len()), self.m.level_nat(0));
        let (name, (inner, _)) = (self.binder_name(called), self.bind(cx, called, dom.val));
        let (out, of) = self.unwrapped(cx, at, out, of)?;
        let (out, sort) = found?;
        let (out, sort) = read?;
        let (out, sort) = self.ty(cx, e, false)?;
        let (out, sort) = self.ty(cx, e, false)?;
        let (out, sort) = self.ty(cx, e, want)?;
        let (out, sort) = self.ty(reading, e, true)?;
        let (phi, u) = (
        let (reading, mark) = (self.once_more(blind, known.map(|it| it.1))?, self.mark());
        let (rows, _) = self.faces_of_a_type(|el| {
        let (rows, _) = self.faces_of_a_type(|el| {
        let (rows, phis): (Vec<_>, Vec<_>) = pieces.iter().map(|it| (it.row, it.face)).collect();
        let (tm, sort) = match self.tree[e] {
        let (ty, goal) = (|el: &mut El, s| el.m.subst(a.val, s), Goal::part(a.val));
        let (ty, goal) = (|el: &mut El, s| el.m.subst(a.val, s), Goal::part(a.val));
        let any = rows.iter().map(|row| row[0]).reduce(or);
        let at = self.tree.at(e);
        let at = self.tree.at(e);
        let before = known.map_or(cx.depth(), |it| it.2);
        let bind = |cx, &i| self.bind(cx, Called::Var(i), Val::INTERVAL).0;
        let blank = |el: &mut Self, k| {
        let blind = known.map_or(cx, |_| self.blind_from(cx, before));
        let called = x.map_or(Called::Hint(Name(0)), Called::Var);
        let cof = |ix| {
        let first = self.first_reading(e, reading, &[out.tm], mark);
        let found = self.type_by_its_form(cx, e, declared);
        let go = move |el: &mut El, _| {
        let head = self.m.former(of);
        let kept = first.serves.then(|| {
        let level = self.level_blank(at, LevelOrigin::OfAForm("term"));
        let mark = self.mark();
        let mark = self.mark();
        let mut all = Summands::default();
        let mut earlier = None;
        let mut known = None;
        let mut pieces = Vec::new();
        let names = Vec::from_iter(tree[dims].iter().map(|&i| self.name(tree[i].name)));
        let of_a_step = BlankOrigin::TypeOfBinder {
        let offsets = all
        let open = self.m.blocker(head);
        let or = |phi, psi| self.mk(Node::Or(phi, psi));
        let out = match self.now.began {
        let outer = std::mem::replace(&mut self.now.in_a_type, true);
        let phi = self.cof(cx, face.cof, face.at)?;
        let read = self.until_it_ends(|el| el.part_by_part(|el| el.type_within(cx, e, true)));
        let Some(&b) = self.tree[t.binders].first() else {
        let taken = |b: BlankId| match self.role(b) {
        let tm = (self.m.out()).named(Node::Ext(dims.len() as u32, a.tm, &rows), &names);
        let tree = self.tree;
        let universe = self.m.universe_at(level);
        let x = self.tree[b.vars].get(t.var).copied();
        match (sort, sort.binder()) {
        match all.blanks.iter().min() {
        match self {
        match self {
        match self.tree[e] {
        match self.tree[l] {
        match sort.binder() {
        match sort.kan() {
        matches!(self.tree[e], Text::Elim { subject: Some(_), motives, .. } if motives.is_empty())
        mut cx: Cx,
        Ok((out, sort))
        Ok((out, sort))
        Ok((out, Sort::Kan(level)))
        Ok((Out::term(tm), sort))
        Ok((self.m.out().pi(name, dom.tm, cod), whole))
        Ok((self.mk(Node::RecTy(labels, &fields)), Sort::Kan(level)))
        Ok((self.valued(cx, out), sort))
        Ok((tm, Sort::Kan(level)))
        Ok(false)
        Ok(self.mk(Node::Sub(a.tm, phi, u)))
        Ok(self.mk(Node::Sys(&rows)))
        one: Option<&mut Option<u32>>,
        parts: &[(Option<Var>, TmId)],
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
        self.covered(cx, e, &phis)?;
        self.faces_of_a_type(|el| {
        self.hover_type(cx, e, out.tm, sort);
        self.level_over(cx, l, at, None)
        self.m.a_rule();
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.mark_read(e);
        self.now.in_a_type = outer;
        self.part_ends(mark, false)?;
        self.part_ends(mark, false)?;
        self.part_ends(mark, true)?;
        self.summands(l, 0, &mut all);
        self.told.in_hand = outer;
        self.type_ends(reading, mark)?;
        self.type_within(cx, e, false)
        t.var += 1;
        use KernelRejected::*;
        want: bool,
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
        } else {
        });
        })?;
        })?;
        })?;
        })?;
        };
        };
        };
        };
        };
        };
        };
        };
        }?;
    #[inline]
    ) -> Res<(Out, Level)> {
    ) -> Res<(Tm, Sort)> {
    ) -> Res<(Tm, Sort)> {
    ) -> Res<Level> {
    /// `e type`, by its form; rules call [`El::ty`].
    /// `elim e [ … ]`
    /// A declared type, with its value: its leading Πs may be implicit.
    /// A face of an extension type names the type's dimensions alone, and can hold.
    /// A system of pretypes (s4 §4.3).
    /// A term that is no type former, as a type (s4 §4.1).
    /// A type former as a term, and its universe.
    /// A type in a universe, with its value if that is wanted; `refuse` says what else stands there.
    /// A type that is no binder sort.
    /// A written level (s4 §4.2).
    /// A written level; with `one`, all its blanks are one blank, which is made for the first.
    /// each with its highest offset
    /// of the first binder's names
    /// the leading Πs of a declared type
    /// The level, or what stands there in no universe.
    /// The type of a group's names: read again for each, unless the first reading serves (s4 §4.3).
    Binder, BinderKind, Face, Level as Written, LevelId, List, Tm as Text, TmId, Var,
    binders: List<Binder>,
    BlankOrigin, CannotInfer, ExpectedType, KernelRejected, LevelOrigin, LevelTooLarge, Shown,
    blanks: Vec<u64>,
    cod: TmId,
    declared: bool,
    e: TmId,
    fn a_face_is_a_pretype(&mut self, cx: Cx, faces: List<Face>) -> Res<bool> {
    fn extension_type(
    fn is_plain_elim(&self, e: TmId) -> bool {
    fn is_written_as_a_pretype(&mut self, e: TmId) -> bool {
    fn own_face(&mut self, cx: Cx, (of, n, family): (Place, u32, Tm), face: Face) -> Res<Out> {
    fn pi(&mut self, cx: Cx, mut t: Telescope) -> Res<(Tm, Sort)> {
    fn record_type(
    fn subtype(&mut self, cx: Cx, base: TmId, faces: List<Face>) -> Res<Tm> {
    fn summands(&mut self, l: LevelId, plus: u64, all: &mut Summands) {
    fn system_of_pretypes(&mut self, cx: Cx, e: TmId, faces: List<Face>) -> Res<Tm> {
    fn term_as_type(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
    fn type_by_its_form(&mut self, cx: Cx, e: TmId, declared: bool) -> Res<(Out, Sort)> {
    fn type_within(&mut self, cx: Cx, e: TmId, declared: bool) -> Res<(Out, Sort)> {
    joined: bool,
    known: Known,
    number: u64,
    params: Vec<(u32, u64)>,
    pub fn binder(self) -> Option<BinderSort> {
    pub fn kan(self) -> Result<Level, Sortless> {
    pub fn kan_type(
    pub fn level(&mut self, cx: Cx, l: LevelId, at: Place) -> Res<Level> {
    pub fn level_over(
    pub fn synth_former(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    pub fn ty_declared(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
    pub fn type_form(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
    pub fn type_of_group(&mut self, cx: Cx, e: TmId, known: &mut Known) -> Res<(Out, Sort)> {
    pub fn type_or_pretype(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
    Thing, TypeMismatch, Unsupported,
    var: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Types, their formers, and written levels (s4 §4.2, §4.3).
/// the reading; the depth before the group.
/// What the reading of a group's type for an earlier name has left: the number of the type, if nothing was open in it;
impl El<'_, '_> {
impl Sort {
pub type Known = Option<(Option<u32>, crate::seal::First, u32)>;
struct Summands {
struct Telescope {
use antt_tree::finding::parts::{BinderSort, Former, Sortless};
use antt_tree::finding::{
use antt_tree::made::Dead;
use antt_tree::Place;
use antt_tree::syntax::{
use antt_values::level::MAX_WRITTEN;
use antt_values::{BlankId, Labels, Level, Name, Node, Tm, Val, View};
use crate::face::Meeting;
use crate::wait::{Ends, On, Role, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
}
}
}
}
};
};
