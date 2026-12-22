









































                        closed: !of.has_levels() && !self.tc.names_a_rigid(value),
                        denied: false,
                        head: self.head(value),
                        value,
                    && (of.args[k..].iter()).all(|it| noted.of(it.var.key).is_none())
                    && found.iter().all(|it| it.value != value)
                    && let Some(v) = self.tc.look_up(cx, dom) =>
                    && self.is_a_premise(cx, arg) =>
                    && self.tc.m.conv_ty(cx.depth as usize, it.ty, ty)
                    (None, self.tc.rigid(dom).1)
                    (Some(given.proof), given.value)
                    (Some(self.argument(cx, v, dom).ok_or(Unfit::No)?), v)
                    (Some(self.argument(cx, v, dom).ok_or(Unfit::No)?), v)
                    .filter(|_| !at_hand || self.may_be_proved_by_what_is_at_hand(result));
                    break;
                    call.tc.m.pi_cod(pi, x)
                    continue;
                    found.push(Pattern {
                    it.looked_for.extend(arg.in_brackets.then_some(dom));
                    it.premises.push(dom);
                    key: Key::Rigid(l),
                    let given = given.ok_or(Unfit::Instance)?;
                    let given = givens.and_then(|all| self.at_hand(cx, all, dom));
                    let v = self.of_the_context(cx, v).ok_or(Unfit::No)?;
                    let x = call.tc.rigid(dom).1;
                    own: 0,
                    return None;
                    self.tc.held(cx, v, dom).then_some(()).ok_or(Unfit::No)?;
                    ty: dom,
                    });
                && !matches!(self.tc.m.view(form), View::RecTy(..));
                && !self.statements_in(cx, (proof, last)).is_empty();
                && (read || at_hand)
                && stated.is_empty()
                (v.tag() != Tag::Lam).then_some(it.0)
                // (premises come last: before a variable, one in brackets has to be at hand)
                all.push(it);
                continue;
                false => self.lemmas.unpaid = true,
                false => self.pf(Node::App(it.head.0, args)),
                false => Vec::new(),
                false => {
                found.flatten()
                has_one |= enough;
                if (whole || enough && (all || !has_one))
                if matches!(self.tc.m.view(folded), View::Var(RIGID..)) {
                if whole && !all {
                in_brackets: function.in_brackets.get(args.len()) == Some(&true),
                it.atoms.push(atoms.collect());
                it.backward = it.unread.is_some();
                it.forward = it.unread.is_some();
                it.unread = (self.unread(cx, &it, result, false))
                it.unread = self.unread(cx, &it, last, true);
                let (further, x) = self.tc.m.assume(under, ty);
                let (ty, at) = (self.tc.m.replaced(arg.var.ty, &put), arg.value);
                let atoms = atoms.into_iter().map(|it| it.0).filter(of_the_arguments);
                let atoms = self.atoms_written(*one);
                let enough = lacking.all(|it| it.in_brackets || self.is_a_premise(cx, it));
                let family = self.tc.ends(v)?.2;
                let family = self.tc.m.force(family);
                let folded = self.tc.fold(value);
                let found = crate::tc::within(self, |it| it.tc, left + 1, find);
                let from = self.tc.steps();
                let labels = m.terms.labels(labels).iter().enumerate().rev();
                let lacks = |it: &&Arg| it.named && !shown.contains(&it.var.key);
                let m = &mut *self.tc.m;
                let mut lacking = of.args.iter().filter(lacks);
                let of_the_arguments = |it: &Val| self.tc.m.reach(*it, reach) <= own;
                let reach = &mut self.lemmas.rules.reach;
                let shown = self.shown_by(cx, of, value);
                let v = self.tc.m.force(it.1);
                let View::Data(d, ..) = self.tc.m.view(family) else {
                let whole = (lacking.clone()).all(|it| self.is_a_premise(cx, it));
                named,
                None => return Err(Unfit::No),
                None if arg.in_brackets
                None if arg.in_brackets => {
                None if givens.is_some()
                pi,
                premise: Cell::new((!named).then_some(true)),
                put.push((at, x));
                self.later.lemmas = left.saturating_sub(self.tc.steps() - from);
                self.lemmas.unpaid |= found.is_none();
                self.tc.m.outer(cx, of.depth),
                self.tc.with_levels(*term, &found),
                Some((6, d.0))
                Some(v) => {
                todo.extend(labels.map(|(k, &f)| (m.proj(value, f), m.field_type(ty, value, k))));
                todo.extend(sides.map(|it| (self.tc.rigid(it.1).1, it.1)).iter().rev());
                true => _ = tc.read_a_place_on(cx, vars, (pattern, place), &mut noted)?,
                true => dom,
                true => it.head.0,
                true => stated,
                under = further;
                value: x,
                var: Var {
                {
                {
                {
                || (head.is_none() || self.head(it.ty).is_none_or(|it| Some(it) == head))
                }
                }
                }
                }
                }
                }
                }
                }
                },
                };
            !self.is_data(it.var.ty, self.kit.nat.0) && self.tc.nothing_depends_on_it(cx, it.pi)
            && let Some((dom, pi)) = self.tc.term_pi(result)
            (args.len() < PARTS).then_some(())?;
            (call.tc.m.conv_ty(cx.depth as usize, side, ty)).then(|| it.into())
            );
            *left = left.saturating_sub(1);
            *left > 0 && self.is_read(cx, field, sums, left)
            ..LooksUp::default()
            // (a function that is only applied there is not found)
            // (the premises come last)
            // (What is noted under a binder has to have a term, and a form of the cube fits itself unread. So the place is written
            // at variables of a context.)
            _ => None,
            _ => self.fitted(cx, of, pattern, place).ok_or(Unfit::No)?,
            _ => true,
            args,
            args.push(Arg {
            args: Vec::new(),
            at_atoms: false,
            atoms: Vec::new(),
            backward: false,
            by_eta: noted.shown_by_eta,
            call.lemmas.missed(rule, it.as_ref().err());
            call.may_fit(&pattern, place).then_some(())?;
            closed: false,
            denied: denied.is_some(),
            depth: cx.depth,
            false => Vec::new(),
            fired: Some(&self.lemmas.late.fired),
            for &value in atoms {
            for arg in &of.args {
            for one in &stated {
            forward: false,
            function,
            Gives::Fact(it, _) => all.push(*it),
            Gives::Sum(it) => todo.extend(it.sides.iter().flat_map(|it| &it.1).rev()),
            head: (self.pf(Node::Tm(term, of.depth)), Val::NONE),
            head: self.head(value),
            if !read && !at_hand && self.is_read(cx, result, false, &mut { PARTS }) {
            if let Some(it) = self.statement(cx, ty) {
            if let Some(sides) = self.sides(ty) {
            in_brackets: &of.in_brackets,
            in_brackets: of(|it| it.in_brackets).map(|it| it.key).collect(),
            it.args.push(found);
            it.at_atoms = !it.triggers.is_empty() || at_once || it.to_be_turned;
            it.to_be_turned = matches!(&it.args[..], [it] if !it.named)
            it.triggers = self.triggers(cx, &it, false);
            it.ty == ty
            left -= 1;
            left => {
            let (dom, pi) = call.tc.term_pi(it.ty)?;
            let (dom, pi) = self.tc.term_pi(ty).ok_or(Unfit::No)?;
            let (l, x) = self.tc.rigid(dom);
            let (mut under, mut put) = (cx, Vec::new());
            let (term, home) = (
            let at_once = !stated.is_empty() && it.has_no_variable() && !it.has_levels();
            let dom = self.of_the_context(cx, dom).ok_or(Unfit::No)?;
            let field = self.tc.m.field_type(ty, record, k);
            let form = self.tc.m.force(result);
            let found = match noted.of(arg.var.key) {
            let it = call.applied(cx, upto, (pattern.value, place), None);
            let it = it.ok()?;
            let it = self.tc.type_of_lemma(home, term).map(|ty| (term, ty));
            let itself = |it: &(Key, Val)| {
            let mut has_one = false;
            let mut later = plain.skip_while(|it| it.named);
            let mut made = self.with_proofs(&rule, &[], Some(it));
            let named = self.tc.mentions_its_variable(pi);
            let noted = self.fitted(under, of, part, place).unwrap_or(noted);
            let pi = self.tc.m.force(rule.ty);
            let place = if pattern.denied { call.denied(ty)? } else { ty };
            let place = self.tc.m.replaced(part, &put);
            let plain = it.args.iter().filter(|it| !it.in_brackets);
            let premise = self.of_the_context(cx, premise)?;
            let premise = self.tc.term_pi(rule.ty)?.0;
            let read = self.is_read(cx, last, false, &mut { PARTS })
            let rule = self.turned(cx, rule, goal)?;
            let rule = self.turned(cx, rule, it.ty)?;
            let side = match rule.forward {
            let stated = match later.all(|it| self.is_a_premise(cx, it)) {
            let ty = self.tc.m.force(ty);
            let ty = self.tc.m.pi_cod(pi, it.value);
            let upto = (rule, rule.args.len() - 1);
            looked_for: Vec::new(),
            made.ty = self.of_the_context(cx, ty)?;
            match tc.is_still_paid(Costly::UnderBinders) {
            number: self.lemmas.rules.lemmas - 1,
            premises: Vec::new(),
            proof: match args.is_empty() {
            result = self.tc.m.pi_cod(pi, x);
            return known.clone();
            return known;
            return None;
            return Ok((*term, *ty));
            return Some(self.pf(Node::Val(v)));
            return Some(v);
            return sums && self.sides(ty).is_some();
            return true;
            return Vec::new();
            return Vec::new();
            self.lemmas.rules.at_levels.insert(key.clone(), it);
            self.tc.m.tick();
            shown.extend(noted.terms.iter().filter_map(itself));
            Some((k, made))
            Some((self.with_proofs(&rule, &[], None).proof, premise))
            term, ty, levels, ..
            to_be_turned: false,
            triggers: Vec::new(),
            true => self.statements_in(cx, (value, result)),
            ty = self.tc.m.pi_cod(pi, found.1);
            ty,
            ty: it.ty,
            u64::MAX => find(self),
            unread: None,
            Val::NONE => Binds::default(),
            value,
            value: self.applied_value(it, more),
            vars: of(|it| it.named).collect(),
            View::Data(d, ..) => Some((2, d.0)),
            View::Data(d, _, _, args) => args.len() > self.tc.m.data(d).params.len(),
            View::Ext(1, ..) => {
            View::Pi(..) => Some((4, 0)),
            View::Record(r, ..) => Some((3, r.0)),
            View::RecTy(..) => Some((5, 0)),
            View::Rigid(d, ..) => Some((1, d.0)),
            View::Type(_) => false,
            View::Var(l @ ..RIGID) => Some((0, l)),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Some((.., labels)) = self.tc.m.record_fields(ty) {
            } else if read && self.statement(cx, result).is_none() {
            });
            },
            };
            };
            };
            };
        !self.function.levels.is_empty()
        &mut self,
        &mut self,
        &mut self,
        (0..fields.len()).all(|k| {
        (it.forward || it.backward || it.at_atoms).then(|| it.into())
        (it.ty, it.head.1) = (ty, self.tc.m.later_in(env, term));
        (of, upto): (&Lemma, usize),
        (others.iter().all(is_shown) && self.is_a_premise(cx, last)).then(|| Pattern {
        (pattern, place): (Val, Val),
        (self.args.iter()).all(|it| !it.named || it.in_brackets || it.premise.get() == Some(true))
        (self.function.term, self.depth)
        // (search has a share for its list, and one match may take all of it)
        all
        all.find(|it| {
        cx: Cx,
        cx: Cx,
        for (arg, k) in of.args[..upto].iter().zip(1..) {
        for atoms in &of.atoms {
        found
        found
        from: usize,
        Given {
        givens: Option<&[Given]>,
        if !it.forward || !it.in_brackets.is_empty() {
        if !self.lemmas.rules.at_levels.contains_key(&key) {
        if !self.tc.names_a_rigid(v) {
        if folded.neutral() || Machine::is_literal(folded) {
        if let Some(&known) = self.lemmas.rules.heads.get(&v) {
        if let Some((proof, last)) = it.args.last().map(|it| (it.value, it.var.ty)) {
        if let Some(known) = self.lemmas.rules.turned.get(&key) {
        if levels.is_empty() {
        if matches!(self.tc.m.view(form), View::Pi(..) | View::RecTy(..)) {
        if noted.unread && open {
        if of.vars.is_empty() || !self.tc.names_a_rigid(part) {
        if self.statement(cx, ty).is_some() {
        if shown.len() < of.vars.len() {
        it
        it.premise.set(Some(known));
        it: &Applied,
        it: Given,
        known
        let (dom, pi) = self.tc.term_pi(ty)?;
        let (last, others) = of.args.split_last()?;
        let (mut all, mut todo, mut left) = (Vec::new(), vec![it], PARTS);
        let (mut args, mut result) = (Vec::new(), function.ty);
        let (own, value) = self.tc.rigid(result);
        let (tc, vars) = (&mut *self.tc, of.vars());
        let (term, mut ty) = self.at_its_levels(cx, of, &noted)?;
        let (vars, pattern) = (of.vars(), (part, Val::NONE));
        let args = (it.args.iter()).map(|it| it.0.or_else(|| proofs.next()).expect("a proof"));
        let args = Vec::from_iter(args.chain(more.map(|it| it.proof)));
        let at = |p: &u32| found.iter().find(|it| it.0 == *p).map(|it| it.1);
        let cod = self.tc.m.pi_cod(pi, x);
        let denied = premise.then(|| self.denied(side)).flatten();
        let env = self.tc.m.outer(cx, of.depth).env;
        let find = |call: &mut Self| {
        let folded = self.tc.fold(v);
        let form = self.tc.m.force(value);
        let found = match self.later.lemmas {
        let found = noted.levels_at_last(self.tc, cx, *ty, levels, &[]);
        let Function {
        let head = self.head(ty);
        let head = self.tc.head_of(v);
        let is_shown = |it: &Arg| it.in_brackets || shown.contains(&it.var.key);
        let it = self.head_anew(v);
        let key = (of.number, key.ok_or(Unfit::Levels)?);
        let key = (rule.number, ty, cx.env.list, self.lemmas.late.fired.on);
        let key = levels.iter().map(at).collect::<Option<Vec<_>>>();
        let known = it.premise.get().unwrap_or_else(|| {
        let mut all = givens.iter().copied();
        let mut found = Vec::<Pattern>::new();
        let mut it = Applied {
        let mut it = Lemma {
        let mut noted = reads.candidate(tc, cx, vars, (pattern, Val::NONE), (place, None))?;
        let mut proofs = proofs.iter().copied();
        let mut rules = (rules.iter().enumerate().skip(from)).filter(|it| it.1.forward);
        let mut shown = Vec::from_iter(noted.terms.iter().map(|it| it.0));
        let noted = match pattern {
        let of = |keeps: fn(&Arg) -> bool| args.iter().filter(move |it| keeps(it)).map(|it| it.var);
        let open = noted.terms.len() < of.vars.len() || !noted.has_each_of(vars.levels);
        let pattern = rule.unread?;
        let premise = |it: &Arg| !it.in_brackets && (!it.named || it.premise.get() == Some(true));
        let reads = LooksUp {
        let record = self.tc.rigid(ty).1;
        let shown = self.shown_by(cx, of, value);
        let Some(noted) = self.tc.candidate(cx, vars, pattern, (part, None)) else {
        let stated = match self.is_read(cx, result, true, &mut { PARTS }) {
        let t = (self.tc.reading(cx, v)).or_else(|| self.tc.normal(cx, v, Val::NONE, false))?;
        let t = self.tc.m.read_at(&Ren::own(cx), v, ty, cx.depth).ok()?;
        let ty = self.tc.m.force(ty);
        let ty = self.tc.m.force(ty);
        let ty = self.tc.m.force(ty);
        let v = self.tc.m.force(v);
        let value = denied.unwrap_or(side);
        let values = (it.args.iter().map(|it| it.1)).chain(more.map(|it| it.value));
        let View::RecTy(_, fields) = self.tc.m.view(ty) else {
        let x = self.tc.rigid(dom).1;
        match it {
        match self.tc.m.view(head) {
        match self.tc.m.view(ty) {
        matches!(self.tc.m.view(ty), View::Data(its, ..) if its == d)
        more: Option<Given>,
        Ok(it)
        pattern.head.is_none() || self.head(place).is_none_or(|it| Some(it) == pattern.head)
        proofs: &[Pf],
        rules.find_map(|(k, rule)| {
        rules.iter().filter(|it| it.backward).find_map(|rule| {
        rules: &[Rc<Lemma>],
        self.args.iter().any(premise)
        self.args.len()
        self.is_data(cod, self.kit.bottom.0).then_some(dom)
        self.lemmas.rules.at_levels[&key].ok_or(Unfit::No)
        self.lemmas.rules.heads.insert(v, it);
        self.lemmas.rules.lemmas += 1;
        self.lemmas.rules.turned.insert(key, found.clone());
        self.tc.m.apps(it.head.1, values)
        self.tc.m.deeper();
        shown
        Some(noted)
        Some(self.pf(Node::Tm(t, cx.depth)))
        Some(self.tc.m.eval_in(cx.env, t))
        Vars::new(&self.vars, &self.function.levels, true)
        while let Some((value, ty)) = todo.pop().filter(|_| left > 0) {
        while self.statement(cx, result).is_none()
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
        } = &of.function;
        })
        })
        })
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
    ) -> Given {
    ) -> Option<(usize, Given)> {
    ) -> Result<Applied, Unfit> {
    /// `A`, of `A → ⊥`.
    /// `None`: an instance may have any.
    /// a level was not found
    /// A statement, or a structural record of such; or of `sums` too.
    /// by rule, type, context and whether calls that have fired are read
    /// each argument; of a premise, a variable that stands in for its proof
    /// in `⦃ ⦄`, one of these.
    /// in the order in which the call has read them
    /// It is `P → Q`, and `Q` is not read unless a rule turns it.
    /// it names no variable and no level of its lemma
    /// it stands for `value → ⊥`
    /// No argument has to be shown.
    /// No universe, and no data type without an index: a function at hand that ends there is more likely an operation than a proof.
    /// nothing was found for an argument in `⦃ ⦄`
    /// of a rule, the side that is not read
    /// Of each statement in the result, the first atom that shows every variable, and the first that shows those in `⦃ ⦄` too; or `all` such atoms.
    /// the arguments that the rest of the type names as it is written: a match may note these
    /// the atoms of each statement in its result
    /// The first backward rule that fits the goal: the rule at all but its last argument, and that argument's type.
    /// The first term whose type converts with this one.
    /// The function is a term of `cx`; `at_hand`: the list does not name it. `None`: it is neither.
    /// The lemma at its first `upto` arguments, where the pattern fits the place. At an atom there are `givens`: what is not found may then be a premise, or,
    /// The lemma with these proofs for its premises, and then these further arguments.
    /// The rule at all but its last argument, if its unread side converts with the type then.
    /// The side as a rule's pattern: nothing depends on the last argument, and the side shows the others.
    /// The statements among the parts of the type, in records and in the sides of sums.
    /// The value in a form that names no variable which stands in for a proof. A type may compute with a proof on which it does not depend.
    /// The variables that a match of the part with itself notes.
    /// their types
    /// those at which it is taken first
    /// those that stand in `⦃ ⦄`, and were looked up in vain
    /// under how many variables its term stands
    /// What does not tell its type is read at it.
    /// what is left of the type
    /// What the forward rules from number `from` on make of it: the first that fits, with its number.
    /// whether nothing depends on it, once that has been asked
    /// With the depth at which it stands.
    all
    args: Vec<(Option<Pf>, Val)>,
    args: Vec<Arg>,
    at_levels: Map<(u32, Vec<Level>), Option<(Tm, Val)>>,
    denied: bool,
    depth: u32,
    fn argument(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Pf> {
    fn at_its_levels(&mut self, cx: Cx, of: &Lemma, noted: &Binds) -> Result<(Tm, Val), Unfit> {
    fn denied(&mut self, ty: Val) -> Option<Val> {
    fn fitted(&mut self, cx: Cx, of: &Lemma, pattern: Val, place: Val) -> Option<Binds> {
    fn head(&mut self, v: Val) -> Option<Head> {
    fn head_anew(&mut self, v: Val) -> Option<Head> {
    fn is_a_premise(&mut self, cx: Cx, it: &Arg) -> bool {
    fn is_data(&mut self, ty: Val, d: DataId) -> bool {
    fn may_be_proved_by_what_is_at_hand(&mut self, ty: Val) -> bool {
    fn shown_by(&mut self, cx: Cx, of: &Lemma, part: Val) -> Vec<Key> {
    fn turned(&mut self, cx: Cx, rule: &Lemma, ty: Val) -> Option<Rc<Applied>> {
    fn unread(&mut self, cx: Cx, of: &Lemma, side: Val, premise: bool) -> Option<Pattern> {
    fn vars(&self) -> Vars<'_> {
    head: (Pf, Val),
    head: Option<Head>,
    heads: Map<Val, Option<Head>>,
    in_brackets: bool,
    in_brackets: Vec<Key>,
    Instance,
    lemmas: u32,
    let (mut all, mut todo) = (Vec::new(), Vec::from_iter(gives.iter().rev()));
    Levels,
    named: bool,
    No,
    pi: Val,
    premise: Cell<Option<bool>>,
    pub at_atoms: bool,
    pub backward: bool,
    pub by_eta: bool,
    pub closed: bool,
    pub fn arguments(&self) -> usize {
    pub fn has_a_premise(&self) -> bool {
    pub fn has_levels(&self) -> bool {
    pub fn has_no_variable(&self) -> bool {
    pub fn lemma(&mut self, cx: Cx, function: Function, at_hand: bool) -> Option<Rc<Lemma>> {
    pub fn term(&self) -> (Tm, u32) {
    pub fn turned_backward(&mut self, cx: Cx, rules: &[Rc<Lemma>], goal: Val) -> Option<(Pf, Val)> {
    pub fn turned_forward(
    pub forward: bool,
    pub function: Function,
    pub looked_for: Vec<Val>,
    pub number: u32,
    pub premises: Vec<Val>,
    pub proof: Pf,
    pub ty: Val,
    pub ty: Val,
    pub value: Val,
    pub value: Val,
    pub(super) atoms: Vec<Vec<Val>>,
    pub(super) fn applied(
    pub(super) fn applied_value(&mut self, it: &Applied, more: Option<Given>) -> Val {
    pub(super) fn at_hand(&mut self, cx: Cx, givens: &[Given], ty: Val) -> Option<Given> {
    pub(super) fn is_read(&mut self, cx: Cx, ty: Val, sums: bool, left: &mut usize) -> bool {
    pub(super) fn may_fit(&mut self, pattern: &Pattern, place: Val) -> bool {
    pub(super) fn of_the_context(&mut self, cx: Cx, v: Val) -> Option<Val> {
    pub(super) fn statements_in(&mut self, cx: Cx, it: (Val, Val)) -> Vec<Stated> {
    pub(super) fn triggers(&mut self, cx: Cx, of: &Lemma, all: bool) -> Vec<Pattern> {
    pub(super) fn with_proofs(
    pub(super) to_be_turned: bool,
    pub(super) triggers: Vec<Pattern>,
    reach: antt_values::Reach,
    turned: Map<(u32, Val, Val, bool), Option<Rc<Applied>>>,
    unread: Option<Pattern>,
    value: Val,
    var: Var,
    vars: Vec<Var>,
    while let Some(it) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The list's functions: rules, which turn a statement of another form, and lemmas at an atom.
/// A function that is read, with what it serves as.
/// A lemma at what a match has found.
/// A term with its value and type.
/// How many parts of a type are looked at: it may compute to arguments or pairs without end.
/// Those in the sides of sums too, in order.
/// What the head form of each instance is made by.
impl Call<'_, '_, '_> {
impl Lemma {
pub const PARTS: usize = 1_024;
pub enum Unfit {
pub fn statements(gives: &[Gives]) -> Vec<Stated> {
pub struct Applied {
pub struct Given {
pub struct Known {
pub struct Lemma {
pub struct Pattern {
struct Arg {
type Head = (u8, u32);
use antt_values::{Cx, DataId, Level, Machine, Map, Ren, Tag, Tm, Val, View};
use crate::list::Function;
use crate::matcher::{Binds, Costly, Key, LooksUp, Var, Vars};
use crate::tc::RIGID;
use std::cell::Cell;
use std::rc::Rc;
use super::Call;
use super::proof::{Node, Pf};
use super::read::Stated;
use super::solve::Gives;
}
}
}
}
}
}
}
}
}
}
