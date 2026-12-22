



































                        continue;
                        continue;
                        false => self.meet(cx, ask, (taken, left), it, Some((atom, place))),
                        return left.atoms.clear();
                        taken.cut = true;
                        trigger.value
                        true => idle |= self.lemmas.late.writings.asked(),
                        Val::NONE
                    ..by.from
                    grown,
                    held_by,
                    if !self.may_trigger(cx, trigger, atom, writing) {
                    if self.tc.steps() > ask.until {
                    let pattern = if trigger.closed {
                    let Some(it) = self.instance(cx, ask, lemma, (pattern, place)) else {
                    match it.idle {
                    return true;
                    return;
                    return;
                    self.lemmas.late.each_atom.asked();
                    self.take(cx, ask, (taken, left), it, &proofs);
                    self.tc.m.tick();
                    }
                    }
                    }
                    } else {
                    };
                    };
                && from.held_by.take().is_some()
                && self.said(cx, it).is_some_and(|it| !left.said.insert(it))
                (all.iter()).all(|it| *parts > 0 && self.may_be_had(cx, ask, it.1, parts))
                .is_some_and(|it| self.may_fit(trigger, it)),
                atoms.is_empty() || atoms.iter().any(of_the_group)
                break;
                by.from.grown + usize::from(larger),
                continue;
                continue;
                continue;
                Err(premise) => it.wants = Some(premise),
                false => left.lacking.push(it),
                for trigger in triggers.iter() {
                found.unwrap_or_default()
                held.then_some(by.it.lemma),
                if !(under && ask.round == Round::LeftOut) {
                if a == b && self.at_sight(cx, *it).is_some()),
                if first.iter().all(|it| it.value != later.value) && atoms.sorted().iter().any(fits)
                left.atoms.push_back(atom);
                left.said.extend(self.said(cx, it));
                left.seen.insert(atom);
                left.seen.remove(&atom);
                let fits = |&atom: &Atom| self.may_trigger(cx, later, atom, 0);
                let found = crate::tc::within(self, |it| it.tc, steps, find);
                let from = Origin {
                let of_the_group = |it| group.as_ref().is_none_or(|all| all.contains(it));
                let steps = until.saturating_sub(self.tc.steps()) + 1;
                let under = it.says.contains(&(atom, true));
                Ok(proofs) => {
                return;
                self.at_an_atom(cx, ask, &lemmas, (taken, &mut left), atom);
                self.lemmas.unpaid |= found.is_none();
                self.meet(cx, ask, (taken, &mut left), it, None);
                self.no_levels.push(of.number)
                taken.brought.push(atom);
                taken.cut = true;
                taken.from.entry(atom).or_insert(from);
                taken.left_out |= under;
                true => self.lemmas.no_instance = true,
                {
                }
                }
                }
                }
                };
            && crate::fields::private_field(self.tc, r).is_some()
            && had[0] == ask.hyps.len()
            (&**it, self.triggers_for(cx, it, all))
            (it, lasts)
            (taken.cut, taken.left_out) = (true, taken.left_out || left.statements == 0);
            );
            ..ask.how
            .collect()
            .collect();
            .filter(|it| !taken.used.contains(it))
            // (more terms may come to hand)
            _ => {}
            all.extend(atoms.into_iter().map(|it| (self.atom(cx, it.0), it.1)));
            applied,
            asks,
            at_sight: false,
            atoms: VecDeque::new(),
            call.lemmas.missed(lemma, applied.as_ref().err());
            Err(proof) => return Some(proof),
            facts: [ask.hyps, &taken.hyps].concat(),
            false => (self.writings(atom).get(writing).copied())
            false => 1,
            fields.push((label, self.premise(cx, ask, (taken, left), field, parts)?));
            for (lemma, triggers) in lemmas {
            for later in all.iter().filter(|_| all.len() > first.len()) {
            from: from.unwrap_or_default(),
            idle: matches!((&stated[..], &says[..]), ([it @ Stated::Eq(..)], [a, b])
            if !it.says.contains(&(atom, false)) {
            if !self.try_the_premises(cx, ask, taken, &mut left) {
            if again && !self.lemmas.late.each_atom.asked() {
            if grown > GROWN {
            if let Gives::Fact(it, _) = it.gives {
            if let Some(from) = taken.from.get_mut(&atom).filter(|_| !held)
            if let Some(it) = self.instance(cx, ask, lemma, (Val::NONE, Val::NONE)) {
            if self.tc.names_a_rigid(a) || self.tc.names_a_rigid(b))
            if stated.iter().any(|&it| self.names_a_proof(it)) {
            instances: TAKEN,
            it,
            it.at_atoms && (ask.round != Round::Implications || implication())
            lacking: Vec::new(),
            left.facts.extend(taken.hyps.last().cloned());
            left.turned.extend(atoms);
            lemma: lemma.number,
            let (_, turned) = self.turned_forward(cx, ask.lemmas, 0, Given { proof, value, ty })?;
            let (grown, held_by) = (
            let (proof, (value, ty)) = (self.own().1, result);
            let again = it.applied.by_eta && from.is_some_and(|from| from.by_eta == Some(it.lemma));
            let all = (lemma, lemma.arguments());
            let all = ask.round == Round::Implications || self.lemmas.late.each_atom.on;
            let all = self.triggers(cx, of, true);
            let all = self.triggers_for(cx, lemma, true);
            let applied = call.applied(cx, all, (pattern, place), Some(ask.givens));
            let atoms = self.atoms_asked(cx, premise);
            let atoms = self.atoms_of(cx, &stated);
            let atoms = self.atoms_written(it);
            let bears = |atoms: &Vec<Atom>| {
            let field = self.tc.m.field_type(ty, record, k);
            let from = From::Instance;
            let implication = || it.has_no_variable() && (it.has_a_premise() || it.has_levels());
            let it = (applied.ok()).and_then(|it| call.looked_at(cx, ask, lemma, it));
            let larger = self.size(written) > by.size;
            let lasts = !matches!(applied, Err(Unfit::Instance));
            let mut it = taken.waiting.remove(k);
            let place = self.writings(atom)[writing];
            let proof = self.premise(cx, ask, (taken, left), premise, parts)?;
            let proof = self.proved(cx, ask, (taken, left), (stated, ty))?;
            let proof = self.shared(ty, proof);
            let Some(written) = written.filter(|_| !left.seen.contains(&atom)) else {
            let stated = statements(std::slice::from_ref(&gives));
            let written = self.writings(atom).first().copied();
            match self.premises(cx, ask, (taken, left), &it.it) {
            Ok((Ended::Fails(values), _)) => Some(values.iter().map(|it| it.0).collect()),
            Ok((Ended::Stopped(_), _)) => None,
            order.reverse();
            result = (turned.value, turned.ty);
            return 1;
            return done;
            return known.clone();
            return known;
            return match looked_for.contains(&it) {
            return None;
            return None;
            return None;
            return None;
            return of.triggers[..].into();
            return self.take(cx, ask, (taken, left), it, &proofs);
            return Some(given.proof);
            return Some(known);
            return Some(proof);
            return Some(self.pf(Node::App(rule, vec![proof])));
            return;
            return;
            return;
            said: (said, all),
            said: Set::default(),
            says,
            seen: Set::default(),
            self.brings(taken, left, &it, true);
            self.lemmas.all_triggers.insert(of.number, all.into());
            self.lemmas.fits.insert(key, it.clone());
            self.lemmas.proved.insert((cx.env.list, ty), proof);
            self.look_for_later_triggers(cx, &lemmas, &left.seen);
            size: at.map_or(u32::MAX, |it| self.size(it.1)),
            Some((label, self.of_the_context(cx, field)?))
            Some(Unfit::Instance) => self.no_instance = true,
            Some(Unfit::Levels) if !self.no_levels.contains(&of.number) => {
            statements: TRIED,
            sums: ask.how.sums || taken.hyps.iter().any(sums),
            taken.atoms.push(atoms.iter().map(|it| it.0).collect());
            taken.atoms[had[1]..].iter().any(bears).then_some(())?;
            taken.cut = true;
            taken.hyps.push(Hyp { gives, from });
            taken.waiting.insert(k, it);
            true => m.terms.weight(m.text_in(v)).into(),
            true => writing == 0 && self.atom(cx, trigger.value) == atom,
            turned: Vec::new(),
            u64::MAX => find(self),
            until => {
            wants: None,
            while let Some(atom) = left.atoms.pop_front() {
            writing += 1;
            {
            {
            || (self.fields_to_give(cx, ty)).is_some_and(|all| {
            || self.at_hand(cx, ask.givens, ty).is_some()
            || self.tc.steps() > ask.until;
            || self.turned_backward(cx, ask.lemmas, ty).is_some()
            || std::mem::take(&mut self.lemmas.unpaid)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Gives::Fact(it, _) = gives
            } else {
            })
            };
            };
            };
        !left.atoms.is_empty()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!stated.is_empty()).then_some(())?;
        (pattern, place): (Val, Val),
        (stated, ty): (Stated, Val),
        (taken, left): (&mut Taken, &mut Left),
        (taken, left): (&mut Taken, &mut Left),
        (taken, left): (&mut Taken, &mut Left),
        (taken, left): (&mut Taken, &mut Left),
        (taken, left): (&mut Taken, &mut Left),
        (taken, left): (&mut Taken, &mut Left),
        *parts = parts.checked_sub(1)?;
        *parts = parts.saturating_sub(1);
        // (a hypothesis may be listed too)
        // (one match may take all that is left of a share)
        all
        all.map(|&it| (self.premise(cx, ask, (taken, left), it, &mut { PARTS })).ok_or(it))
        applied.ty = self.of_the_context(cx, applied.ty)?;
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        ask: &Ask,
        at: Option<(Atom, Val)>,
        atom: Atom,
        atoms: &Set<Atom>,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        for &it in stated {
        for (atom, held) in by.it.says.iter().map(|it| (it.0, held)).chain(asks) {
        for (label, field) in self.fields_to_give(cx, ty)? {
        for (lemma, _) in lemmas.iter().filter(|it| it.0.triggers.is_empty()) {
        for (lemma, first) in lemmas {
        for gives in self.gives(cx, ask.lemmas, made).unwrap_or_default() {
        for it in &left.facts {
        for k in order {
        from.get_or_insert_default().by_eta = it.applied.by_eta.then_some(it.lemma);
        if !(all && of.has_no_variable()) {
        if !self.lemmas.all_triggers.contains_key(&of.number) {
        if ask.round != Round::LeftOut {
        if ask.round == Round::Plain && !self.lemmas.late.each_atom.wanted.get() {
        if from.is_some_and(|from| from.held_by == Some(it.lemma)) {
        if lasts {
        if left.instances == 0 {
        if left.statements == 0 || self.tc.steps() > ask.until {
        if lemma.to_be_turned {
        if let done @ Some(_) = self.at_sight(cx, stated) {
        if let Ok(proofs) = proofs {
        if let Some(&known) = self.lemmas.proved.get(&(cx.env.list, ty)) {
        if let Some((atom, _)) = at {
        if let Some(Failed { had, group }) = taken.failed.get(&ty)
        if let Some(it) = premises.find(|&it| !self.may_be_had(cx, ask, it, &mut { PARTS })) {
        if let Some(known) = self.lemmas.fits.get(&key) {
        if let View::Record(r, ..) = self.tc.m.view(ty)
        if repeats || taken.met.contains(&key) {
        if v.tag() <= Tag::Lit || v.tag() == Tag::Var {
        it
        it: &Instance,
        it: Rc<Instance>,
        it: Waiting,
        labels.map(field).collect()
        left.at_sight = false;
        left.at_sight = true;
        left.atoms = (ask.atoms.iter().chain(&taken.brought).filter(new).copied()).collect();
        left.instances -= 1;
        left.statements -= 1;
        lemma: &Lemma,
        lemma: &Lemma,
        lemmas: &[(&Lemma, Rc<[Pattern]>)],
        lemmas: &[(&Lemma, Rc<[Pattern]>)],
        let (had, was_cut) = (taken.hyps.len(), self.tc.matcher.cut_short.get());
        let (it, lasts) = match ask.until {
        let (Le(a, b) | Eq(a, b) | NotLe(a, b) | NotEq(a, b)) = it else {
        let (mut writing, mut idle) = (0, false);
        let all = it.applied.premises.iter();
        let all = said.len() == stated.len() && self.is_read(cx, applied.ty, false, &mut { PARTS });
        let asks = applied.premises.iter();
        let asks = asks.flat_map(|&it| self.atoms_asked(cx, it)).collect();
        let asks = by.it.asks.iter().chain(&turned).map(|&it| (it, false));
        let both = [a, b].map(|it| self.number(cx, it, false));
        let field = |(k, &label)| {
        let find = |call: &mut Self| {
        let fired = self.lemmas.late.fired.on;
        let group = match self.tried(cx, (stated, ty), &left.facts, how) {
        let had = [ask.hyps.len(), taken.hyps.len()];
        let how = How {
        let idle = ask.lemmas.iter().filter(idle).map(|it| it.number);
        let idle = |it: &&Rc<Lemma>| it.has_levels() && it.has_no_variable();
        let it = Waiting {
        let key = (it.lemma, it.said.0.clone());
        let key = (lemma.number, pattern, place, cx.env.list, fired);
        let labels = self.tc.m.record_fields(ty)?.2;
        let labels = self.tc.m.terms.labels(labels).iter().enumerate();
        let lemmas = ask.lemmas.iter().filter(serves).filter(once);
        let lemmas = Vec::from_iter(lemmas.map(|it| {
        let looked_for = &it.applied.looked_for;
        let m = &*self.tc.m;
        let made = self.with_proofs(&it.it.applied, proofs, None);
        let mut all = Vec::new();
        let mut fields = Vec::new();
        let mut from = at.and_then(|it| taken.from.get(&it.0).copied());
        let mut left = Left {
        let mut order = Vec::from_iter(0..taken.waiting.len());
        let mut premises = it.applied.premises.iter().copied();
        let mut result = (self.applied_value(&applied, None), applied.ty);
        let mut seen = Set::default();
        let mut stated = self.statements_in(cx, (value, premise));
        let mut stated = self.statements_in(cx, result);
        let mut terms = Set::default();
        let new = |it: &&Atom| !self.writings(**it).is_empty() && left.seen.insert(**it);
        let once = |it: &&Rc<Lemma>| terms.insert(it.term());
        let parts = m.parts(v).from(m.has_lenv(v).into());
        let place = if pattern == Val::NONE { pattern } else { place };
        let proofs = self.premises(cx, ask, (taken, left), &it.it);
        let record = self.tc.rigid(ty).1;
        let repeats = it.said.1 && it.said.0.iter().all(|it| left.said.contains(it));
        let said = Vec::from_iter(stated.iter().filter_map(|&it| self.said(cx, it)));
        let says = self.atoms_of(cx, &stated);
        let serves = |it: &&Rc<Lemma>| {
        let size = (parts.iter()).fold(text, |sum: u32, it| sum.saturating_add(self.size(it)));
        let sums = |it: &Hyp| matches!(it.gives, Gives::Sum(_));
        let text = match m.is_closure(v) {
        let turned = std::mem::take(&mut left.turned);
        let ty = self.tc.m.force(ty);
        let v = self.tc.m.open(v);
        let value = self.tc.rigid(premise).1;
        let wanted = (taken.waiting.iter().filter_map(|it| it.wants)).chain(left.lacking);
        loop {
        match trigger.closed {
        match why {
        matches!(it, Le(a, b) | Eq(a, b) | NotLe(a, b) | NotEq(a, b)
        mut applied: Applied,
        None
        parts: &mut usize,
        proofs: &[Pf],
        self.brings(taken, left, &it, false);
        self.brings(taken, left, &it, true);
        self.enters(cx);
        self.lemmas.all_triggers[&of.number].clone()
        self.lemmas.sizes.insert(v, size);
        self.statement(cx, ty).is_some()
        self.tc.m.deeper();
        self.tc.m.deeper();
        self.tc.m.deeper();
        size
        Some((std::mem::discriminant(&it), both))
        Some(Rc::new(Instance {
        Some(self.pf(Node::Rec(fields)))
        stated.retain(|&it| !self.names_a_proof(it));
        stated.retain(|&it| !self.names_a_proof(it));
        taken.cut |= self.tc.matcher.cut_short.get() != was_cut
        taken.failed.insert(ty, Failed { had, group });
        taken.fitted = true;
        taken.hyps.len() > had
        taken.met.insert(key);
        taken.no_instance = self.lemmas.no_instance;
        taken.no_levels = (self.lemmas.no_levels.iter().copied().chain(idle))
        taken.used.insert(it.it.lemma);
        taken.waiting.push(it);
        taken.wanted = wanted.filter(|&it| seen.insert(it)).collect();
        ty: Val,
        use Stated::*;
        use Stated::*;
        Vec::from_iter(self.atoms_of(cx, &stated).iter().map(|it| it.0))
        while writing < self.writings(atom).len() && (writing == 0 || idle) {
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
        } else if left.at_sight {
        } else if let Some(&known) = self.lemmas.sizes.get(&v) {
        } else if let Some((rule, premise)) = self.turned_backward(cx, ask.lemmas, ty) {
        } else if let Some(given) = self.at_hand(cx, ask.givens, ty) {
        } else if let Some(stated) = self.statement(cx, ty) {
        }))
        }));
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
    ) -> Option<Pf> {
    ) -> Option<Pf> {
    ) -> Option<Rc<Instance>> {
    ) -> Option<Rc<Instance>> {
    ) -> Result<Vec<Pf>, Val> {
    ) {
    ) {
    ) {
    ) {
    /// [`Round::LeftOut`] has something to try
    /// `Err`: the first that is not proved.
    /// a bound was met, or the steps were spent
    /// a lemma fitted an atom
    /// a match was left out or broken off, since the steps for it are spent
    /// A trigger that names no variable and no level of its lemma fits its own atom alone.
    /// all that serve in this round, in order, rules too
    /// Asks for implications at each atom, if one has a trigger that has not served and may fit.
    /// at the calls that a fired clause has left
    /// at the other writings of an atom
    /// by lemma, trigger, place, context and whether calls that have fired are read
    /// By the facts so far. It is not tried again before a fact has come that has to do with it.
    /// each lemma with what its instances say
    /// for the attempts at premises
    /// how many hypotheses and facts there were
    /// implications at each atom, and a second fit by η
    /// It names a variable that stands in for a proof.
    /// it says only that an atom equals itself
    /// Its nodes as it stands, counted as in a tree.
    /// no attempt is made at a premise
    /// nothing was found for an argument in `⦃ ⦄`
    /// Of a record that can be written where the call stands, if no field's type depends on another field.
    /// of each fact in `hyps`, its atoms
    /// One round, which adds to `taken`. Whether it has brought a fact.
    /// premises that are no statements, and that nothing gives
    /// the atoms of its result and of its premises, each with whether it stands under an operation
    /// The atoms of its result, of its premises and of what rules have turned those into may trigger, if they have not grown too often.
    /// the atoms of what rules have turned the premises in hand into
    /// the atoms that have to do with it; `None`: not known
    /// the atoms that instances have let in
    /// the count of steps at which it gives up
    /// the hypotheses and then the facts taken
    /// the implications that have no variable, at each atom that their result names
    /// The instance is dropped, taken, or put among those that wait.
    /// the instances that the bound on premises left out, or that name their atom only under an operation
    /// the lemma in whose result it stands, while the premises are not proved: that lemma is not taken there
    /// the lemma that brought it, if that had fitted by η
    /// The lemma where the pattern fits the place.
    /// the lemmas at the atoms that fit them
    /// the lemmas, by [`Lemma::number`], of which nothing showed the levels
    /// the premise that was not proved
    /// the premises that were not proved, as types
    /// the statements in its result; whether all of them hold, since it has no sum in it
    /// the statements of premises, by context
    /// The statements that were not proved, each with what may change that.
    /// the terms at hand, which may be premises
    /// those that the last attempt has read, the goal's first
    /// Up to the first instance whose premises are proved. Whether there is one, or a new atom.
    /// what is at hand, without instances
    /// What other lemmas say of the atoms of a result may prove its premise; its own lemma is `held` back there until then.
    /// Whether it is of a form in which a premise can be had.
    all_triggers: Map<u32, Rc<[Pattern]>>,
    applied: Applied,
    asks: Vec<Atom>,
    at_sight: bool,
    atoms: Vec<Vec<Atom>>,
    atoms: VecDeque<Atom>,
    brought: Vec<Atom>,
    by_eta: Option<u32>,
    facts: Vec<Hyp>,
    failed: Map<Val, Failed>,
    fits: Map<(u32, Val, Val, Val, bool), Option<Rc<Instance>>>,
    fn at_an_atom(
    fn atoms_asked(&mut self, cx: Cx, premise: Val) -> Vec<Atom> {
    fn atoms_of(&mut self, cx: Cx, stated: &[Stated]) -> Vec<(Atom, bool)> {
    fn brings(&mut self, taken: &mut Taken, left: &mut Left, by: &Waiting, held: bool) {
    fn fields_to_give(&mut self, cx: Cx, ty: Val) -> Option<Vec<(Name, Val)>> {
    fn instance(
    fn look_for_later_triggers(
    fn looked_at(
    fn may_be_had(&mut self, cx: Cx, ask: &Ask, ty: Val, parts: &mut usize) -> bool {
    fn may_trigger(&mut self, cx: Cx, trigger: &Pattern, atom: Atom, writing: usize) -> bool {
    fn meet(
    fn names_a_proof(&mut self, it: Stated) -> bool {
    fn premise(
    fn premises(
    fn proved(
    fn said(&mut self, cx: Cx, it: Stated) -> Option<Said> {
    fn size(&mut self, v: Val) -> u32 {
    fn take(
    fn triggers_for(&mut self, cx: Cx, of: &Lemma, all: bool) -> Rc<[Pattern]> {
    fn try_the_premises(&mut self, cx: Cx, ask: &Ask, taken: &mut Taken, left: &mut Left) -> bool {
    from: Map<Atom, Origin>,
    from: Origin,
    group: Option<Set<Atom>>,
    grown: usize,
    had: [usize; 2],
    held_by: Option<u32>,
    idle: bool,
    Implications,
    instances: usize,
    it: Rc<Instance>,
    lacking: Vec<Val>,
    LeftOut,
    lemma: u32,
    met: Set<(u32, Vec<Said>)>,
    Plain,
    proved: Map<(Val, Val), Pf>,
    pub atoms: &'x [Atom],
    pub cut: bool,
    pub each_atom: HeldBack,
    pub fired: HeldBack,
    pub fitted: bool,
    pub fn instances(&mut self, cx: Cx, ask: &Ask, taken: &mut Taken) -> bool {
    pub givens: &'x [Given],
    pub how: How,
    pub hyps: &'x [Hyp],
    pub hyps: Vec<Hyp>,
    pub late: Late,
    pub left_out: bool,
    pub lemmas: &'x [Rc<Lemma>],
    pub no_instance: bool,
    pub no_instance: bool,
    pub no_levels: Vec<u32>,
    pub no_levels: Vec<u32>,
    pub round: Round,
    pub until: u64,
    pub wanted: Vec<Val>,
    pub writings: HeldBack,
    pub(super) fn missed(&mut self, of: &Lemma, why: Option<&Unfit>) {
    pub(super) rules: super::rules::Known,
    pub(super) unpaid: bool,
    said: (Vec<Said>, bool),
    said: Set<Said>,
    says: Vec<(Atom, bool)>,
    seen: Set<Atom>,
    size: u32,
    sizes: Map<Val, u32>,
    statements: usize,
    turned: Vec<Atom>,
    used: Set<u32>,
    waiting: Vec<Waiting>,
    wants: Option<Val>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A round goes through the atoms, the goal's first, and through those that instances bring. An instance whose premises are plain to see is taken at once.
//! Lemmas at atoms: instances by triggers (Detlefs, Nelson and Saxe), with their premises.
//! The others wait until no atom is left, and are then tried from the last found on: its facts are the likeliest to serve those found earlier.
/// A statement over the atoms.
/// How an atom came.
/// The bounds of one round: instances, steps to a larger atom, statements of premises.
/// The late readings, each with whether a match has asked for it.
/// What is left to a round.
/// What the rounds at one statement have brought.
impl Call<'_, '_, '_> {
impl Known {
pub const GROWN: usize = 8;
pub const TAKEN: usize = 64;
pub const TRIED: usize = 32;
pub enum Round {
pub struct Ask<'x> {
pub struct Known {
pub struct Late {
pub struct Taken {
struct Failed {
struct Instance {
struct Left {
struct Origin {
struct Waiting {
type Said = (std::mem::Discriminant<Stated>, [Ex; 2]);
use antt_values::{Cx, Map, Name, Set, Tag, Val, View};
use crate::matcher::HeldBack;
use std::collections::VecDeque;
use std::rc::Rc;
use super::Call;
use super::means::Ended;
use super::proof::{Node, Pf};
use super::read::{Atom, Stated};
use super::rules::{Applied, Given, Lemma, PARTS, Pattern, Unfit, statements};
use super::solve::{From, Gives, How, Hyp};
use super::write::Ex;
}
}
}
}
}
}
}
}
}
}
}
}
