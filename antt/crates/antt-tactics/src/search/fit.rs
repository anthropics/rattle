































                        && !(guessed && self.is_a_statement(v, dom));
                        && (!open || self.tc.reading(cx, dom).is_some())
                        && self.tc.is_of(cx, v, dom)
                    !self.rules.search.may.unknowns
                    (open, unknown) = (true, unknown || !it.premise[k]);
                    .for_each(|it| it.fitted.set(true));
                    _ => self.tc.m.var(level_of(&arg) as usize, dom),
                    Arg::Settled(v) => v,
                    args: &it.of.args[..applied],
                    args: &laid.args[..laid.args.len().checked_sub(takes)?],
                    in_the_way
                    it.filled[k] = self.instance_of(dom);
                    it.filled[k] = taken.then_some(Proof::plain(v));
                    it.named |= it.premise[k] && self.tc.mentions_its_variable(pi);
                    let found = || !plain && m.instances.asked() && !open;
                    let guessed = m.guesses.on;
                    let m = &self.tc.matcher;
                    let may = !(open || looked_up) || !unknown && (found() || m.guesses.asked());
                    let taken = may
                    levels: &[],
                    levels: &it.of.levels,
                    of: None,
                    of: Some(&it.of),
                    open: &it.of.open,
                    open: &laid.open,
                    plain |= !it.in_brackets(k);
                    self.rules.search.met.passed_over |= !premise;
                    self.tc.instance(cx, vars, (var.ty, var.ty), &mut showing);
                    self.tc.m.var(it.stands[k] as usize, dom)
                !written.may_name(self.tc, v, cx.depth) || self.tc.reading(cx, v).is_some()
                && let behind = (open && self.tc.names_a_rigid(dom))
                && self.holds(it, (k, behind), v)?
                (all.filter(|it| bare(self.tc, it) == Some(*level)))
                (cx, x) = self.tc.m.assume(cx, dom);
                (held || unknown && (behind || !it.open.is_empty())).then_some(())?;
                .filter(own)
                .is_some_and(|it| it.frames.iter().all(applied))
                .iter()
                .position(is_it)
                .then_some(())?;
                // (a level that stays open has to be shown by the type of an untold argument)
                // (a premise is looked up in its turn, unless it stands in the way of what was read)
                // (for `search` a term serves by standing in the proof)
                // (nothing stands for an argument that the list has settled)
                among[k] = Some(v);
                b.levels_at_last(self.tc, cx, of.whole, &of.levels, &of.settled_levels)
                both.0 = self.tc.m.pi_cod(pi, v);
                by: By::Given(k),
                fits = self.tc.instance(self.cx, vars, both, b);
                for var in pattern.open.iter().filter(untold) {
                if let Some(v) = noted(read).filter(|_| it.filled[k].is_none()) {
                if may && closed(self.tc) && !behind(self.tc) {
                in_joins(self.tc, &b.joins, &of.levels, known, true)
                it.filled[k] = held.then_some(Proof::plain(v));
                it.filled[k] = listed.then(|| self.listed_term(dom)).flatten();
                it.filled[k] = Some(Proof::plain(v));
                it.fitted.set(true);
                it.waits[k] = (!held).then_some(v);
                let (dom, pi) = self.tc.term_pi(both.0)?;
                let (it, takes) = (&facts[*n], self.beneath(goal).0);
                let (laid, takes) = (self.laid_out(*ty), self.beneath(goal).0);
                let (term, ty, premise) = made.clone()?;
                let all = (self.rules.has.facts.iter()).filter(|_| !self.rules.search.searches);
                let among = if n < firm { &mut told } else { &mut read };
                let applied = it.of.args.len().checked_sub(takes)?;
                let applied = premise.len().checked_sub(self.beneath(goal).0)?;
                let behind = open && self.tc.names_a_rigid(dom);
                let behind = |tc: &Tc| open && !premise && !(second && tc.matcher.guesses.asked());
                let f = m.eval_in(cx.env, f);
                let facts = self.rules.has.facts.clone();
                let fitted = self.matched(start, &pattern, (it.proves, goal, takes), proposed)?;
                let fitted = self.matched(start, &pattern, (laid.end, goal, takes), &[])?;
                let given = listed.iter().position(|it| it.variable == Some(*level));
                let head = Head::Function(term, None);
                let head = self.tc.m.force(goal);
                let held = self.holds(it, (k, behind), v)?;
                let in_the_way = !read.is_empty() && self.tc.matcher.instances.on;
                let known = [&b.levels[..], &of.settled_levels].concat();
                let listed = &self.rules.has.givens[..self.listed()];
                let listed = it.premise[k] && closed(self.tc);
                let made = self.congruence(goal)?;
                let made = super::shapes::constructor(self.tc, self.cx, head)?;
                let may = if premise {
                let mut showing = self.binds();
                let mut start = self.unfilled(None, *ty, pattern.args, premise.clone());
                let pattern = Pattern {
                let pattern = Pattern {
                let premise = it.premise[k];
                let premise = self.premises_of(it);
                let proposed = proposed.as_deref().unwrap_or_default();
                let second = self.rules.rounds.second && self.rules.search.own;
                let start = self.unfilled(Some(*n), it.of.whole, pattern.args, premise);
                let untold = |var: &&Var| place(var.key).is_some() && b.of(var.key).is_none();
                let v = match arg {
                let x;
                looked_up |= premise && may;
                m.apps(f, args)
                None => {
                None if it.stands[k] < RIGID => return None,
                return None;
                return Some(ty);
                self.built((head, ty, premise[..applied].into()), Some(goal))
                self.built(made, None)
                self.built(made, None)
                self.filled[k] = copy.filled[k];
                self.lay(it, &[], &[])?;
                self.rules.search.met.listed_twice |= bare(self.tc, it).is_some();
                showing.has_each_of(&it.open).then_some(())?;
                showing.in_a_type = true;
                showing.levels = showing.levels_at_last(self.tc, cx, of.whole, &it.open, &[]);
                Some(fitted)
                Some(fitted)
                Some(it) => it.val,
                start.head = Head::Function(self.tc.var(self.cx, *level), given);
                val,
                x
                |it: &Frame| matches!(it, Frame::App(_)) && !self.rules.search.by_normal_forms;
                }
                }
                }
                }
                } else {
                };
                };
                };
                };
            !premise && arg.open().is_some_and(|it| b.of(it.key).is_none())
            && it.waits.iter().all(Option::is_none)
            (it.filled[it.next], it.looked_up) = (self.instance_of(ty), it.next + 1);
            .instance(self.tc, cx, vars, both, &mut b)
            .then_some(())?;
            .then_some(())?;
            .then_some(())?;
            // (a part that does not fit there may compute away, so conversion decides)
            // (the value of a constructor does not name its levels, so they may be too large to write)
            // (what is noted has to hold wherever the call comes to later)
            // (what the end computes away is an unknown like any other)
            // An end that is a variable of the rule's own would fit any goal, and so would one that is applied.
            _ => None,
            Arg::Open(_) => None,
            Arg::Settled(v) => Some(v),
            b.levels.extend(levels);
            b.terms.extend(terms.into_iter().filter(here));
            b.terms.extend(untold.map(|it| it.key).zip(v));
            both = crate::hlevel::of_one_level(self.tc, cx, both.0, goal).unwrap_or(both);
            both.0 = it.whole;
            brackets: of.map_or(Rc::default(), |it| it.in_brackets.clone()),
            end,
            end: Val::NONE,
            fact,
            filled: vec![None; args.len()],
            fired: Some(&self.rules.at_what_fired),
            for &arg in pattern.args {
            from += 1;
            from: 0,
            head: Head::Body(Tm(0)),
            Head::Body(body) => m.eval_with(cx.env, &args, body),
            Head::Function(f, _) => {
            Head::Function(it, _) if self.open.is_empty() => Some(it),
            if !it.in_brackets(it.next) || it.next < it.looked_up {
            if !it.open.is_empty() {
            if it.filled[k].is_none() && it.waits[k].is_none() && it.in_brackets(k) {
            if it.filled[k].is_some() {
            if it.named && it.next > 0 {
            if let Some(both) = wanted.zip(self.tc.type_in(self.cx, v)) {
            if let Some(k) = place(key).filter(|_| !offered.contains(&n)) {
            if self.in_brackets(k) {
            if spine
            in_brackets: &those_in_brackets(pattern.args, looked_up.unwrap_or_default()),
            it.next = it.filled.iter().position(Option::is_none)?;
            it.offered = proposed.into();
            it.open = Vec::from_iter(of.levels.iter().copied().filter(|p| !shown(p)));
            it.owed = None;
            it.shown = if own && self.rules.rounds.second {
            it.types.push(dom);
            late: self.rules.late.as_deref(),
            let (dom, pi) = self.tc.term_pi(ty)?;
            let (dom, pi) = self.tc.term_pi(ty)?;
            let (key, v) = b.terms[from];
            let (terms, levels, _) = self.tc.beneath(cx, vars, both, &b);
            let applied =
            let closed = |tc: &mut Tc| !unknown && !(open && tc.names_a_rigid(dom));
            let here = |&(_, v): &(Key, Val)| {
            let it = self.tc.m.apps(v, args);
            let its = self.tc.m.force(end);
            let known = &mut self.rules.search.known;
            let levels = Vec::from_iter(of.levels.iter().copied().zip(own.iter().copied()));
            let noted = |among: &[Option<Val>]| among.get(k).copied().flatten();
            let notes = cx.depth == self.tc.cx.depth && !it.filled[..k].iter().any(Option::is_none);
            let own = |it: &Spine| matches!(self.tc.m.view(it.head), View::Var(l) if l >= RIGID);
            let shown = it.shown.iter().find(|it| it.0 == p);
            let shown = |p: &u32| it.shown.iter().any(|it| it.0 == *p);
            let spine = self.tc.spine(its);
            let ty = it.types[it.next];
            let ty = self.tc.written_in(cx, of.whole, &[], &[], &levels)?;
            let untold = arg.open().filter(|it| b.of(it.key).is_none());
            let v = filled.map(|it| it.val).unwrap_or_else(|| {
            let v = match it.filled[k] {
            let wanted = vars.terms.iter().find(|it| it.key == key).map(|it| it.ty);
            let written = &mut self.rules.kept.written;
            looked_up: 0,
            matches!(of.lemma, Lemma::Con(_)).then_some(())?;
            named: false,
            next: 0,
            offered: of.map_or(Rc::default(), |it| it.proposed[..].into()),
            open: Vec::new(),
            owed: None,
            premise,
            read = vec![None; told.len()];
            return known.1;
            return None;
            return self.tc.lemma_at(cx, of, own);
            return Some(Proof {
            return Some(self.tc.held(cx, v, it.types[k]));
            return Some(self.tc.held_in_turn(cx, (v, it.types[k]), known, notes));
            round: None,
            Rule::Congruence => {
            Rule::Fact(n) => {
            Rule::Hypothesis(level, ty, premise) => {
            Rule::Record => {
            Rule::Rewriting => None,
            Rule::Shape(made) => {
            self.at_its_levels(&mut it)?;
            self.converts(it.end, goal).then_some(())?;
            self.converts(it.end, goal).then_some(())?;
            self.lay(&mut it, &[], &[])?;
            self.rules.has.givens[..self.listed()]
            self.rules.rounds.left_open = true;
            self.rules.rounds.may_differ(self.rules.rounds.trying);
            self.rules.search.looks_up.then_some(())?;
            self.rules.search.met.passed_over = true;
            self.rules.search.met_a_numeral.set(true);
            self.tc.is_a_statement(under, it)
            self.tc.look_up(self.cx, ty).map(Proof::plain)
            self.through_types(vars, &mut b, firm..usize::MAX, lacks)
            shown.map_or_else(|| self.tc.m.level_param(p), |it| it.1)
            shown: Vec::new(),
            Some((self.tc.lemma_term(&of.lemma, cx.depth, own), ty))
            stands: args.iter().map(level_of).collect(),
            start: mut from,
            ty = self.tc.m.pi_cod(pi, v);
            ty = self.tc.m.pi_cod(pi, v);
            types: Vec::new(),
            uses: of.map_or(Vec::new(), |it| it.settled_by.clone()),
            Vec::from_iter((self.cx.depth..under.depth).map(|l| self.tc.m.value_at(under, l)));
            waits: vec![None; args.len()],
            whole: ty,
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
            } else if !read.is_empty() {
            } else if let Some(v) = noted(&it.offered)
            } else if let Some(v) = noted(told).or(it.waits[k]) {
            } else {
            });
            });
            };
            };
            };
        !self.open.is_empty() || (0..self.filled.len()).any(|k| self.is_unknown(k))
        &mut self,
        &mut self,
        &mut self,
        &self,
        (b.in_a_type, b.numeral) = (false, was.1);
        (end, goal, takes): (Val, Val, usize),
        (head, ty, premise): Built,
        (it.head, it.filled) = (head, vec![None; premise.len()]);
        (it.head, it.whole) = (Head::Function(term, given.flatten()), ty);
        (it.waits, it.owed) = (vec![None; premise.len()], owed);
        // (an argument on which nothing depends may be told so too)
        // whether an argument so far is open: any, an unknown, a premise outside brackets
        _ => 0,
        alike.push((of.lemma.clone(), made));
        args: &[Arg],
        b.in_a_type = true;
        b.unread |= was.0;
        b: &mut Binds,
        fact: Option<usize>,
        fits
        for (arg, &v) in pattern.args.iter().zip(proposed) {
        for (n, &(key, v)) in b.terms.iter().enumerate() {
        for filled in &it.filled[..k] {
        for k in 0..it.filled.len() {
        for k in self.looked_up..copy.looked_up {
        if !behind && self.rules.under_a_face {
        if !offered.is_empty() {
        if b.numeral && it.has_unknowns() && self.tc.names_a_rigid(it.end) {
        if it.named {
        if let (Head::Function(_, Some(k)), []) = (it.head, &filled[..]) {
        if let Some(goal) = it.owed
        if let Some(known) = alike.find(|it| it.0 == of.lemma) {
        if let Some(of) = pattern.of {
        if open && !self.rules.search.may.unknowns {
        if own.is_empty() || self.rules.under_a_face {
        if state.by_normal_forms && takes > 1 {
        if takes == 0 {
        if under && self.rules.rounds.second {
        Instance {
        it.end = ty;
        it.named = false;
        it.owed = Some(goal);
        it.owed.is_none().then_some(())?;
        it.stands = (first..).take(premise.len()).collect();
        it.types.clear();
        lacks: impl Fn(&Binds) -> bool,
        let (cx, m) = (self.cx, &mut *self.tc.m);
        let (cx, mut both) = (self.cx, (end, goal));
        let (cx, mut ty) = (self.cx, it.whole);
        let (cx, of) = (self.cx, &it.of);
        let (firm, mut read) = (b.terms.len(), Vec::new());
        let (mut cx, mut ty) = (self.cx, it.whole);
        let (mut open, mut unknown, mut plain) = (false, !it.open.is_empty(), false);
        let (own, mut b) = (state.own, self.binds());
        let (term, ty) = self.lemma_at(&facts[it.fact?], &own)?;
        let (under, end) = self.tc.under_its_arguments(self.cx, ty, &[]);
        let (was, mut fits) = ((b.unread, b.numeral), true);
        let alike = self.rules.search.at_levels.entry(key).or_default();
        let args =
        let args = filled.into_iter().zip(it.types).collect();
        let args = Vec::from_iter(filled.iter().map(|it| it.val));
        let dom = self.tc.term_pi(ty)?.0;
        let end = self.tc.m.force(end);
        let facts = self.rules.has.facts.clone();
        let filled: Vec<Proof> = it.filled.into_iter().collect::<Option<_>>()?;
        let first = self.tc.next_rigid();
        let given = given.then(|| {
        let given = matches!(of.lemma, Lemma::Term(_)) && own.is_empty();
        let is_it = |it: &crate::rules::Given| it.entry == Some(of.entry);
        let key = (of.whole, self.tc.m.levels(own), cx.depth);
        let known = |p: &u32| (b.levels.iter().chain(settled)).any(|it| it.0 == *p);
        let lacks = |b: &Binds| pattern.lacks(b, &premise);
        let level = |&p: &u32| {
        let looked_up = state.looks_up.then_some(&it.brackets[..]);
        let looks = LooksUp {
        let made = self.tc.lemma_at(cx, of, own).or_else(|| {
        let mut alike = self.rules.search.at_levels.get(&key).into_iter().flatten();
        let mut it = self.unfilled(None, ty, &[], premise.clone());
        let mut looked_up = false;
        let mut told = Vec::from_iter(pattern.args.iter().map(settled));
        let mut vars = Vars::new(pattern.open, pattern.levels, state.peels);
        let of = &facts[it.fact?].of;
        let of = fact.map(|n| &self.rules.has.facts[n].of);
        let offered = shown..b.terms.len();
        let open = it.has_unknowns();
        let own = Vec::from_iter(of.levels.iter().map(level));
        let place = |key| argument_of(pattern.args, key);
        let premise = it.premise.clone();
        let proposed = self.proposed.take();
        let settled = self.of.map_or(&[][..], |it| &it.settled_levels);
        let settled = |arg: &Arg| match *arg {
        let shown = b.terms.len();
        let state = &self.rules.search;
        let under = b.unread && lacks(&b);
        let untold = |(arg, premise): (&Arg, &bool)| {
        let val = match it.head {
        looks
        loop {
        made
        match rule {
        match self.head {
        matches!(self.tc.m.view(end), View::Type(_)) && {
        mut it: Instance,
        owed: Option<Val>,
        pattern: &Pattern,
        premise.iter().for_each(|_| _ = self.tc.rigid(Val::NONE));
        premise: Rc<[bool]>,
        proposed: &[Option<Val>],
        Range {
        self.args.iter().zip(premise).any(untold) || !self.levels.iter().all(known)
        self.brackets.get(k) == Some(&true)
        self.filled[k].is_none() && !self.premise[k]
        self.filled[self.next] = Some(proof);
        self.lay(&mut it, &[], &[])?;
        self.lay(&mut it, &told, &read)?;
        self.listed_term(ty).or_else(|| {
        self.looked_up = copy.looked_up;
        self.may_keep(it)
        self.may_keep(it)
        self.owed.is_none()
        self.through_types(vars, &mut b, 0..usize::MAX, |_| true)
        self.through_types(vars, &mut b, shown..usize::MAX, lacks)
        Some(())
        Some(())
        Some(it)
        Some(Key::Rigid(l)) => l,
        Some(self.keep(val, Making::Applied((it.head, cx.depth), args, it.uses)))
        Some(self.tc.held(cx, v, dom))
        super::shapes::goes_by_fields(self, cx, head)
        ty: Val,
        vars.may_guess = own;
        vars: Vars,
        while fits && from < b.terms.len().min(end) && lacks(b) {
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
        } else if !behind {
        } else if under {
        } else {
        })
        });
        });
        }: Range<usize>,
        };
        };
        };
        };
        };
    ) -> bool {
    ) -> Instance {
    ) -> Option<Instance> {
    ) -> Option<Instance> {
    /// `Tc::lemma_at`, paid for once.
    /// a later type names an open premise, though nothing depends on it
    /// a listed lemma, by its number among the facts
    /// A rule with an unknown is passed over where none is allowed. Its end has to convert with the goal, whatever the unknowns are.
    /// a variable of function type: level, type, and for each argument whether it is a premise
    /// Adds what the terms noted from `from` on tell through their types, while something is untold. False at a misfit.
    /// at the levels `shown`, with a parameter for each other
    /// For an argument in `⦃ ⦄`: a listed term, or what the look-up finds.
    /// Goes along the telescope: holds what is `told` to its type, takes what was `read` under binders where it may, and notes the types.
    /// Its end has been seen to convert with the goal.
    /// its place among the facts
    /// of `hlevel`; none, if the goal has no such shape
    /// of each argument, the level of the rigid variable that stands for it while it is open
    /// of the constructor at both ends of a path
    /// Takes over what a copy has looked up for the premise that it has just handed out.
    /// the argument that [`Instance::fill`] fills
    /// the constructor of a record type
    /// The function that it applies, if no level of that is open.
    /// the givens that serve with it
    /// the goal, until the end has been seen to convert with it
    /// The head and its type at the levels that are shown.
    /// the levels that are unknowns
    /// the premises before this place settle no unknown
    /// The proof of the premise that was handed out last.
    /// The proof; none if an argument is open, or the end has not been seen to convert with the goal.
    /// The rule at the goal, if it fits.
    /// The rule, if `end` matches the goal; at a goal that `takes` arguments, what is left of the rule's type has to.
    /// the type of each argument, over what is filled and what stands for the rest
    /// The type of the first open argument of a rule with no unknown, unless the look-up fills it.
    /// those in `⦃ ⦄` before this place have been looked up
    /// values that count for open arguments, where they have the type
    /// what the goal tells and cannot be held to its type while an unknown is open
    /// Whether proofs of the fields, each found by itself, make a value of this record type.
    /// Whether the value has the type of argument `k`. If that names an open argument, it is read with a variable for each.
    /// Whether the value is a type, or a family of types, that is a statement.
    args: &'r [Arg],
    brackets: Rc<[bool]>,
    Congruence,
    end: Val,
    Fact(usize),
    fact: Option<usize>,
    fn at_its_levels(&mut self, it: &mut Instance) -> Option<()> {
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool {
    fn goes_by_fields(&mut self, cx: Cx, head: Val) -> bool;
    fn holds(&mut self, it: &Instance, (k, behind): (usize, bool), v: Val) -> Option<bool> {
    fn in_brackets(&self, k: usize) -> bool {
    fn instance_of(&mut self, ty: Val) -> Option<Proof> {
    fn is_a_statement(&mut self, v: Val, ty: Val) -> bool {
    fn is_unknown(&self, k: usize) -> bool {
    fn lacks(&self, b: &Binds, premise: &[bool]) -> bool {
    fn lay(&mut self, it: &mut Instance, told: &[Option<Val>], read: &[Option<Val>]) -> Option<()> {
    fn lemma_at(&mut self, it: &Fact, own: &[Level]) -> Option<(Tm, Val)> {
    fn matched(
    fn may_keep(&mut self, mut it: Instance) -> Option<Instance> {
    fn through_types(
    fn unfilled(
    from: usize,
    head: Head,
    Hypothesis(u32, Val, Rc<[bool]>),
    levels: &'r [u32],
    looked_up: usize,
    match arg.open().map(|it| it.key) {
    of: Option<&'r Copied>,
    offered: Rc<[Option<Val>]>,
    open: &'r [Var],
    open: Vec<u32>,
    owed: Option<Val>,
    premise: Rc<[bool]>,
    pub fn fill(&mut self, proof: Proof) {
    pub fn fits(&mut self, rule: &Rule, goal: Val) -> Option<Instance> {
    pub fn made(&mut self, mut it: Instance) -> Option<Proof> {
    pub fn premise(&mut self, it: &mut Instance) -> Option<Val> {
    pub(super) filled: Vec<Option<Proof>>,
    pub(super) fn built(
    pub(super) fn ends_in_the_goal(&self) -> bool {
    pub(super) fn function(&self) -> Option<Tm> {
    pub(super) fn has_unknowns(&self) -> bool {
    pub(super) fn learns(&mut self, copy: &Instance) {
    pub(super) named: bool,
    pub(super) next: usize,
    pub(super) types: Vec<Val>,
    pub(super) uses: Vec<usize>,
    Record,
    Rewriting,
    Shape(Option<Shaped>),
    shown: Vec<(u32, Level)>,
    stands: Rc<[u32]>,
    waits: Vec<Option<Val>>,
    whole: Val,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A rule at a goal: the goal tells arguments and levels, each is held to its type, and what is left are premises and unknowns.
/// A function that `hlevel` writes for one goal, its type, and for each argument whether it is a premise.
/// A head that proves a goal at all the arguments of the telescope, and for each whether it is a premise.
/// A rule with what is known of its arguments.
/// A rule's telescope at pattern levels, as far as it is applied.
fn level_of(arg: &Arg) -> u32 {
impl Instance {
impl Pattern<'_> {
impl Records for Tc<'_, '_> {
impl Seeker<'_, '_, '_> {
mod forward;
mod unknowns;
pub enum Rule {
pub struct Instance {
pub trait Records {
pub type Shaped = (Tm, Val, Rc<[bool]>);
pub(super) type Built = (Head, Val, Rc<[bool]>);
pub(super) use unknowns::{A_WAY, Settled};
struct Pattern<'r> {
use antt_values::{Cx, Level, Tm, Val, View};
use crate::added::*;
use crate::lemma::{Arg, Lemma, argument_of, those_in_brackets};
use crate::matcher::{Binds, Frame, Key, LooksUp, Spine, Var, Vars, in_joins};
use crate::rules::{Copied, Fact};
use crate::tc::{RIGID, Tc};
use std::ops::Range;
use std::rc::Rc;
use super::proof::{By, Head, Making, Proof};
use super::seeker::{Seeker, bare};
}
}
}
}
}
}
}
}
}
