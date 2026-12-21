




























                            Err(Some(_)) if proposed.is_some() => return Ok(Err(Some(ill_typed))),
                            Err(why) => return Ok(Err(why)),
                            Ok(x) => x,
                        match self.supplied(tc, filling, (var.key, dom, pi), &args)? {
                        }
                    (None, proposed) => {
                    (Some(_), _) => return Ok(Err(Some(ill_typed))),
                    (Some(x), _) | (None, Some(x)) if tc.held(cx, x, dom) => x,
                    return Ok(Ok(found));
                    }
                (tc.refl(cx, left)).map(|closed| tc.carried_back(cx, &turns, None, (closed, 0)))
                *differs = Some(misfit && differs.unwrap_or(true));
                .filter(|its| tc.m.conv_ty(depth, its.2, ty))
                .map(|its| (its.0, its.1)),
                // (it was held to its type when the list was read, but for the levels)
                add_new(&mut self.told.endless, [(self.rounds.trying, how)]);
                Arg::Open(var) => match (filling.noted.of(var.key), of.proposed[j]) {
                Arg::Settled(_) => return Ok(Err(Some(ill_typed))),
                Arg::Settled(x) if own.is_empty() || tc.held(cx, x, dom) => x,
                false => Ok(None),
                if let Some(found) = shown.or_else(last) {
                it.used.extend(self.tried.drain(tried..));
                let last = || looks_up_last.then(|| tc.look_up(at.cx, ty)).flatten();
                let shown = self.shown_beneath(tc, filling, (key, ty), so_far);
                None
                return Err(None);
                return Ok(Err(None));
                return Ok(Err(None));
                return Ok(Err(Some(Why::AsWritten)));
                return Ok(Err(Some(Why::NotSmaller)));
                return Ok(Some(Instance { served, ..it }));
                self.cut.push((count, self.rounds.trying));
                self.read_beneath(tc, filling);
                self.tells(filling.n, Some(Why::LevelNotShown), None);
                self.told.put_off |= self.rounds.depth == 0;
                tc.matcher.cut_short.set(true);
                true => search::premise_of_a_rewriting(tc, cx, self, ty),
                Vec::from_iter((0..had.len().min(has.len())).filter(|&k| has[k] && !had[k]))
                }
                },
            && !noted.numeral
            && noted.terms.iter().all(|it| bare(tc, it.1))
            && tc.instance(tc.cx, vars, (it.from, it.to), &mut noted)
            (self.left, self.spent) = ((HEIGHT, fits), false);
            (tc.key_of(x)).is_some_and(|key| it.of.open.iter().any(|var| var.key == key))
            .flatten()
            .flatten();
            .flatten();
            .then(|| search::its_one_element(tc, cx, ty))
            .then(|| self.has.givens.iter().position(fits))
            .then(|| tc.look_up(at.cx, ty))
            [] => of.whole,
            _ => None,
            _ => self.type_of_lemma(cx, head)?,
            _ => tc.m.conv_ty(depth, v, sides.0),
            _ => tc.within(steps, compared) == Some(true),
            a_premise: premise,
            args.push((x, dom));
            at,
            at_a_numeral: filling.noted.numeral && filling.it.gives == Gives::Path,
            beneath: None,
            by_eta: filling.noted.shown_by_eta,
            differs: None,
            Err(None) => {}
            Err(Short::Endless(how)) => {
            Err(Some(count)) => {
            Err(why) => return Ok(Err(why)),
            Err(why) => return Ok(Err(why)),
            Err(why) => why,
            false => How::Ordered,
            false => looks.late_candidate(tc, at.cx, vars, side, place, &mut applied),
            false => Why::IllTypedAsSettled,
            filling.beneath = Some(Beneath { terms, misfit });
            fired: at.part.is_none().then_some(&*self.at_what_fired),
            Gives::Iff => tc.converse(cx, states),
            Gives::Path => (tc.ends(states))
            Gives::Path => tc.m.conv(depth, ty, v, sides.0),
            Gives::Proof => Some((states, Val::NONE)),
            if !filling.noted.unread {
            if let Why::NotSupplied { differs, .. } = why {
            if permutes(tc, it) && !self.is_smaller(tc, filling.at, [to, from]) {
            if self.reads_beneath(filling.n) {
            if self.stays_as_written(tc, filling.at, to) {
            in_brackets: &it.in_brackets,
            it: &equations[n],
            late: self.late.as_deref(),
            let (it, at, noted) = (filling.it, filling.at, &mut filling.noted);
            let (terms, levels, misfit) = tc.beneath(at.cx, it.of.vars(false), both, noted);
            let [a, b] = both.map(|v| written.of(tc, at.cx, (v, at.ty), how));
            let both = (it.from, at.v);
            let fits = u32::try_from(tc.more(FITS.into())).unwrap_or(u32::MAX);
            let has = self.marks();
            let new = arg.open().filter(|var| noted.of(var.key).is_none());
            let new = |had: &[bool], has: &[bool]| {
            let path = (!searched).then(|| tc.refl(at.cx, ty)).flatten()?;
            let short = at.part.and_then(|_| tc.eta_short(v));
            let Some((dom, pi)) = tc.term_pi(ty) else {
            let spent = |rules: &Rules| (rules.spent && outermost).then_some(true);
            let x = bare_lambda(tc, x);
            let x = match *arg {
            let x = notes.iter().find(|it| it.0 == key)?.1;
            let x = tc.fold(x);
            marks: None,
            n,
            noted,
            noted.give_up_at = Some(self.breaks_off_at());
            noted.levels.extend(levels);
            noted.terms.extend(new.map(|var| (var.key, x.0)));
            of_type: (at.cx, ty),
            Ok((turns, left)) if !turns.is_empty() && !self.spent => {
            Ok(_) => self.cut.truncate(cut),
            Ok(it) => it,
            Ok(mut it) => {
            Ok(own) => own,
            proof: tc.app(head, &args),
            return found;
            return match premise {
            return None;
            return None;
            return Ok(Err(None));
            return Ok(Err(None));
            return Ok(Err(None));
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(Ok(found));
            return Ok(Ok(proof));
            return Ok(Ok(self.has.givens[k].val));
            return Ok(Some(it));
            return Ok(Vec::new());
            return t;
            return;
            return;
            round: Some(at.inside),
            search::condition(tc, cx, self, ty, height)?
            self.by_eta.wanted = true;
            self.by_simp(tc, cx, ty)?.ok_or_else(|| spent(self))
            self.kept.asked += u64::from(premise);
            self.put_marks(had);
            self.put_marks(marks);
            self.rounds.left_open = true;
            self.rounds.may_differ(Some(n));
            self.rounds.wanted.parts = true;
            self.tried.push(k);
            served = [new(&had.0, &has.0), new(&had.1, &has.1)];
            served: Default::default(),
            Some(tc.m.later_in(at.cx.env, path))
            tc.is_of(cx, x, ty).then_some(x)
            tc.m.quote_at(cx, x, ty)
            tc.matcher.cut_short.set(true);
            tc.tells_what_is_open(tc.at);
            to,
            told.not_applied(n, why);
            true => How::Computed,
            true => looks.candidate(tc, at.cx, vars, side, place),
            true => Why::NotOfItsType,
            ty = tc.m.pi_cod(pi, x);
            u64::MAX => compared(tc),
            used: it.of.settled_by.clone(),
            written.of(tc, at.cx, (short.unwrap_or(v), at.ty), How::Letter)
            written.order(tc, at.cx.depth, a, b).is_lt()
            |p: &u32| (filling.noted.levels.iter().chain(&of.settled_levels)).any(|it| it.0 == *p);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if looks_up_last {
            } else if self.reads_beneath(filling.n) {
            } else {
            };
            };
            };
            };
        !it.of.open.is_empty()
        &mut self,
        &mut self,
        &mut self,
        (!misfit).then_some(())?;
        (!noted.late || self.reads_beneath(n)).then_some(noted)
        (key, ty): (Key, Val),
        (key, ty, pi): (Key, Val, Val),
        (of.levels_by(tc, cx, &filling.noted)).ok_or(Some(Why::LevelNotShown))
        (read.misfit && tc.matcher.other_roads.asked()).then_some(())?;
        (self.m.conv_ty(depth, at, at_one) && self.m.conv(depth, at, from, to)).then_some(())?;
        *read = Beneath { terms, misfit };
        // (a look-up may come out otherwise under other variables)
        // (quoted, so that the goal's own `let`s stay)
        // (the count is this condition's, and does not stop the rounds that asked)
        // (what the place may show under a binder comes before an instance that may be another)
        // by another road: what has been found may let the side compute to what the place shows
        /// if the equation was read under binders: whether it differed there at each place that lacked the argument
        /// nothing later depends on it
        /// the argument's type
        a_premise: bool,
        add_new(&mut told.at_a_numeral, numeral.then_some(n));
        at: &Place,
        at_a_numeral: bool,
        differs: Option<bool>,
        filling.marks.get_or_insert_with(|| self.marks());
        filling: &mut Filling,
        filling: &mut Filling,
        for (_, why) in told.not_applied.iter_mut().filter(|it| it.0 == n) {
        for (arg, x) in it.of.args.iter().zip(so_far) {
        for (j, arg) in of.args.iter().enumerate() {
        if !of.levels.iter().all(shown) {
        if !premise && tc.ends(ty).is_none() {
        if !self.rounds.second {
        if at.part.is_some() && !self.rounds.on.parts {
        if filling.beneath.is_none() {
        if it.gives != Gives::Proof {
        if let found @ Some(_) = shown(tc, &read.terms) {
        if let Some(found) = looked_up.or_else(|| constant(tc)) {
        if let Some(had) = filling.marks {
        if let Some(it) = premise
        if let Some(k) = given.filter(|_| !searched) {
        if let Some(proof) = self.proved(tc, at.cx, ty, premise)? {
        if let Some(why) = why.filter(|_| misfit != Some(true)) {
        if looks_up && at.inside {
        if may_show || unread && self.rounds.second {
        if noted.shown_by_eta && self.by_eta.held_back {
        if of.levels.is_empty() {
        if outermost {
        if proof.is_none() {
        if self.has.equations.is_empty() || tc.is_open(cx, ty) {
        if self.rewrites {
        if self.rounds.depth > 0 {
        if self.rounds.depth >= NESTED {
        if tc.m.infers(t) {
        let (came, mut served) = (came?, <[Vec<usize>; 2]>::default());
        let (equations, tried) = (self.has.equations.clone(), self.tried.len());
        let (from, to, at) = self.ends(ty)?;
        let (head, args, states) = match self.filled(tc, filling)? {
        let (height, cut) = (self.left.0, self.cut.len());
        let (it, &Place { cx, v, ty, .. }) = (filling.it, filling.at);
        let (it, cx) = (filling.it, filling.at.cx);
        let (looked, mut applied) = (tc.look_ups(), (self.rounds.on.applied, false));
        let (mut vars, mut noted) = (it.of.vars(false), Binds::default());
        let (of, at, j) = (&filling.it.of, filling.at, so_far.len());
        let (of, cx) = (&filling.it.of, filling.at.cx);
        let (of, cx) = (&filling.it.of, filling.at.cx);
        let (path, depth) = (self.m.force(ty), cx.depth as usize);
        let (premise, unread) = (of.premise(tc).get(j) == Some(&true), filling.noted.unread);
        let (terms, _, misfit) = tc.beneath(cx, it.of.vars(false), (side, filling.at.v), &noted);
        let (vars, side, place) = (it.of.vars(false), (it.from, it.ty), (at.v, at.ty.some()));
        let [was, will] = [at.v, to].map(|v| {
        let args = Vec::from_iter(args.into_iter().map(written));
        let at_one = self.m.family(path, one);
        let bare = |tc: &mut Tc, x| {
        let came = if premise {
        let came = self.confirmed(tc, &mut filling);
        let constant = self.path(end);
        let constant = |tc: &mut Tc| {
        let depth = cx.depth as usize;
        let end = self.m.quote_at(cx, from, at);
        let end = self.m.shift(end, 1);
        let fits = |it: &Given| tc.m.conv_ty(at.cx.depth as usize, ty, it.ty);
        let given = (!searched || in_brackets)
        let head = self.lemma_term(&of.lemma, cx.depth, own);
        let how = match self.rounds.on.computed {
        let ill_typed = Why::ill_typed(of);
        let in_brackets = of.in_brackets.get(j) == Some(&true);
        let it = &self.has.equations[n];
        let looked_up = (looks_up && !looks_up_last)
        let looks = LooksUp {
        let looks_up = in_brackets && given.is_none();
        let looks_up_last = looks_up && may_show;
        let marks = self.marks();
        let may_show = unread && tc.mentions_its_variable(pi);
        let mut args = Vec::with_capacity(of.args.len());
        let mut compared = |tc: &mut Tc| {
        let mut filling = Filling {
        let mut noted = filling.noted.clone();
        let noted = match self.rewrites {
        let noted = noted?;
        let numeral = matches!(why, Some(Why::NotSupplied { at_a_numeral, .. }) if at_a_numeral);
        let one = self.m.run_of(&[Val::ONE]);
        let outer = self.rounds.trying.replace(n);
        let outermost = self.rounds.depth == 0;
        let own = match self.levels(tc, filling) {
        let proof = match self.rounds_of_their_own(tc, cx, ty)? {
        let read = filling.beneath.as_mut()?;
        let searched = premise && self.rewrites;
        let shown =
        let shown = |tc: &mut Tc, notes: &[(Key, Val)]| {
        let side = tc.written_in(cx, it.from, &it.of.open, &noted.terms, &noted.levels)?;
        let sides = match it.gives {
        let Some((from, to)) = sides.map(turned).filter(|sides| match it.gives {
        let Some((head, mut ty)) = tc.lemma_at(cx, of, &own) else {
        let Some(misfit) = misfit.filter(|it| *it || !supplied) else {
        let steps = self.breaks_off_at().saturating_sub(tc.steps());
        let supplied = !matches!(why, Some(Why::NotSupplied { .. }));
        let told = &mut self.told;
        let turned = |(a, b)| if it.back { (b, a) } else { (a, b) };
        let ty = match own {
        let ty = tc.m.quote(self.cx, self.ty);
        let why = match came {
        let written = &mut self.kept.written;
        let written = &mut self.kept.written;
        let written = |(x, ty)| {
        match came {
        match of.is_plain() {
        match self.give_up_at {
        n: usize,
        noted.noted_in = true;
        noted: Binds,
        of_type: (Cx, Val),
        Ok(came.ok())
        Ok(Err(Some(Why::NotSupplied {
        Ok(None)
        Ok(Ok((head, args, ty)))
        Ok(Ok(Instance {
        Ok(proof.map(|it| tc.m.later_in(cx.env, it)))
        self.check(cx, constant, ty).is_ok().then_some(constant)
        self.kept.asked += u64::from(premise);
        self.kept.no_steps += u64::from(matches!(why, Some(Why::AsWritten | Why::NotSmaller)));
        self.kept.stirred += u64::from(noted.is_some() || applied.1 || tc.look_ups() > looked);
        self.left.0 = height;
        self.read_beneath(tc, filling);
        self.rounds.met_eta |= noted.shown_by_eta;
        self.rounds.second
        self.rounds.trying = outer;
        self.rounds.wanted.applied |= applied.1 && at.part.is_none();
        self.rounds.wanted.computed |= !(self.rewrites || self.rounds.on.computed);
        self.spent &= !outermost;
        self.tells(n, why, filling.beneath.map(|it| it.misfit));
        self.tried.truncate(tried);
        shown(tc, &read.terms)
        so_far: &[(Val, Val)],
        so_far: &[(Val, Val)],
        Some((head, ty))
        tc.mk(Node::The(ty, t))
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        vars.sides = true;
        written.alike(tc, was, will)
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
        } else {
        }) else {
        }))
        })))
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
    ) -> Came<Val> {
    ) -> Option<Val> {
    ) -> Res<Option<Instance>> {
    *it.known.permutes.get_or_init(|| {
    /// `misfit`: of the reading under binders, if it was made. An equation that differs there does not look fitting.
    /// `NONE`: it stands as a type, for ↔ steps
    /// A proof of the path type `ty` by rounds that rewrite something and leave what the constant path closes. After a no the marks are
    /// A proof that is sought: of a premise by the search, of another path by the same list.
    /// A term for the place, with the place's type ascribed if it does not tell its own.
    /// A value of type `ty` for the next argument, which `pi` binds and the match has not shown: a given, a look-up, the constant path, a
    /// as before.
    /// From a match: the other arguments are supplied, all are held to their types, and the step is confirmed.
    /// it fits by η at a record
    /// Marks and `tried` are left as they were. After a no, `told` has the reason.
    /// Of an argument that does not have its type.
    /// proof, and last what shows under binders.
    /// Reads under binders, once. The levels that are found there count at once.
    /// The constant path, if it has the type `ty`.
    /// the equations and givens that served in rounds for its side conditions; these and `used` are marked when the round stands
    /// the givens that it uses
    /// the lemma at its levels and arguments, a term of the place's context whose type is inferred
    /// The lemma at its levels, its arguments with their types, and what it then states. Each argument is typed at those before it.
    /// The lemma at the levels `own` and before any argument, as a term of `cx` with its type.
    /// The lemma's own levels, in order.
    /// the marks before its first side condition
    /// The match of equation `n` at the place, by the means of the round in progress. One that is late waits for the reading under binders.
    /// these two as in `walk::Here`
    /// what the place becomes, as the lemma writes it; `NONE` of `Gives::Proof`
    /// What the place shows under binders for an argument of type `ty`. `so_far`: the arguments before it.
    /// Whether the first is smaller than the second, in the order on written forms.
    /// Whether the place is written as what it would become. A function part is taken short of η.
    /// Whether the reading under binders is on. If not, it is wanted for this equation.
    AsWritten,
    at: &'e Place,
    beneath: Option<Beneath>,
    CongruenceDoesNotTake,
    CongruenceNotShown,
    fn confirmed(&mut self, tc: &mut Tc, filling: &mut Filling) -> Came<Instance> {
    fn filled(&mut self, tc: &mut Tc, filling: &mut Filling) -> Came<(Tm, Vec<(Val, Val)>, Val)> {
    fn is_smaller(&mut self, tc: &mut Tc, at: &Place, both: [Val; 2]) -> bool {
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)> {
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)>;
    fn levels(&mut self, tc: &mut Tc, filling: &mut Filling) -> Result<Vec<Level>, Option<Why>> {
    fn proved(&mut self, tc: &mut Tc, cx: Cx, ty: Val, premise: bool) -> Res<Option<Val>> {
    fn read_beneath(&mut self, tc: &mut Tc, filling: &mut Filling) {
    fn reads_beneath(&mut self, n: usize) -> bool {
    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm> {
    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm>;
    fn shown_beneath(
    fn stays_as_written(&mut self, tc: &mut Tc, at: &Place, to: Val) -> bool {
    fn supplied(
    fn tells(&mut self, n: usize, why: Option<Why>, misfit: Option<bool>) {
    IllTypedAsSettled,
    it: &'e Equation,
    LevelNotShown,
    marks: Option<Marks>,
    misfit: bool,
    n: usize,
    noted: Binds,
    NotOfItsType,
    NotSmaller,
    NotSupplied {
    pub by_eta: bool,
    pub cx: Cx,
    pub fn by_simp(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Res<Option<Val>> {
    pub fn fit(&mut self, tc: &mut Tc, n: usize, at: &Place) -> Option<Binds> {
    pub fn ill_typed(of: &Copied) -> Why {
    pub inside: bool,
    pub part: Option<bool>,
    pub proof: Tm,
    pub served: [Vec<usize>; 2],
    pub to: Val,
    pub ty: Val,
    pub used: Vec<usize>,
    pub v: Val,
    pub(super) fn completed(
    pub(super) fn inferring(&self, tc: &mut Tc, t: Tm) -> Tm {
    terms: Vec<(Key, Val)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
#[derive(Clone)]
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One instance of an equation at a place, with its side conditions (s4 §4.13).
/// `Err`: the reason, if there is one to tell.
/// An equation at arguments that make its side the place, where that is a step.
/// An instance while its arguments are filled.
/// How many proofs by the same list may lie one inside another.
/// What the reading under binders has found, and whether some pair of binders did not fit.
/// Where an equation is tried.
/// Whether its other side is its side with a bare argument for each argument.
/// Why an equation that looks fitting was not applied.
const NESTED: u32 = 2;
impl Applies for Tc<'_, '_> {
impl Place {
impl Rules {
impl Why {
pub enum Why {
pub fn permutes(tc: &mut Tc, it: &Equation) -> bool {
pub struct Instance {
pub struct Place {
pub trait Applies {
struct Beneath {
struct Filling<'e> {
type Came<T> = Res<Result<T, Option<Why>>>;
use antt_values::{Cx, Level, Node, Tm, Val};
use crate::added::*;
use crate::lemma::Arg;
use crate::matcher::{Binds, Key, LooksUp};
use crate::no::Res;
use crate::rules::{Copied, Equation, FITS, Given, Gives, HEIGHT, Marks, Rules, bare_lambda};
use crate::search;
use crate::tc::Tc;
use crate::written::How;
use super::add_new;
use super::rounds::Short;
}
}
}
}
}
}
}
}
}
}
}
