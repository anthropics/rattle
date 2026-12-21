
































                            cx = inner;
                            let (inner, x, y) = self.bind(tc, cx, (a, b), false);
                            xs.push(x);
                            ys.push(y);
                        !self.b.noted_in && tc.m.conv_ty(cx.depth as usize, ours, its)
                        (inner, x, x, At::Unknown)
                        (inner, x, y, At::Body((ours, x), (its, y)))
                        if yes {
                        let (inner, x) = tc.m.assume(cx, sort);
                        let (inner, x, y) = self.bind(tc, cx, doms, convert);
                        let a = tc.m.eval_with(tc.m.scope_of(p), &xs, a);
                        let b = tc.m.eval_with(tc.m.scope_of(t), &ys, b);
                        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
                        let yes = self.fit(tc, cx, (a, b), At::Unknown);
                        self.kept.untyped += u64::from(sort == Val::NONE && !self.vars.sides);
                        yes
                        }
                    && ours.iter().zip(its).all(|(&a, &b)| {
                    (Binder::Cof, Binder::Cof) => Val::COF_SORT,
                    (Binder::Dim, Binder::Dim) => Val::INTERVAL,
                    (Binder::Term, Binder::Term) => Val::NONE,
                    _ => Binder::Term,
                    _ => return true,
                    None => {
                    return false;
                    Some((ours, its, convert)) => {
                    View::Lam(its, _) => its,
                    || (self.at_the_notes(tc, cx, ours)).is_some_and(|ours| {
                    }
                    }
                    })
                    })
                .is_some_and(|ours| tc.m.conv_ty(cx.depth as usize, ours, its))
                // (a stuck function is read as its expansion)
                _ => 1,
                break;
                break;
                continue;
                continue;
                if !self.fit(tc, cx, doms, At::Unknown) {
                labels == its_labels
                let (inner, x, y) = self.bind(tc, cx, doms, false);
                let (inner, x, y, at) = match pis.flatten() {
                let (mut cx, mut xs, mut ys) = (cx, Vec::new(), Vec::new());
                let (ours, its) = self.types_at(tc, self.under.as_ref()?.positions[whole])?;
                let bodies = (tc.m.app(p, x), tc.m.app(t, y));
                let cods = (tc.m.pi_cod(p, x), tc.m.pi_cod(t, y));
                let doms = (tc.m.pi_dom(p), tc.m.pi_dom(t));
                let its = match its {
                let pis = (sort == Val::NONE).then(|| self.function_types(tc, cx, at));
                let r = tc.m.raw([r]);
                let sort = match (ours, its) {
                None => return of_a_constant(tc, v, own - 1 - after),
                None => self.b.terms.push((key, v)),
                self.b.missed.asks_for_bundles() && tc.is_still_paid(Costly::UnderBinders);
                self.back_to(mark);
                self.fit(tc, inner, bodies, at)
                self.fit(tc, inner, cods, At::Unknown)
                self.spoil(var.key);
                self.spoil(var.key);
                self.types_fit(tc, cx, (ours, its))
                Some((tc.m.family(p, r), tc.m.family(t, r)))
                Some((type_of_part(tc, p, ours, k)?, type_of_part(tc, t, its, k)?))
                Some(_) => {}
                Some(left) => (v, after) = (tc.m.below(v), left),
                Some(old) if differ(tc, base, old, v) => self.spoil(key),
                under.spoiled.push(key);
                View::App(_, all) | View::Call(.., all) | View::Rigid(.., all) => all.len(),
                }
                };
                };
                };
            && ty.is_none_or(|ty| self.types_fit(tc, cx, (var.ty, ty)))
            (ours, _) => ours.is_some() || !self.b.noted_in,
            (Some(ours), Some(its)) => {
            (View::Lam(ours, _), its) if matches!(its, View::Lam(..)) || t.stuck() => {
            (View::Pi(..), _) => {
            (View::RecTy(labels, ours), View::RecTy(its_labels, its)) => {
            .filter_map(|it| Some((*it, self.b.of(it.key)?)))
            .flatten()
            .then(|| self.closed_over(tc, cx, &[], t))
            .unzip();
            _ => true,
            all.push(x);
            At::Argument(p, t, k) => Some((of_a_constant(tc, p, k)?, of_a_constant(tc, t, k)?)),
            At::Body(p, t) => Some((tc.m.pi_cod(p.0, p.1), tc.m.pi_cod(t.0, t.1))),
            At::End(p, t, r) => {
            At::Frame(p, t, after) => Some((framed(tc, p, after)?, framed(tc, t, after)?)),
            At::Part(whole, (p, t), k) => {
            At::Unknown => None,
            base,
            f = tc.m.out().lam(name, Binder::Term, f);
            false => (inner, tc.m.var(cx.depth as usize, ours), y),
            FIELDS
            firm: firm.terms.len(),
            if !(base.depth..cx.depth).contains(&l) {
            if !(bundles && self.whole(tc, cx, both, Look::default())) {
            if all.contains(&x) {
            if differ(tc, cx, old, t) {
            if self.fit(tc, cx, both, At::Unknown) {
            if typed && ty.is_some_and(|ty| !self.comes_to(tc, cx, (old, over), (t, ty))) {
            inside: 0,
            it.inside += 1;
            it.inside -= 1;
            it.inside == 1
            it.misfit |= outermost && !yes;
            k += 1;
            let &Frame::App(x) = frame else { break };
            let (inner, x) = tc.m.assume(cx, Val::NONE);
            let (ty, args) = tc.m.function(v);
            let at = tc.m.apps(f, over.iter().copied());
            let bundles =
            let dom = self.read_over(tc, cx, &over[..k], dom)?;
            let dom = tc.m.type_of(over[k]);
            let live = !under.spoiled.contains(&key);
            let mark = self.mark();
            let own = match tc.m.view(v) {
            let Some(both) = live.then(|| self.types_of(tc, cx, note)).flatten() else {
            let typed = over.iter().all(|&x| tc.m.type_of(x) != Val::NONE);
            let View::Var(l) = tc.m.view(x) else { break };
            let x = tc.m.force(x);
            let x = tc.m.value_at(cx, l);
            match after.checked_sub(own) {
            match self.b.of(key) {
            misfit: false,
            pi = tc.mk(Node::Pi(dom, pi));
            positions: Vec::new(),
            return (inner, x, x);
            return false;
            return false;
            return false;
            return false;
            return read(self, None);
            return read(self, tc);
            return self.a_function(tc, cx, (var, s), &over, front);
            return self.a_function(tc, cx, (var, s), &over, t);
            return self.takes_the_front(tc, cx, var, s, t);
            return Some(t);
            return true;
            return true;
            return true;
            return true;
            return true;
            self.b.missed = Misses::default();
            self.back_to(mark);
            self.back_to(mark);
            self.back_to(mark);
            spoiled: Vec::new(),
            tc.m.along(ty, args.to(k), true).some()
            tc.m.conv(cx.depth as usize, ty, at, t)
            tc.m.send(&mut ren, x, to);
            tc.m.type_of(s.head)
            tc.m.view(its),
            tests: false,
            true => (inner, y, y),
            var.ty
            View::Interval | View::CofSort | View::ProofSort(_)
            writing.put(k, var, notes[k]);
            || (self.at_the_notes(tc, cx, ours))
            || convert
            || form.as_universe().is_some()
            || form.stuck()
            || form.tag() == Tag::Data
            || self.convert_at_the_notes(tc, cx, (ours, its));
            }
            }
            }
            }
            }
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
        &mut self,
        &mut self,
        &mut self,
        (convert || guesses && self.types_fit(tc, cx, doms)).then_some((ours, its, convert))
        (f, over): (Val, &[Val]),
        (ours, its): (Val, Val),
        (ours.tag() == Tag::Pi && its.tag() == Tag::Pi).then_some(())?;
        (ren.lets, ren.stamp) = (base.lets, tc.m.stamp());
        (ren.prefix, ren.dst) = (base.depth, base.depth + over.len() as u32);
        (self.under.as_mut().expect("a second reading").positions).truncate(number);
        (self.under.as_mut().expect("a second reading").spoiled).push(key);
        (self.under.as_ref()).is_some_and(|it| it.spoiled.contains(&key))
        (self.under.as_ref()).is_some_and(|it| self.b.terms[..it.firm].iter().any(|it| it.0 == key))
        (t, ty): (Val, Val),
        (var, s): (Var, &Spine),
        (View::Con(c, _), _) if tc.builds(c, ty) => tc.m.con_ref(c).at,
        (View::Rec(labels, _), View::RecTy(..) | View::Record(..)) if labels == tc.m.labels(ty) => {
        );
        // (a guess of another type is no fit)
        // (binders in there have to fit)
        // (where bundles were put into the pattern, a rigid variable has its type at them)
        _ => return None,
        all
        convert: bool,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        else {
        f.is_some()
        for (&x, to) in over.iter().zip(base.depth..) {
        for (k, var) in vars.iter().enumerate() {
        for (key, v) in new {
        for _ in over {
        for frame in frames {
        for k in (0..over.len()).rev() {
        if !over.is_empty() {
        if !self.frames(tc, cx, (s, from), (&its, front)) {
        if !yes {
        if !yes {
        if cx.depth == base.depth {
        if from == s.frames.len() {
        if let Some(it) = &mut self.under {
        if let Some(old) = self.b.of(var.key) {
        if let Some(old) = self.b.of(var.key) {
        if self.b.by_normal_forms {
        if self.b.in_a_type {
        if self.is_firm(var.key) || self.is_spoiled(var.key) {
        if self.is_firm(var.key) || self.is_spoiled(var.key) {
        if self.tests() {
        if self.vars.sides && is_a_term {
        let (base, mut all) = (self.base(), Vec::new());
        let (base, mut ren) = (self.base(), Ren::own(cx));
        let (cx, mut k) = (under.base, under.firm);
        let (inner, y) = tc.m.assume(cx, its);
        let (mut f, name) = (self.read_over(tc, cx, over, t)?, tc.m.name("x"));
        let (ours, its) = self.types_at(tc, at)?;
        let (vars, notes): (Vec<_>, Vec<_>) = live
        let [ours, its] = [ours, its].map(|it| tc.m.force(it));
        let base = self.base();
        let convert = tc.m.conv_ty(cx.depth as usize, doms.0, doms.1);
        let doms = (tc.m.pi_dom(ours), tc.m.pi_dom(its));
        let f = fits.then(|| self.closed_over(tc, cx, over, t)).flatten();
        let fits = match (tc.m.along(whole, ours, false).some(), ty) {
        let form = tc.m.force(its);
        let framed = |tc: &mut Tc, mut v, mut after: usize| loop {
        let from = own + over.len();
        let front = guesses.then(|| self.front(tc, t, s.frames.len() - from, true));
        let front = tc.cut(&its, front);
        let guesses = self.vars.may_guess && tc.fold(t).neutral() && tc.matcher.guesses.asked();
        let guesses = self.vars.may_guess && tc.matcher.guesses.on;
        let is_a_term = !matches!(
        let its = tc.m.open(its);
        let live = (self.vars.terms.iter()).filter(|it| !self.is_spoiled(it.key));
        let mark = self.mark();
        let mark = self.mark();
        let mut pi = self.read_over(tc, cx, over, ty)?;
        let mut writing = tc.writing(cx, &vars, &self.b.levels);
        let new = self.b.terms.splice(firm.., others).collect::<Vec<_>>();
        let number = under.positions.len();
        let of_a_constant = |tc: &mut Tc, v, k| {
        let others = self.b.terms.split_off(firm);
        let ours = s.arguments().skip(var.own as usize).take(over.len());
        let ours = tc.m.run_of(&Vec::from_iter(ours));
        let outermost = self.under.as_mut().is_some_and(|it| {
        let over = self.bound_arguments(tc, cx, &s.frames[own..]);
        let own = var.own as usize;
        let pi = self.type_over(tc, cx, over, ty);
        let shared = !is_a_term
        let Some(&Under { base, firm, .. }) = self.under.as_ref() else {
        let Some((its, front)) = front.flatten() else {
        let Some(t) = (!self.tests())
        let Some(under) = self.under.as_mut().filter(|_| told) else {
        let t = tc.m.put_for(t, cx.depth, &terms?);
        let t = tc.written_over(&writing, ty)?;
        let terms: Option<Vec<_>> = notes.iter().map(|&it| tc.reading(cx, it)).collect();
        let told = !matches!(at, At::Unknown);
        let ty = tc.type_in(cx, front);
        let ty = tc.type_in(cx, t);
        let whole = if s.head.tag() == Tag::Var {
        let yes = read(self, Some(number));
        let yes = read(self, tc);
        let yes = self.fit(tc, cx, both, At::Unknown);
        let yes = self.inside(tc, cx, both, at);
        match (tc.m.view(p), tc.m.view(t)) {
        match at {
        match shared {
        ours == its
        over: &[Val],
        pi.is_some_and(|pi| tc.is_of(self.base(), f, pi)) && {
        self.alone_under(tc, cx, var, front)
        self.b.terms.extend(f.map(|f| (var.key, f)));
        self.b.terms.push((var.key, t));
        self.under.as_mut().expect("a second reading").inside += 1;
        self.under.as_mut().expect("a second reading").inside -= 1;
        self.under.as_ref().expect("a second reading").base
        self.under.as_ref().is_some_and(|it| it.inside > 0)
        self.under.as_ref().is_some_and(|it| it.tests)
        self.under.as_ref().map_or(cx, |it| it.base)
        Some(tc.m.eval_in(base.env, f))
        Some(tc.m.eval_in(cx.env, t)).filter(|&it| !tc.is_open(cx, it))
        Some(tc.m.eval_in(self.base().env, pi))
        t: Val,
        tc.m.meter.probe();
        tc.m.read(&ren, v).ok()
        tc.sort(cx, t).ok()?;
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        true
        Under {
        under.positions.push(at);
        while let Some(&note @ (key, _)) = self.b.terms.get(k) {
        yes
        yes
        yes
        yes || outermost
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
        };
        };
        };
        };
        };
    ((terms, levels, under.misfit), yes)
    ) -> (Cx, Val, Val) {
    ) -> bool {
    ) -> bool {
    /// `read` goes by the firm notes alone, and what it notes is then held against the others.
    /// `read` reads the parts of values at this position, which it may name by the number that it is handed.
    /// A pair of binders gives all its notes or none. If an outermost pair does not fit, that is reported, and the other parts are still read.
    /// A pair of binders has been entered.
    /// A variable whose first frame is an application.
    /// A variable with no frame takes a place that names none of the variables which this reading has bound.
    /// Each new note's type is held against its variable's by a first reading, which may settle more. A note of an impossible type is dropped.
    /// how many pairs of binders are around
    /// One more variable. The context has it at the place's domain. The pattern has it at its own where the two may differ in what
    /// so many notes are the first reading's
    /// the context of the match, in which all notes lie
    /// The context outside all binders that a second reading has entered.
    /// The first reading has noted it, so it fits anything.
    /// The function types of two λs, if their positions tell them and their domains agree; and whether these convert as they stand.
    /// The leading arguments that are distinct variables of this reading's binders, as the place has them.
    /// The place as a function of these bound variables, in the context of the match.
    /// the positions of the values whose parts are being read, the outermost first
    /// the reading only tests: a variable that has no note fits nothing
    /// The type of such a function, whose body has the type `ty`.
    /// The type with the notes put in, if nothing is open in it then and it is well formed. It is checked as a term, before it is evaluated.
    /// The types of the two positions.
    /// The value as a term of the match's context under these bound variables; none, if it names another.
    /// the variable computes to, as the ends of a path do.
    /// The variable's first arguments are these bound variables.
    /// the variables that get no note from this reading
    /// Two types, read for what they settle; after a no the notes are as before.
    /// Two types, the first with the notes put in.
    /// Whether `f` is a function of these bound variables into `ty`, and comes to `t` at them.
    agree(tc, cx, old, new).or_else(|| agree(tc, cx, new, old)) == Some(false)
    base: Cx,
    cx: Cx,
    firm: &Binds,
    firm: usize,
    fit.under = Some(Under::new(cx, firm));
    Fit::new(vars, &mut b, false, None).hold_to_their_types(tc, &mut under);
    fn a_function(
    fn at_the_notes(&mut self, tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
    fn base(&self) -> Cx {
    fn bind(
    fn bound_arguments(&mut self, tc: &mut Tc, cx: Cx, frames: &[Frame]) -> Vec<Val> {
    fn closed_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], t: Val) -> Option<Val> {
    fn comes_to(
    fn convert_at_the_notes(&mut self, tc: &mut Tc, cx: Cx, (ours, its): (Val, Val)) -> bool {
    fn function_types(&mut self, tc: &mut Tc, cx: Cx, at: At) -> Option<(Val, Val, bool)> {
    fn hold_to_their_types(mut self, tc: &mut Tc, under: &mut Under) {
    fn inside(&mut self, tc: &mut Tc, cx: Cx, (p, t): (Val, Val), at: At) -> bool {
    fn is_firm(&self, key: Key) -> bool {
    fn is_spoiled(&self, key: Key) -> bool {
    fn new(base: Cx, firm: &Binds) -> Under {
    fn read_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], v: Val) -> Option<Tm> {
    fn spoil(&mut self, key: Key) {
    fn type_over(&mut self, tc: &mut Tc, cx: Cx, over: &[Val], ty: Val) -> Option<Val> {
    fn types_at(&mut self, tc: &mut Tc, at: At) -> Option<(Val, Val)> {
    fn types_fit(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val)) -> bool {
    inside: u32,
    let (ty, all) = (tc.m.force(ty), tc.m.parts(v));
    let levels = b.levels.split_off(firm.levels.len());
    let mut b = firm.clone();
    let mut fit = Fit::new(vars, &mut b, false, None);
    let mut terms = b.terms.split_off(firm.terms.len());
    let mut under = fit.under.take().expect("a second reading");
    let which = match (tc.m.view(v), tc.m.view(ty)) {
    let yes = read(&mut fit, tc);
    positions: Vec<At>,
    pub fn alone_under(&mut self, tc: &mut Tc, cx: Cx, var: Var, t: Val) -> bool {
    pub fn apart(&mut self, tc: &mut Tc, read: impl FnOnce(&mut Self, &mut Tc) -> bool) -> bool {
    pub fn applied_under(&mut self, tc: &mut Tc, cx: Cx, var: Var, s: &Spine, t: Val) -> bool {
    pub fn enter(&mut self, tc: &mut Tc, cx: Cx, both: (Val, Val), at: At) -> bool {
    pub fn is_inside(&self) -> bool {
    pub fn outside(&self, cx: Cx) -> Cx {
    pub fn tests(&self) -> bool {
    pub fn within(&mut self, at: At, read: impl FnOnce(&mut Self, Option<usize>) -> bool) -> bool {
    pub misfit: bool,
    pub spoiled: Vec<Key>,
    pub tests: bool,
    read: impl FnOnce(&mut Fit, &mut Tc) -> bool,
    Some(tc.m.entry_type(ty, which, k, |_, j| all.get(j)))
    tc: &mut Tc,
    terms.retain(|it| !under.spoiled.contains(&it.0));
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
    }
    }
    }
    }
    }
    }
    }
    };
) -> (Noted, bool) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (Dale Miller's patterns, 1991).
//! The second reading, under binders. A variable that is applied to distinct bound variables has one solution
/// The type of part `k` of a constructor or record of type `ty`.
/// Two values for one variable are known not to be one, at the type that either tells.
/// What `read` adds to the notes of a first reading, and its answer outside the binders.
/// What a second reading keeps.
fn differ(tc: &mut Tc, cx: Cx, old: Val, new: Val) -> bool {
fn type_of_part(tc: &mut Tc, v: Val, ty: Val, k: usize) -> Option<Val> {
impl Fit<'_> {
impl Under {
pub(super) fn beneath(
pub(super) struct Under {
use antt_values::{Binder, Cx, FIELDS, Node, Ren, Tag, Tm, Val, View};
use crate::tc::Tc;
use super::bundles::{Look, Misses};
use super::fit::{At, Fit, agree};
use super::{Binds, Costly, Frame, Key, Noted, Spine, Var, Vars};
}
}
}
}
}
}
