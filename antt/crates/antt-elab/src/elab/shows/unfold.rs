































                            .any(|a| matches!(a, Some(Argument::Variable(m)) if *m == l))
                            .then(|| crate::elab::termmap::shifted(ts, of, 0, l - at));
                            _ => None,
                            arguments,
                            by,
                            by_a_blank: name.1,
                            constant,
                            K::Prf => Some(Argument::Proof),
                            K::Var(i) => Some(Argument::Variable(depth - 1 - i.0)),
                            levels,
                            name: name.0,
                            stuck: computes_to(ts, plan.ty, at).is_none(),
                        && (by.0..depth).all(given)
                        && let Some(arguments) = arguments.iter().rev().copied().collect()
                        && let Some(plan) = lifts.plan(constant)
                        && plan.body.is_none()
                        (arguments.iter())
                        .all(|k| ts.level_arg(levels, k) == ts.level_arg(it.levels, k))
                        .find_map(|(it, field)| (it == label).then_some(field))?,
                        .map(|(label, value)| (value, depth, on(Some(label)), name)),
                        .map(|k| ts.field(all, k))
                        _ => true,
                        Argument::Variable(l) if l < it.by.0 => ts.get(*u) == variable(l),
                        arguments.push(match ts.get(u) {
                        at -= 1 + i.0;
                        body
                        continue;
                        entries[at as usize]?
                        fits &= body.is_some();
                        held.push(Held {
                        it
                        K::App(written, self.put_under(ts, s, (over, u), end, under))
                        labels.push(label);
                        let body = el.what_follows_in(it)?.and_then(small);
                        let bound = |a: &Argument| matches!(a, Argument::Variable(l) if *l == next);
                        let filled = el.metas.zonk_to_show_what_the_kernel_shows(ts, whole);
                        let u = given[it.arguments.iter().position(bound)?];
                        next += 1;
                        part = f;
                        return (labels.is_empty() && at < l)
                        todo.push((filled, depth, by, (name.0, true)));
                        });
                        });
                    && (0..levels.len())
                    && (it.arguments.iter().zip(&given)).all(|(a, u)| match *a {
                    && it.arguments.len() == given.len()
                    ((0..fields.len()).map(|k| ts.field(fields, k)))
                    (l, Vec::new()),
                    (name, false),
                    // (`plainly` drops the `let`s of the form's context, with which `equals` begins and none of which it names)
                    _ => {
                    component(value, l).unwrap_or(value),
                    if let K::Def(constant, levels) = ts.get(part)
                    if matches!(ts.get(part), K::Meta(m) if !name.1 && el.metas.is_solved(m)) {
                    K::Proj(it, label) => {
                    K::Rec(all) if let Some(label) = labels.pop() => (0..all.len())
                    K::The(_, it) => it,
                    K::Var(i) if !labels.is_empty() => {
                    l,
                    let (e, all) = self.put_each_e((el, most), s, known, fits.then_some(e)?);
                    let (equals, mut fits) = (super::meta::plainly(ts, s, small(equals)?), true);
                    let (whole, mut arguments) = (part, Vec::new());
                    let e = termmap::map_nodes_of_a_graph(ts, s, equals, true, &mut |_, _, it| {
                    let given = |l| {
                    let past = termmap::past_the_annotation(ts, uncounted, body);
                    None => {
                    Some(label) => K::Proj(written, *label),
                    termmap::size_at_most(ts, e, most).and(all.then_some(e))
                    todo.push((past.unwrap_or(body), depth + 1, on(None), name));
                    while let K::App(f, u) = ts.get(part) {
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    });
                    };
                && given.len() < most?
                ))
                ),
                .is_some_and(antt_text::names::names_a_form)
                .then(|| self.def_body_read(d)?.term()),
                _ => {
                found = found.or_else(|| self.one_by(&|_, level| level == l));
                given.push(u);
                head = f;
                holds_one |= matches!(node, K::Def(d, _) if self.of(d).any(|it| it.by.0 < end));
                it.by.0 < end
                K::Lam(_, body) => {
                K::Rec(fields) => todo.extend(
                K::The(_, of) => todo.push((of, depth, by, name)),
                known.insert((d, most), e);
                let (value, name) = ((*entry)?, (*name)?.0);
                let e = e();
                let equals = self.equals(el, d)?;
                let mut e = || {
                named |= matches!(node, K::Def(d, _) if self.plan(d).is_some());
                of = match ts.get(of) {
                one = one || matches!(node, K::Def(d, _) if self.equals(el, d).is_some());
                return None;
                return None;
                return true;
                Some((
                written = ts.add(match step {
                }
                }
                });
                };
                };
            &|| reach.writable_in(el.terms(), depth).into(),
            *value = self.computed(el, *value, [most; 2]).unwrap_or(*value);
            ..HeldByLets::none(at)
            .collect();
            .filter(|((l, _), _)| !reach.display.matched.has(Lvl(*l)))
            .filter_map(|((l, entry), name)| {
            _ => cap,
            _ => over,
            all &= known[&(d, most)].is_some();
            at,
            branch: at.clone(),
            el,
            el.terms().for_each_reachable(&[t], |_, node| {
            for step in &it.by.1 {
            given.reverse();
            held,
            held: Vec::new(),
            if !known.contains_key(&(d, most)) {
            if !self.one_is_by(l) {
            InARecord::ValueOf(level) => level.min(over),
            InARecord::ValueOf(level) if level == over => crate::report::PRINT_CAP,
            known: Default::default(),
            let (mut of, mut labels, mut at) = (value, Vec::new(), l);
            let (mut written, mut next) = (ts.add(variable(it.by.0)), it.by.0);
            let fits = |it: &&Held| {
            let it = self.of(d).find(fits)?;
            let K::Def(d, levels) = ts.get(head) else {
            let K::Def(d, levels) = ts.get(node) else {
            let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
            let most = crate::report::GOAL_PRINT_CAP;
            let moved = (over, crate::elab::termmap::shifted(ts, value, 0, over - l));
            let mut given = Vec::new();
            let named = self.put_lets(el, moved, InARecord::ValueOf(l + 1));
            let on = |step| (by.0, [&by.1[..], &[step]].concat());
            let stays = lifts.named_in(ts, &[named]);
            let value = el.metas.zonk_to_show_what_the_kernel_shows(ts, value);
            let variable = |l: u32| K::Var(Ix(over + under - 1 - l));
            loop {
            match ts.get(part) {
            None => (Made::Unfolding.above(self.def_read(d)?.name))
            None => (self.seen.form_read(d)).map(|it| (it.name.to_string(), it.ty)),
            one.then(|| termmap::visiting_at_most(el.seen.stack(), super::SHOWN_STEPS, put))??;
            reach,
            return HeldByLets::none(at);
            return None;
            return t;
            return taken;
            Some(crate::evacuate::copied_in(ts, 0, &[t], &mut Map::default())[0])
            Some(plan) => (plan.body.is_none()).then(|| (plan.name.clone(), plan.ty)),
            Some(plan) => plan.body.map(Some),
            Some(termmap::at_levels(ts, s, known[&(d, most)]?, &levels))
            Some(written)
            stays
            super::derived::free_levels(ts, t, over, &mut |l| {
            taken.extend((!stays).then_some((named, l)));
            termmap::size_at_most(ts, t, most)?;
            ts.for_each_reachable(&[t], |_, node| {
            ts.for_each_reachable(roots, |_, node| {
            while let K::App(f, u) = ts.get(head)
            {
            }
            }
            }
            }
            }
            }
            })
            });
            });
            });
            });
            };
            };
            };
        &self,
        &self,
        &self,
        &self,
        &self.branch
        (el, most): (&Elab<'_>, usize),
        (is_read(put) || !is_read(t)).then_some(put)
        (over, t): (u32, TmId),
        (over, t): (u32, TmId),
        (put, all)
        (self.held[from..].iter()).take_while(move |it| it.constant == constant)
        )
        // (a `let` that takes a tuple apart binds fields of an earlier one: the component is meant, if that one's value has it written out)
        // (A written `let`'s value stands at the `let`'s own depth. The source text shows it, and an `e` in it holds those of the earlier `let`s that it names: at a goal's size a chain
        // (copied: two definitions share a node or not by how they came into the session, and a print must not depend on that)
        // of them would print the square of its length.)
        at: &Theory,
        cap: usize,
        computes_to(el.terms(), el.a_forms_type(d)?.1, &self.branch)
        el: &Elab<'_>,
        el: &Elab<'_>,
        el: &Elab<'_>,
        end: u32,
        for (value, _) in lets.iter_mut() {
        found
        found.map(|it| (it.name, it.constant))
        held.sort_by_key(|it| (it.constant.0, it.by_a_blank));
        HeldByLets {
        HeldByLets {
        HeldByLets::among(
        HeldByLets::within(el, &cx.reach(), cx.lvl().0, cx.k.theory())
        if !holds_one {
        if !self.held.is_empty() {
        if !self.held.is_empty() {
        if !self.plans.is_empty() {
        if self.branch.holds_a_symbol() {
        is: InARecord,
        known: &mut Known,
        let (ts, mut all) = (el.terms(), true);
        let (ts, mut one) = (el.terms(), false);
        let (ts, mut taken) = (el.terms(), Vec::new());
        let at = self.plans.binary_search_by_key(&entry.0, |p| p.entry.0);
        let component = |value: TmId, l: u32| {
        let each = match is {
        let end = match is {
        let entries = reach.definitions_and_wholes(writable.len() as u32);
        let found = (self.held.iter()).find(|it| it.stuck && is(it.name, it.by.0));
        let from = self.held.partition_point(|it| it.constant.0 < constant.0);
        let is_read = |t| termmap::written_out_at_most(ts, t, super::SHOWN_STEPS as usize);
        let K::Def(d, _) = self.terms().get(t) else {
        let known = &mut self.known.borrow_mut();
        let lets = (0..).zip(&entries).zip(writable.iter());
        let most = [each, cap].map(|bytes| bytes / BYTES_A_NODE);
        let most = self.held.iter().map(|it| it.arguments.len()).max();
        let mut found = None;
        let mut held = Vec::new();
        let mut holds_one = false;
        let mut named = false;
        let mut todo: Vec<(TmId, u32, Way, (Name, bool))> = lets
        let put =
        let put = termmap::map_nodes_of_a_graph(ts, s, t, true, &mut |s, _, node| {
        let put = |s: &mut termmap::Bounded| self.put_each_e((el, each), s, known, t).0;
        let small = |t: TmId| {
        let Some(lifts) = el.unfolds.as_ref() else {
        let Some(lifts) = el.unfolds.as_ref().filter(|it| !it.plans.is_empty()) else {
        let t = self.put_lets(el, (over, t), is);
        let ts = el.terms();
        let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
        let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
        let writable = writable();
        lets.retain(|&(value, l)| {
        lets: &mut Vec<(TmId, u32)>,
        Lifts { plans }
        match self.unfolds.as_ref().and_then(|lifts| lifts.plan(d)) {
        match self.unfolds.as_ref().and_then(|lifts| lifts.plan(d)) {
        named
        over: u32,
        plans.sort_by_key(|it| it.entry.0);
        reach: &Reach,
        return None;
        s: &mut termmap::Bounded,
        s: &mut termmap::Uncounted,
        self
        self.computed(el, t, most).unwrap_or(t)
        self.held.iter().any(|it| it.by.0 == level)
        self.held.retain(|it| it.stuck);
        self.put_under(el.terms(), uncounted, (over, t), end, 0)
        Some(&self.plans[at.ok()?])
        t: TmId,
        taken
        termmap::map_nodes_of_a_graph_under(ts, s, t, under, &mut |s, under, mut head| {
        termmap::size_at_most(ts, put, most)?;
        termmap::Steps::probe(s);
        termmap::Steps::probe(s);
        ts: &Terms,
        under: u32,
        while let Some((mut part, depth, by, name)) = todo.pop() {
        writable: &dyn Fn() -> std::rc::Rc<[super::meta::Writable]>,
        }
        }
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
        });
        });
        };
        };
        };
        };
        };
        };
        };
    (symbols.all(|s| at.holds(s))).then_some(equals)
    ) -> (TmId, bool) {
    ) -> HeldByLets {
    ) -> TmId {
    ) -> TmId {
    ) -> Vec<(TmId, u32)> {
    /// (`plans` is sorted by `entry`.)
    /// [`Self::within`], told [`Reach::writable_in`].
    /// `t` with each constant written through a `let` that holds it; in a `let`'s own value, through an earlier one.
    /// `t` with its `e` for each constant that computes at the place, if `e` has at most `each` nodes. `None`: there is none; or the term would have more than `most` nodes; or it
    /// `t`, a term over `over` variables, with each constant written by a `let` or as its `e`. `cap`: the most bytes of its print.
    /// A `let` of whose name and level `is` says yes, and such a constant.
    /// A `let` that `t`, a term over `over` variables, names, and a constant that it holds and that does not compute at the place.
    /// At a place that was kept: what the text there can name, how many variables it has, and its branch.
    /// For a term in which no `let` is to be written.
    /// If `d` is the constant that an `unfold … in` stands for, of this declaration or of another: its whole name and its type.
    /// If `t` names the definition that holds what follows the `in` of a form: its body, if this check has it.
    /// it does not compute at the place
    /// Makes `lets` (each a value over the levels below it, and its level) fit for a task that no longer sees this task's constants. Those that compute at the place are written out. A `let` whose
    /// the `let` has it from a blank that was solved with it
    /// the `let`'s name
    /// The forms that the core has put for the group.
    /// The place's branch.
    /// the variable at this level: of the context, or from the `let`'s level on of a λ in its value
    /// The work of [`Self::computed`], and whether no constant that computes is left.
    /// To be called on what [`Self::that_are_stuck`] gives.
    /// value then names only constants that `let`s hold is taken out, and comes back as a term over `over` variables in which its own name is a variable, `w ≔ (w.0, n)`.
    /// what [`Self::put_each_e`] has found, kept for all the terms of the place
    /// What `d` equals, if it is a form's constant that computes at the place.
    /// what the constant is applied to in the `let`'s value
    /// Whether a term that `roots` reach names one of the entries.
    /// Whether the `let` at `level` holds one.
    /// Without the `let`s whose constants compute at the place: for terms that go to a later task, which does not know those `let`s' values.
    /// would become too large for the tasks that compute a goal, which read it back with its `let`s written out.
    arguments: Vec<Argument>,
    branch: Theory,
    by: Way,
    by_a_blank: bool,
    constant: DefId,
    fn computed(&self, el: &Elab<'_>, t: TmId, [each, most]: [usize; 2]) -> Option<TmId> {
    fn equals(&self, el: &Elab<'_>, d: DefId) -> Option<TmId> {
    fn of(&self, constant: DefId) -> impl Iterator<Item = &Held> {
    fn put_each_e(
    fn put_lets(&self, el: &Elab<'_>, (over, t): (u32, TmId), is: InARecord) -> TmId {
    fn put_under(
    fn what_follows_in(&self, t: TmId) -> Option<Option<TmId>> {
    held: Vec<Held>,
    known: std::cell::RefCell<Known>,
    let K::SubTy(_, psi, equals) = ts.get(ty) else {
    let mut symbols = super::symbols_of(ts, psi)?.into_iter();
    levels: LevelArgs,
    name: Name,
    Proof,
    pub plans: Vec<Plan>,
    pub(crate) fn as_put(mut plans: Vec<Plan>) -> Lifts {
    pub(crate) fn at(cx: &Cx, el: &Elab<'_>) -> HeldByLets {
    pub(crate) fn branch(&self) -> &Theory {
    pub(crate) fn named_in(&self, ts: &antt_terms::syntax::Terms, roots: &[TmId]) -> bool {
    pub(crate) fn none(at: &Theory) -> HeldByLets {
    pub(crate) fn one_by(&self, is: &dyn Fn(Name, u32) -> bool) -> Option<(Name, DefId)> {
    pub(crate) fn one_is_by(&self, level: u32) -> bool {
    pub(crate) fn one_named_in(&self, ts: &Terms, (over, t): (u32, TmId)) -> Option<(Name, DefId)> {
    pub(crate) fn plan(&self, entry: DefId) -> Option<&Plan> {
    pub(crate) fn put(
    pub(crate) fn take_from(
    pub(crate) fn that_are_stuck(mut self) -> HeldByLets {
    pub(crate) fn within(el: &Elab<'_>, reach: &Reach, depth: u32, at: &Theory) -> HeldByLets {
    pub(super) fn a_forms_type(&self, d: DefId) -> Option<(String, TmId)> {
    pub(super) fn among(
    stuck: bool,
    Variable(u32),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The constants of `unfold ḡ in e` (spec §4.15), shown as the forms for which they stand.
/// `let w = (unfold … in e, n)`, `w k` under `let w = λ k. unfold … in e`. Any other is written as its `e`, if it computes at the place.
/// A `let`'s level, and the steps from its variable to a part of its value: a field, or an argument.
/// A print of `n` bytes is taken to have room for `n / 8` nodes, so that a term which fits is seldom cut. A larger one keeps the constant's short name.
/// How a print at some place writes the constants of forms. One of this task's is written by a `let` that holds it: `w` under `let w = unfold … in e`, `w.0` under
/// Of a constant that computes and a number of nodes: `λ Δ. e`, if it has at most that many nodes and no such constant is left in it.
/// What a declaration's task keeps of its `unfold … in` forms. A task that has none of this refuses the form.
/// What a form's constant of type `ty` equals in the branch `at`, if it computes there.
const BYTES_A_NODE: usize = 8;
enum Argument {
fn computes_to(ts: &Terms, ty: TmId, at: &Theory) -> Option<TmId> {
impl HeldByLets {
impl Lifts {
impl<'a> Elab<'a> {
pub(crate) struct HeldByLets {
pub(crate) struct Lifts {
pub(crate) use crate::elab::unfold::*;
struct Held {
type Known = Map<(DefId, usize), Option<TmId>>;
type Way = (u32, Vec<Option<Name>>);
use antt_terms::syntax::{DefId, Ix, LevelArgs, Name, Terms, Tm as K, TmId};
use antt_text::names::Made;
use crate::elab::shows::kcx::*;
use crate::hash::Map;
use super::{Cx, Elab, InARecord, Reach, termmap};
}
}
}
}
}
}
}
}
