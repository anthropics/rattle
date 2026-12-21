// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The constants of `unfold ḡ in e` (spec §4.15), shown as the forms for which they stand.

use super::{Cx, Elab, InARecord, Reach, termmap};
use crate::elab::shows::kcx::*;
pub(crate) use crate::elab::unfold::*;
use crate::hash::Map;
use antt_terms::syntax::{DefId, Ix, LevelArgs, Name, Terms, Tm as K, TmId};
use antt_text::names::Made;

/// What a declaration's task keeps of its `unfold … in` forms. A task that has none of this refuses the form.
#[derive(Debug)]
pub(crate) struct Lifts {
    pub plans: Vec<Plan>,
}

impl Lifts {
    /// The forms that the core has put for the group.
    pub(crate) fn as_put(mut plans: Vec<Plan>) -> Lifts {
        plans.sort_by_key(|it| it.entry.0);
        Lifts { plans }
    }

    /// (`plans` is sorted by `entry`.)
    pub(crate) fn plan(&self, entry: DefId) -> Option<&Plan> {
        let at = self.plans.binary_search_by_key(&entry.0, |p| p.entry.0);
        Some(&self.plans[at.ok()?])
    }

    /// Whether a term that `roots` reach names one of the entries.
    pub(crate) fn named_in(&self, ts: &antt_terms::syntax::Terms, roots: &[TmId]) -> bool {
        let mut named = false;
        if !self.plans.is_empty() {
            ts.for_each_reachable(roots, |_, node| {
                named |= matches!(node, K::Def(d, _) if self.plan(d).is_some());
            });
        }
        named
    }
}

/// How a print at some place writes the constants of forms. One of this task's is written by a `let` that holds it: `w` under `let w = unfold … in e`, `w.0` under
/// `let w = (unfold … in e, n)`, `w k` under `let w = λ k. unfold … in e`. Any other is written as its `e`, if it computes at the place.
pub(crate) struct HeldByLets {
    held: Vec<Held>,
    branch: Theory,
    /// what [`Self::put_each_e`] has found, kept for all the terms of the place
    known: std::cell::RefCell<Known>,
}

/// Of a constant that computes and a number of nodes: `λ Δ. e`, if it has at most that many nodes and no such constant is left in it.
type Known = Map<(DefId, usize), Option<TmId>>;

/// A `let`'s level, and the steps from its variable to a part of its value: a field, or an argument.
type Way = (u32, Vec<Option<Name>>);

struct Held {
    constant: DefId,
    levels: LevelArgs,
    /// what the constant is applied to in the `let`'s value
    arguments: Vec<Argument>,
    by: Way,
    /// the `let`'s name
    name: Name,
    /// it does not compute at the place
    stuck: bool,
    /// the `let` has it from a blank that was solved with it
    by_a_blank: bool,
}

#[derive(Clone, Copy)]
enum Argument {
    Proof,
    /// the variable at this level: of the context, or from the `let`'s level on of a λ in its value
    Variable(u32),
}

impl HeldByLets {
    pub(crate) fn at(cx: &Cx, el: &Elab<'_>) -> HeldByLets {
        HeldByLets::within(el, &cx.reach(), cx.lvl().0, cx.k.theory())
    }

    /// For a term in which no `let` is to be written.
    pub(crate) fn none(at: &Theory) -> HeldByLets {
        HeldByLets {
            held: Vec::new(),
            branch: at.clone(),
            known: Default::default(),
        }
    }

    /// At a place that was kept: what the text there can name, how many variables it has, and its branch.
    pub(crate) fn within(el: &Elab<'_>, reach: &Reach, depth: u32, at: &Theory) -> HeldByLets {
        HeldByLets::among(
            el,
            reach,
            &|| reach.writable_in(el.terms(), depth).into(),
            at,
        )
    }

    /// [`Self::within`], told [`Reach::writable_in`].
    pub(super) fn among(
        el: &Elab<'_>,
        reach: &Reach,
        writable: &dyn Fn() -> std::rc::Rc<[super::meta::Writable]>,
        at: &Theory,
    ) -> HeldByLets {
        let Some(lifts) = el.unfolds.as_ref().filter(|it| !it.plans.is_empty()) else {
            return HeldByLets::none(at);
        };
        let ts = el.terms();
        let uncounted = &mut termmap::Uncounted::in_a_task(el.seen.stack());
        let writable = writable();
        let entries = reach.definitions_and_wholes(writable.len() as u32);
        // (a `let` that takes a tuple apart binds fields of an earlier one: the component is meant, if that one's value has it written out)
        let component = |value: TmId, l: u32| {
            let (mut of, mut labels, mut at) = (value, Vec::new(), l);
            loop {
                of = match ts.get(of) {
                    K::The(_, it) => it,
                    K::Proj(it, label) => {
                        labels.push(label);
                        it
                    }
                    K::Var(i) if !labels.is_empty() => {
                        at -= 1 + i.0;
                        entries[at as usize]?
                    }
                    K::Rec(all) if let Some(label) = labels.pop() => (0..all.len())
                        .map(|k| ts.field(all, k))
                        .find_map(|(it, field)| (it == label).then_some(field))?,
                    _ => {
                        return (labels.is_empty() && at < l)
                            .then(|| crate::elab::termmap::shifted(ts, of, 0, l - at));
                    }
                };
            }
        };
        let lets = (0..).zip(&entries).zip(writable.iter());
        let mut todo: Vec<(TmId, u32, Way, (Name, bool))> = lets
            .filter(|((l, _), _)| !reach.display.matched.has(Lvl(*l)))
            .filter_map(|((l, entry), name)| {
                let (value, name) = ((*entry)?, (*name)?.0);
                Some((
                    component(value, l).unwrap_or(value),
                    l,
                    (l, Vec::new()),
                    (name, false),
                ))
            })
            .collect();
        let mut held = Vec::new();
        while let Some((mut part, depth, by, name)) = todo.pop() {
            let on = |step| (by.0, [&by.1[..], &[step]].concat());
            match ts.get(part) {
                K::The(_, of) => todo.push((of, depth, by, name)),
                K::Lam(_, body) => {
                    let past = termmap::past_the_annotation(ts, uncounted, body);
                    todo.push((past.unwrap_or(body), depth + 1, on(None), name));
                }
                K::Rec(fields) => todo.extend(
                    ((0..fields.len()).map(|k| ts.field(fields, k)))
                        .map(|(label, value)| (value, depth, on(Some(label)), name)),
                ),
                _ => {
                    let (whole, mut arguments) = (part, Vec::new());
                    while let K::App(f, u) = ts.get(part) {
                        arguments.push(match ts.get(u) {
                            K::Var(i) => Some(Argument::Variable(depth - 1 - i.0)),
                            K::Prf => Some(Argument::Proof),
                            _ => None,
                        });
                        part = f;
                    }
                    if matches!(ts.get(part), K::Meta(m) if !name.1 && el.metas.is_solved(m)) {
                        let filled = el.metas.zonk_to_show_what_the_kernel_shows(ts, whole);
                        todo.push((filled, depth, by, (name.0, true)));
                        continue;
                    }
                    let given = |l| {
                        (arguments.iter())
                            .any(|a| matches!(a, Some(Argument::Variable(m)) if *m == l))
                    };
                    if let K::Def(constant, levels) = ts.get(part)
                        && (by.0..depth).all(given)
                        && let Some(plan) = lifts.plan(constant)
                        && plan.body.is_none()
                        && let Some(arguments) = arguments.iter().rev().copied().collect()
                    {
                        held.push(Held {
                            constant,
                            levels,
                            arguments,
                            by,
                            name: name.0,
                            stuck: computes_to(ts, plan.ty, at).is_none(),
                            by_a_blank: name.1,
                        });
                    }
                }
            }
        }
        held.sort_by_key(|it| (it.constant.0, it.by_a_blank));
        HeldByLets {
            held,
            ..HeldByLets::none(at)
        }
    }

    /// Without the `let`s whose constants compute at the place: for terms that go to a later task, which does not know those `let`s' values.
    pub(crate) fn that_are_stuck(mut self) -> HeldByLets {
        self.held.retain(|it| it.stuck);
        self
    }

    /// The place's branch.
    pub(crate) fn branch(&self) -> &Theory {
        &self.branch
    }

    fn of(&self, constant: DefId) -> impl Iterator<Item = &Held> {
        let from = self.held.partition_point(|it| it.constant.0 < constant.0);
        (self.held[from..].iter()).take_while(move |it| it.constant == constant)
    }

    /// Whether the `let` at `level` holds one.
    pub(crate) fn one_is_by(&self, level: u32) -> bool {
        self.held.iter().any(|it| it.by.0 == level)
    }

    /// A `let` that `t`, a term over `over` variables, names, and a constant that it holds and that does not compute at the place.
    pub(crate) fn one_named_in(&self, ts: &Terms, (over, t): (u32, TmId)) -> Option<(Name, DefId)> {
