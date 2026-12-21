










                let and = |was: &Choice| was.and(tc, (of, &plain.args), given, shown);
                let given = (*k, it.given, givens[it.given].val);
                let shown = it.deep.as_ref().filter(|_| deep).unwrap_or(&it.plain);
                more.append(&mut choices);
                more.extend(choices.iter().filter_map(and));
                None => it.levels.push((p, l)),
                Some(had) => (had.1 == l).then_some(())?,
            && (its.levels.iter()).all(|it| all.has_each_of(&[it.0]))
            ..Choice::default()
            // (where a part under a binder does not fit, another value may be meant)
            choices = more;
            chosen.values.get(k)?.filter(|_| waits == waiting)
            fits.push((k, all));
            for it in all {
            if more.is_empty() || deep && all.iter().any(|it| it.deep.is_none()) {
            it.values[argument_of(args, key)?] = Some(v);
            known: Default::default(),
            let mut more = Vec::new();
            let v = bare_lambda(tc, v);
            let waits = chosen.waits.get(k) == Some(&true);
            match it.levels.iter().find(|had| had.0 == p) {
            return (plain.clone(), end);
            settled: settled.clone(),
            ty: of.ty,
            values,
            }
            }
            }
        &self,
        (copy(of, args, it), end)
        (it.deep.as_ref()).is_some_and(|deep| count(deep) > count(&it.plain))
        (k, given, value): (usize, usize, Val),
        (of, args): (&Unopened, &[Arg]),
        args,
        choices
        choices.extend(plain.filter(|it| had.insert(it.values.clone())));
        entry: of.entry,
        for &(key, v) in &shown.terms {
        for &(p, l) in &shown.levels {
        for (k, all) in &fits {
        if !(all.is_empty() || at_need && is_left_to_need(tc, &plain, (k, var), end)) {
        if it.by.is_empty() {
        in_brackets: of.in_brackets.clone(),
        it.by.push(given);
        it.values[k] = Some(value);
        it.waits = tc.looked_over(tc.cx, lemma, &of.levels, &it.values, &it.levels)?;
        its.terms.iter().all(|it| all.of(it.0).is_some())
        lemma: of.lemma.clone(),
        let (args, end) = tc.open_some(of.ty, &settled, usize::MAX);
        let [its, all] = [var.ty, end].map(|it| plain.shown_in(tc, it));
        let all = Vec::from_iter(of_it.filter_map(fit));
        let count = |it: &Binds| it.terms.len() + it.levels.len();
        let fit = |it: &(usize, RecId)| fit(tc, plain.vars(false), var.ty, (it.0, givens[it.0].ty));
        let held = it.values.iter().zip(&it.waits);
        let lemma = (&of.lemma, of.ty);
        let mut choices = vec![Choice {
        let mut had = Set::from_iter(choices.iter().map(|it| it.values.clone()));
        let mut it = self.clone();
        let of_it = records.iter().filter(|it| Some(it.1) == record);
        let plain = chosen(tc, false).into_iter();
        let record = declared_record(tc.m, ty);
        let settled = Vec::from_iter(held.map(|(v, waits)| v.filter(|_| !waits)));
        let Some(var) = arg.open() else { continue };
        let ty = tc.m.force(it.ty);
        let ty = tc.m.force(var.ty);
        let value = |k: usize| {
        let values = vec![None; plain.args.len()];
        levels: of.levels.clone(),
        open: open_of(&args),
        plain = Binds::default();
        premise: Rc::new(Premise {
        proposed,
        return vec![(plain, end)];
        return vec![(plain, end)];
        settled,
        settled_by: chosen.by,
        settled_levels: chosen.levels,
        shown: &Binds,
        Some((n, declared_record(tc.m, ty)?))
        Some(it)
        tc.m.conv_ty(cx.depth as usize, wanted, its).then_some(())?;
        tc: &mut Tc,
        Vec::from_iter((0..args.len()).map(value))
        whole: of.ty,
        }
        }
        }
        }
        }
        }),
        };
        }];
    (givens, records): (&[Given], &[(usize, RecId)]),
    (of, (args, end)): (&Unopened, Laid),
    ) -> Option<Choice> {
    // first with what shows under binders, then those without it that are new
    /// and under them; `None`: there it does not fit
    /// the values that cannot be held to their types yet
    /// what the type shows outside binders
    /// With `given` for argument `k`. What its type shows takes the place of what was chosen before.
    at_need: bool,
    by: Vec<usize>,
    choices.into_iter().map(laid).collect()
    Copied {
    deep.in_a_type = true;
    deep: Option<Binds>,
    fn and(
    for (k, arg) in plain.args.iter().enumerate() {
    given: usize,
    givens.iter().enumerate().filter_map(at).collect()
    if !tc.instance(cx, vars, (wanted, its), &mut plain) {
    if fits.is_empty() {
    if fits.iter().flat_map(|it| &it.1).any(shows_more) {
    if records.is_empty() {
    let (cx, mut plain) = (tc.cx, Binds::default());
    let (settled, proposed) = (those(false), those(true));
    let at = |(n, it): (usize, &Given)| {
    let chosen = |tc: &mut Tc, deep: bool| {
    let deep = fits.then_some(deep);
    let fits = !plain.unread || tc.read_on(cx, vars, (wanted, its), &mut deep).is_some();
    let laid = |it: Choice| {
    let mut choices = chosen(tc, true);
    let mut deep = plain.clone();
    let mut fits = Vec::new();
    let plain = copy(of, args, Choice::default());
    let shows_more = |it: &Fit| {
    let those = |waiting: bool| {
    levels: Vec<(u32, Level)>,
    plain.premise(tc).get(k) == Some(&true) && {
    plain: Binds,
    Some(Fit { given, plain, deep })
    tc: &mut Tc,
    values: Vec<Option<Val>>,
    waits: Vec<bool>,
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
    };
    };
    };
#[derive(Clone, Default)]
) -> Vec<(Copied, Val)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The copies of a lemma: one for each choice of givens that fit its arguments at declared record types.
/// A given whose type fits an argument's.
/// A lemma's arguments, all open, and what its type ends in.
/// A premise may stay open although a given fits, if matching the conclusion already tells each variable and level of its type.
/// Givens for some of the arguments, with what their types show.
/// The copies in their order, each with what its type ends in. `records`: [`at_records`] of the givens.
/// The givens whose types are declared records.
fn copy(of: &Unopened, args: Vec<Arg>, chosen: Choice) -> Copied {
fn fit(tc: &mut Tc, vars: Vars, wanted: Val, (given, its): (usize, Val)) -> Option<Fit> {
fn is_left_to_need(tc: &mut Tc, plain: &Copied, (k, var): (usize, Var), end: Val) -> bool {
impl Choice {
pub fn at_records(tc: &mut Tc, givens: &[Given]) -> Vec<(usize, RecId)> {
pub fn copies(
pub type Laid = (Vec<Arg>, Val);
struct Choice {
struct Fit {
use antt_values::{Level, RecId, Set, Val};
use crate::fields::declared_record;
use crate::lemma::{Arg, argument_of, open_of};
use crate::matcher::{Binds, Var, Vars};
use crate::tc::Tc;
use std::rc::Rc;
use super::{Copied, Given, Premise, Unopened, bare_lambda};
}
}
}
}
}
}
}
}
