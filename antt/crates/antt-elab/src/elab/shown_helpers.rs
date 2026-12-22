








                    .any(|f| matches!(ts.get(f), Tm::App(_, y) if ts.get(y) == x));
                    .skip(1)
                    bound_inside |= free < inside;
                    let free = i.0.checked_sub(in_it)?;
                    Some(ts.add(Tm::Var(Ix(i.0 - inside.min(free)))))
                (ts.get(t) == Tm::Var(Ix(there))).then_some(())?;
                .chain(after)
                .collect::<Option<_>>()?,
                .into_iter()
                .rev()
                0 => t,
                _ => termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, in_it, i| {
                _ => ts.add(Tm::App(f, x)),
                continue;
                fixed && sure && !again && matches!(x, Tm::Var(x) if x.0 < inside)
                is_at(ts, stack, (first, it), 0, &mut [])?;
                let again = applied(ts, p)
                let there = if i < inside { i } else { i - arguments + under };
                let x = ts.get(x);
                Tm::Lam(_, body) => termmap::subst0(ts, s, body, x),
                }),
            (!bound_inside).then_some(())?;
            ((*it.name).into(), it.telescope.clone()),
            (inside == 0 || termmap::size_at_most(ts, t, 512).is_some()).then_some(())?;
            (node, _) => fixed && (a_body || matches!(node, Tm::Con(..) | Tm::Rec(_))),
            (Tm::App(..), head) => matches!(head, Tm::Def(..) | Tm::Elim(..) | Tm::DataTy(..)),
            (Tm::App(..), Tm::Var(Ix(i))) => sure || i >= inside,
            (Tm::App(_, x), Tm::Var(Ix(i))) if (inside..inside + arguments).contains(&i) => {
            // (one under a binder is copied, and calls may nest)
            _ => None,
            continue;
            found
            head = f;
            if first != it {
            let [f, x] = [f, x].map(|it| lets_put_in(seen, s, it));
            let fields = ts.children(node).into_iter();
            let fields = Vec::from_iter(fields.map(|it| lets_put_in(seen, s, it)));
            let first = *found[k as usize].get_or_insert(it);
            let it = match inside {
            let literal = literal_of(ts, seen.native_bindings(), c, &fields);
            let mut bound_inside = false;
            let put_in = termmap::subst0(ts, s, body, value);
            let Some(k) = i.checked_sub(inside).filter(|k| *k < arguments) else {
            matches!(node, Tm::Lam(..) | Tm::ExtLam(..) | Tm::ILam(..)),
            p,
            return typed.iter().all(|it| *it).then_some(());
            Some(lets_put_in(seen, s, put_in))
            Some(literal.unwrap_or_else(|| ts.add(Tm::Con(c, ts.args(&fields)))))
            Some(match ts.get(f) {
            Tm::App(_, x) => Some(x),
            typed[k as usize] |= fixed;
            }
            }
            })
            };
            };
        (it.binders.0 as usize <= standing.context).then_some(())?;
        ))
        );
        _ => None,
        _ => None,
        if let Tm::Var(Ix(i)) = node {
        is_at(ts, stack, (it.body, spine[more]), under, &mut found)?;
        let (mut head, a_body) = (
        let after = spine[..more].iter().rev().map(|t| match ts.get(*t) {
        let fixes = match (node, ts.get(head)) {
        let more = spine.len().checked_sub(applied(ts, it.body).count())?;
        let mut found = vec![None; it.binders.1 as usize];
        let node = ts.get(p);
        let parts = ts.children_under(p).into_iter().zip(ts.children(t));
        let put_in = termmap::visiting_at_most(stack, MOST, |s| lets_put_in(seen, s, t))?;
        let Some(((p, t), inside, sure, fixed)) = work.pop() else {
        let sure = sure && (fixed || !a_body);
        let under = standing.depth as u32 - it.binders.0;
        same_node(ts, p, t).then_some(())?;
        Some((
        spine = applied(ts, put_in).collect();
        Tm::App(f, _) => Some(f),
        Tm::App(f, x) => {
        Tm::Con(c, _) => {
        Tm::Let(_, _, value, body) => {
        Tm::The(_, it) => Some(lets_put_in(seen, s, it)),
        while let Tm::App(f, _) | Tm::Proj(f, _) = ts.get(head) {
        work.extend(parts.map(|((p, more), t)| ((p, t), inside + more, sure, fixes)));
        }
        }
        }
        }
        }
        });
        };
        };
    (t, standing): (TmId, antt_text::copy::Standing),
    // (with each pair: the binders around it, whether their types are fixed, and whether its own is)
    /// how many binders its block stands beneath, and how many arguments its body binds
    /// the body, a term over those, with its `let`s put in
    for _ in 0..MOST {
    found: &mut [Option<TmId>],
    helpers.iter().find_map(|it| {
    helpers: &[Helper],
    if let (Tm::Let(..), false) = (ts.get(*spine.last()?), helpers.is_empty()) {
    let (arguments, mut typed) = (found.len() as u32, vec![false; found.len()]);
    let (ts, stack) = (seen.terms(), seen.stack());
    let mut spine: Vec<TmId> = applied(ts, t).collect();
    let mut work = vec![(pair, 0, true, false)];
    let ts = seen.terms();
    let uncounted = &mut termmap::Uncounted::in_a_task(stack);
    None
    pair: (TmId, TmId),
    pub binders: (u32, u32),
    pub body: TmId,
    pub name: String,
    pub telescope: super::Telescope,
    s.probe();
    seen: Seen<'_>,
    stack: antt_terms::StackBudget,
    std::iter::successors(Some(t), |t| match ts.get(*t) {
    termmap::map_nodes(ts, s, t, 0, true, &mut |s, _, node| match ts.get(node) {
    termmap::Steps::probe(uncounted);
    ts: &Terms,
    under: u32,
    }
    }
    })
    })
    })
#[derive(Clone, Debug)]
) -> Option<()> {
) -> Option<(antt_text::copy::Local, Vec<TmId>)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A stuck call of a `where` function is shown by the function's name, where the text can write it.
//! call at those.
//! What is shown is read through such a function, so its call stands there as an eliminator. An application that is the function's body at some arguments, node for node, is shown as the
/// `t` as a value is read back: with no `let`, no ascription and no applied λ, and with literals for the constructors that make one.
/// `t`, its function part, and so on down to its head.
/// A function that may be shown by name.
/// Each must stand at a place that fixes its type, or the call might be ill typed: an argument of what is not found; or, at such a place, a field, a body, or a function of variables that are bound there, no two alike.
/// How many nodes one body may have, and how many pairs of nodes one match may compare.
/// The function and the arguments of the call that `t` is. `standing`: where `t` stands.
/// Whether the second term is the first with something put for its last `found.len()` variables, which is noted there, the innermost first. The second stands `under` more binders than the first's other variables do.
const MOST: u64 = 4_096;
fn applied(ts: &Terms, t: TmId) -> impl Iterator<Item = TmId> {
fn is_at(
fn lets_put_in<S: termmap::Steps>(seen: Seen<'_>, s: &mut S, t: TmId) -> TmId {
pub struct Helper {
pub(crate) fn call_of(
use antt_terms::syntax::{Ix, Terms, Tm, TmId};
use super::seen::Seen;
use super::shown_calls::literal_of;
use super::termmap::same_node;
use super::termmap;
}
}
}
}
}
