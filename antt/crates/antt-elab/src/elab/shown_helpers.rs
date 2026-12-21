// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck call of a `where` function is shown by the function's name, where the text can write it.
//!
//! What is shown is read through such a function, so its call stands there as an eliminator. An application that is the function's body at some arguments, node for node, is shown as the
//! call at those.

use antt_terms::syntax::{Ix, Terms, Tm, TmId};

use super::seen::Seen;
use super::shown_calls::literal_of;
use super::termmap;
use super::termmap::same_node;

/// A function that may be shown by name.
#[derive(Clone, Debug)]
pub struct Helper {
    pub name: String,
    pub telescope: super::Telescope,
    /// how many binders its block stands beneath, and how many arguments its body binds
    pub binders: (u32, u32),
    /// the body, a term over those, with its `let`s put in
    pub body: TmId,
}

/// How many nodes one body may have, and how many pairs of nodes one match may compare.
const MOST: u64 = 4_096;

/// `t` as a value is read back: with no `let`, no ascription and no applied λ, and with literals for the constructors that make one.
fn lets_put_in<S: termmap::Steps>(seen: Seen<'_>, s: &mut S, t: TmId) -> TmId {
    s.probe();
    let ts = seen.terms();
    termmap::map_nodes(ts, s, t, 0, true, &mut |s, _, node| match ts.get(node) {
        Tm::Let(_, _, value, body) => {
            let put_in = termmap::subst0(ts, s, body, value);
            Some(lets_put_in(seen, s, put_in))
        }
        Tm::The(_, it) => Some(lets_put_in(seen, s, it)),
        Tm::App(f, x) => {
            let [f, x] = [f, x].map(|it| lets_put_in(seen, s, it));
            Some(match ts.get(f) {
                Tm::Lam(_, body) => termmap::subst0(ts, s, body, x),
                _ => ts.add(Tm::App(f, x)),
            })
        }
        Tm::Con(c, _) => {
            let fields = ts.children(node).into_iter();
            let fields = Vec::from_iter(fields.map(|it| lets_put_in(seen, s, it)));
            let literal = literal_of(ts, seen.native_bindings(), c, &fields);
            Some(literal.unwrap_or_else(|| ts.add(Tm::Con(c, ts.args(&fields)))))
        }
        _ => None,
    })
}

/// `t`, its function part, and so on down to its head.
fn applied(ts: &Terms, t: TmId) -> impl Iterator<Item = TmId> {
    std::iter::successors(Some(t), |t| match ts.get(*t) {
        Tm::App(f, _) => Some(f),
        _ => None,
    })
}

/// The function and the arguments of the call that `t` is. `standing`: where `t` stands.
pub(crate) fn call_of(
    seen: Seen<'_>,
    helpers: &[Helper],
    (t, standing): (TmId, antt_text::copy::Standing),
) -> Option<(antt_text::copy::Local, Vec<TmId>)> {
    let (ts, stack) = (seen.terms(), seen.stack());
    let mut spine: Vec<TmId> = applied(ts, t).collect();
    if let (Tm::Let(..), false) = (ts.get(*spine.last()?), helpers.is_empty()) {
        let put_in = termmap::visiting_at_most(stack, MOST, |s| lets_put_in(seen, s, t))?;
        spine = applied(ts, put_in).collect();
    }
    helpers.iter().find_map(|it| {
        (it.binders.0 as usize <= standing.context).then_some(())?;
        let under = standing.depth as u32 - it.binders.0;
        let more = spine.len().checked_sub(applied(ts, it.body).count())?;
        let mut found = vec![None; it.binders.1 as usize];
        is_at(ts, stack, (it.body, spine[more]), under, &mut found)?;
        let after = spine[..more].iter().rev().map(|t| match ts.get(*t) {
            Tm::App(_, x) => Some(x),
