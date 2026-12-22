






            " — {what}: it computes only where what that `unfold` names is unfolded"
            line.push(members);
            return None;
        ));
        .collect()
        .find(|word| antt_text::names::names_a_form(word));
        .map(|members| members.iter().find_map(|it| may_be_named(it)))
        if !hold(symbol) {
        if members.iter().any(|it| it == whole) {
        let members = antt_text::names::names_for_a_symbol(&name(symbol)?);
        refusal.message.append(format!(
        return None;
        return Vec::new();
        }
        }
    (line.iter())
    (whole, ty): (&str, TmId),
    /// its id
    /// its kernel name
    /// none: a sealed constant
    for symbol in super::symbols_of(ts, psi)? {
    hold: &dyn Fn(DefId) -> bool,
    hold: &dyn Fn(DefId) -> bool,
    if !refusal.message.finding().contains(&what) {
    let first = |s| (antt_text::names::names_for_a_symbol(&name(s)?).into_iter()).next();
    let form = (computed.split(|c: char| c.is_whitespace() || "`()".contains(c)))
    let K::SubTy(_, psi, _) = ts.get(ty) else {
    let K::SubTy(_, psi, _) = ts.get(ty) else {
    let mut line = Vec::new();
    let Some(name) = form else { return };
    let symbols = super::symbols_of(ts, psi).into_iter().flatten();
    let what = format!("`{name}` is the constant that an `unfold … in` stands for");
    may_be_named: &dyn Fn(&str) -> Option<T>,
    name: &dyn Fn(DefId) -> Option<std::sync::Arc<str>>,
    name: &dyn Fn(DefId) -> Option<std::sync::Arc<str>>,
    pub body: Option<TmId>,
    pub entry: DefId,
    pub name: String,
    pub ty: TmId,
    symbols.filter(|s| !hold(*s)).filter_map(first).collect()
    ts: &Terms,
    ts: &Terms,
    ty: TmId,
    }
    }
    };
    };
#[derive(Clone, Debug)]
) -> Option<Vec<T>> {
) -> Vec<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The constants that `unfold ḡ in e` is lifted to (spec §4.15), as prints and reports know them.
/// `may_be_named` gives for the first definition that shares the symbol and gets an answer. `None` if `whole` has a symbol of its own, or if a symbol gets no answer. `name` gives a symbol's kernel name.
/// A constant that the run has put, or its holder.
/// For a sealed constant `whole` of type `ty` with no symbol of its own, as an `abbrev` with an `unfolding` line has none: for each symbol of its face that does not `hold`, what
/// Says what a form's constant is ([`antt_text::names::names_a_form`]), if `computed`, a clause of `refusal`, shows one of which it says nothing yet.
/// The whole names of the definitions that must unfold for a form's constant of type `ty` to compute: one for each symbol of its face that does not `hold`. `name`: a symbol's.
pub(crate) fn say_what_a_forms_constant_is(refusal: &mut ElabError, computed: &str) {
pub(crate) fn unfolds_with_its_line<T>(
pub(crate) fn waits_for(
pub(crate) struct Plan {
use antt_terms::syntax::{DefId, Terms, Tm as K, TmId};
use super::error::ElabError;
}
}
}
}
