








                        .quoted(&case.pattern)
                        .quoted(&case.pattern)
                        .words("`");
                        .words("`, write `")
                        to.words(", with a name for each `_`, in the pattern too");
                    .advice()
                    .name(&case.variable)
                    .name(&case.variable)
                    .name(&case.variable)
                    .name(&case.variable)
                    .name(&case.variable)
                    .name(&case.variable)
                    .words(" [ … r … ]`");
                    .words(" as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `")
                    .words("` in it and `ī` for the indices of the type of `")
                    .words("` — without a motive they may not: the eliminator does not substitute it, so it would mean the unmatched value");
                    .words("`, bind it before the `elim`: `let r = … in elim ")
                    .words("`, if it has any: then the cases may use `")
                    .words("bind the call before the `elim`, `let r = … in elim … [ … r … ]`, to keep it at the outer variable; or make that variable an argument of the function, so that each call says what stands for it");
                    .words("to keep the call at the outer `")
                    case.or_apart(to);
                    case.or_apart(to);
                    if case.has_a_blank {
                    to.words(", or, if that is not structural, use nested clause patterns");
                    to.words("; to call at `")
                    to.words("put a new name in place of that `_`, and write that name here");
                    to.words("write `").quoted(&case.pattern).words("`");
                    }
                .name(&self.variable)
                .words("` has other parameters than the block around)");
                case.inside(to);
                case.runs_at_smaller_values(to);
                case.runs_at_smaller_values(to);
                if !case.is_a_blank() {
                if case.is_a_blank() {
                to.advice()
                to.words(" — for the matched value, ");
                to.words(" — for the unmatched value, as in the type of a variable bound before the `elim`, write `_` where the rest decides it, or give the `elim` a motive, `elim ")
                to.words(". This call does not name that variable, but it stands at it, as every recursive call here does: the variable is bound outside the function")
                }
                }
                } else {
            .name(&self.variable)
            .name(&self.variable)
            .name(&self.variable)
            .name(&self.variable)
            .quoted(&self.pattern)
            .words(" [ … ]`, `")
            .words("` from outside");
            .words("` is `")
            .words("` still uses the `")
            .words("`");
            // (An edit for each of two cases: the pattern does not fit in the type of a variable bound before the `elim`. What to write comes first, and the
            // parts are joined so that `report::laid_out` gives each a line.)
            Finding::CallStandsAtTheScrutinee { case } => {
            Finding::ScrutineeInARecursiveCall { case } => {
            Finding::ScrutineeUsedInACase { case } => {
            to.words(" (or `").quoted(apart);
            to.words("`, if the type of `")
            }
            }
            }
        if let Some(apart) = &self.apart {
        match self {
        self.inside(to);
        self.pattern.text() == Some("_")
        to.words(", but a case of this `elim` names its induction hypothesis, so these cases also run at smaller values, where a recursive call at `")
        to.words("inside this case of `elim ")
        }
        }
    /// A recursive call stands in a case of the `elim`, one of whose cases names its induction hypothesis, and the variable is bound outside the function: every call of the function stands at it,
    /// It is `_ ↦ e`.
    /// the case's pattern, as the term that it matches: a name for a hypothesis is left out, and what a host built is `…`
    /// the pattern has a `_` outside braces
    /// the same where the value's type has other parameters than the blocks around, if that is written otherwise
    /// The variable is written in an argument of a recursive call, and one of the `elim`'s cases names its induction hypothesis. The error's place is the variable.
    /// The variable is written in the case. The eliminator does not put the case's pattern in its place, so it would mean the unmatched value. The error's place is the variable.
    /// the variable that the `elim` matches on
    /// though none writes it. The error's place is the call.
    CallStandsAtTheScrutinee = "call-stands-at-the-scrutinee" { case: Box<Case> },
    fn inside(&self, to: &mut Wording) {
    fn is_a_blank(&self) -> bool {
    fn or_apart(&self, to: &mut Wording) {
    fn runs_at_smaller_values(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    pub apart: Option<Quoted>,
    pub has_a_blank: bool,
    pub pattern: Quoted,
    pub variable: NamedItem,
    ScrutineeInARecursiveCall = "scrutinee-in-a-recursive-call" { case: Box<Case> },
    ScrutineeUsedInACase = "scrutinee-used-in-a-case" { case: Box<Case> },
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ScrutineeInCase`: the variable that an `elim` with no motive matches on is used inside one of its cases (spec §4.10).
/// A case of an `elim` on a variable.
/// What is found.
impl Case {
impl Worded for Finding {
pub enum Finding in ScrutineeInCase {
pub struct Case {
shaped! {
shaped! {
use super::{NamedItem, Quoted, Worded, Wording};
}
}
}
}
}
}
