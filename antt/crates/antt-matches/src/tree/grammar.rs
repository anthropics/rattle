



                .filter(|(other, _)| *other == variable)
                .iter()
                .map(|(_, at)| *at);
                at,
                at,
                continue;
                explicit, named, ..
                field,
                hypotheses.push((hypothesis, at));
                hypothesis,
                let parts = explicit.iter().chain(named.iter().map(|n| &n.pat));
                let places: Vec<At<S>> = same.collect();
                name: Some(name),
                return refuse(s, Why::NonLinear { variable, places }, second);
                to_do.extend(parts.rev().map(Next::Read));
                to_do.push(Next::Note(*hypothesis, *at));
                to_do.push(Next::Read(field));
            && let Some(&(named, place)) = hypotheses.first()
            if let Some(second) = same.clone().nth(1) {
            let same = names
            names_and_hypotheses(pat, &mut names, &mut hypotheses);
            Next::Note(hypothesis, at) => {
            Next::Read(pat) => pat,
            Pat::Blank { .. } | Pat::Dimension { name: None, .. } => {}
            Pat::Con {
            Pat::Tuple { parts, .. } => to_do.extend(parts.iter().rev().map(Next::Read)),
            Pat::Variable { name, at }
            Pat::WithHypothesis {
            return refuse(s, Why::Scope { named, place }, place);
            | Pat::Dimension {
            }
            }
            }
            }
            } => names.push((*name, *at)),
            } => {
            } => {
        /// A hypothesis to note once its field has been read.
        /// A pattern to read.
        for &(variable, _) in &names {
        for pat in clause.explicit.iter().chain(named_pats) {
        if form == Form::Clauses
        let mut hypotheses: Vec<(Option<PatVar>, At<S>)> = Vec::new();
        let mut names: Vec<(PatVar, At<S>)> = Vec::new();
        let named_pats = clause.named.iter().map(|n| &n.pat);
        let pat = match next {
        match pat {
        names.extend(hypotheses.iter().filter_map(|&(h, at)| Some((h?, at))));
        Note(Option<PatVar>, T::At),
        Read(&'a Pat<T>),
        {
        }
        }
        }
        }
        };
    // A stack, not recursion, so that a deep pattern cannot overflow; the next thing to do is
    // last.
    /// One thing that is still to be done.
    enum Next<'a, T: Types> {
    f: &Function<S::T>,
    for clause in &f.clauses {
    form: Form,
    hypotheses: &mut Vec<(Option<PatVar>, T::At)>,
    let mut to_do = vec![Next::Read(pat)];
    let refuse = |s: &mut S, why, at| Err(Label::empty(form).refused(s, why, at));
    names: &mut Vec<(PatVar, T::At)>,
    Ok(())
    pat: &Pat<T>,
    s: &mut S,
    while let Some(next) = to_do.pop() {
    }
    }
    }
) -> Result<(), FailedOf<S>> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! [`crate::text`] or by [`crate::state::State::initial`], which makes the refusal `Why::Arity`.
//! What a left-hand side may be (4.1), as far as it is not held already by the types of
/// 4.1: "A variable occurs at most once on a left-hand side. A clause names no hypothesis." The
/// second is asked of a function's clauses alone: a case of a local `elim` may name one (12.4).
/// the hypotheses that it names. A hypothesis is `None` where the pattern gives it no name; it
/// The names that a pattern binds, a constructor's explicit patterns before its named ones, and
/// then binds nothing.
fn names_and_hypotheses<T: Types>(
pub fn held_to_the_grammar<S: Sem>(
use crate::sem::{At, Sem, Types};
use crate::state::Label;
use crate::text::{Form, Function, Pat, PatVar};
use crate::why::{FailedOf, Why};
}
}
