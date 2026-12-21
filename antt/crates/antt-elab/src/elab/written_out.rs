













                    args[*k] = place;
                    cons: vec![*c],
                    continue;
                    explicit: last(fields.len()).into(),
                    let fields = |c| &el.seen.row(c).telescope[..];
                    let tk = Toks::new(el.src, el.toks);
                    name_the_fields((&con, span), &mut pats, tk, &fields);
                    named: Kids::none(),
                    under.into_iter().map(Some).collect()
                    under.into_iter().map(Some).collect()
                (Part::Argument(k), _) => {
                (Part::Con(.., explicit), Holds::Anything) => vec![None; explicit.len()],
                (Part::Con(c, ..), Holds::Con(its, under)) if *c == its => {
                (Part::Tuple(0) | Part::Again(_), _) => continue,
                (Part::Tuple(n), Holds::Anything) => vec![None; *n],
                (Part::Tuple(n), Holds::Tuple(under)) if under.len() == *n => {
                _ => return None,
                con: PatHead::Con(Vec::new()),
                if let Some(el) = read_by {
                let (con, under) = (PatHead::Con(vec![*con]), last(fields.len()));
                let mut pats = under.into_iter().map(ArgPat::Explicit).collect();
                let no_hypothesis = |ps: &Vec<Pat>| !ps.iter().any(|p| matches!(p, Pat::Hyp(..)));
                Part::Again(k) => CallArg::Again(vec![args[*k].clone()].into()),
                Part::Argument(k) => args[*k].clone(),
                Part::Con(c, _, fields) => CallArg::Con {
                Part::Tuple(0) => CallArg::Blank,
                Part::Tuple(n) => CallArg::Tuple(last(*n).into(), Labels::places()),
                Pat::Con { con, span, pats }
                Pat::Tuple(Some(last(*n)).filter(no_hypothesis)?)
                pats: Vec::new(),
                span,
                }
                }
                }
                }
                },
            done.push(made);
            let made = match part {
            let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
            let place = todo.pop()?;
            let under = match (part, place.map_or(Holds::Anything, at)) {
            Part::Again(_) => Pat::Tuple(Vec::new()),
            Part::Argument(k) => args[*k].take().expect("each once"),
            Part::Con(_, con, fields) => {
            Part::Tuple(0) if opens => Pat::Con {
            Part::Tuple(n) => {
            todo.extend(under.into_iter().rev());
            }
            }
            },
            };
            };
        &self,
        at: &dyn Fn(P) -> Holds<P>,
        at_these(&self.parts, blanks, (Span::default(), None)).expect("a blank stands anywhere")
        done.pop().expect("it has a head")
        done.push(made);
        for part in &self.parts {
        for part in self.parts.iter().rev() {
        let (mut todo, mut args) = (vec![Some(root)], vec![None; self.takes()]);
        let blanks = vec![Some(Pat::Tuple(Vec::new())); self.takes()];
        let made = match part {
        let mut done: Vec<CallArg<T>> = Vec::new();
        let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
        root: P,
        self.given.iter().filter(|given| **given).count()
        Some(args)
        }
        }
        };
    (span, read_by): (Span, Option<&super::shows::Elab<'_>>),
    ) -> Option<Vec<Option<P>>> {
    /// a constructor, its row, and the numbers of its explicit fields
    /// a variable, for which a pattern may write more
    /// it has level parameters
    /// Its call at `args` as the text of a recursive call's argument: what [`at_these`] is to a pattern.
    /// Its pattern, with a blank for each argument.
    /// of each of its arguments: whether a pattern gives it
    /// outermost first
    /// something else, at which only an argument may stand
    /// that argument, where it stands again
    /// the argument of that number, among those that a pattern gives
    /// The place of each argument in the case at `root`, if the two agree; no place for an argument that lies beneath a variable of the case.
    /// with its explicit fields
    Again(usize),
    Anything,
    Argument(usize),
    Con(ConRef, GlobalId, Vec<u32>),
    Con(ConRef, Vec<P>),
    done.pop()
    for part in parts.iter().rev() {
    Itself,
    let (mut done, opens): (Vec<Pat>, _) = (Vec::new(), read_by.is_some());
    mut args: Vec<Option<Pat>>,
    parts: &[Part],
    pub(crate) at_levels: bool,
    pub(crate) def: DefId,
    pub(crate) fn arguments_at<P: Copy>(
    pub(crate) fn at_blanks(&self) -> Pat {
    pub(crate) fn spelled<T: Types<Con = ConRef>>(&self, args: &[CallArg<T>]) -> CallArg<T> {
    pub(crate) fn takes(&self) -> usize {
    pub(crate) given: Vec<bool>,
    pub(crate) parts: Vec<Part>,
    Tuple(usize),
    Tuple(Vec<P>),
    }
    }
    }
    }
    }
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
) -> Option<Pat> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a definition at the head of a pattern stands for (spec §4.10).
/// `parts` at `args`, with its constructors at `span`; `None` if an `(x → h)` would stand in a tuple. `read_by`: who will read a clause's body under it. Then an empty record in the value is matched as one,
/// A group with its patterns written out, and its [`super::shows::Elab::patterns`].
/// and the fields in `⦃ ⦄` are named; else they are blanks.
/// What stands at a place of a case, for [`StandsFor::arguments_at`].
/// What the call of a definition computes to.
impl StandsFor {
impl StandsFor {
pub(crate) enum Holds<P> {
pub(crate) enum Part {
pub(crate) fn at_these(
pub(crate) struct StandsFor {
pub(crate) type WrittenOut = (Scoped, Arc<[StandsFor]>);
use antt_matches::sem::Types;
use antt_matches::text::{CallArg, Kids, Labels};
use antt_terms::syntax::{ConRef, DefId};
use crate::ast::{ArgPat, GlobalId, Pat, PatHead};
use crate::scope::{Scoped, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;
use std::sync::Arc;
}
}
}
}
}
}
