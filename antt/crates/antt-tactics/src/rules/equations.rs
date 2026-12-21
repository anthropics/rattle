// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lemmas as equations and facts, and the index by which a place finds the equations that may fit it.

use super::copies::{Laid, at_records, copies};
use super::{Copied, Fact, Given, NoEquation, Opened, Rules, Taken, Unfit, Unopened};
use crate::added::*;
use crate::lemma::{Arg, Lemma, those_in_brackets};
use crate::matcher::{Heads, Key, Last, lasts_may_fit};
use crate::tc::Tc;
use antt_tree::looks::ForATest;
use antt_values::{DefId, Map, Name, Subst, Val, View};
use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

/// What a step by an equation gives.
#[derive(Clone, Copy, PartialEq)]
pub enum Gives {
    Path,
    /// a pair of converse functions
    Iff,
    /// a proof of the side that is found, for which `Unit` is put
    Proof,
}

#[derive(Clone)]
pub struct Equation {
    pub of: Copied,
    /// marked `←`
    pub back: bool,
    pub gives: Gives,
    /// The side that is found and the other, over `of.open`. A proof has `NONE` for the other.
    pub from: Val,
    pub to: Val,
    /// the type of both; `NONE` unless it gives a path
    pub ty: Val,
    /// the open arguments in `⦃ ⦄`
    pub in_brackets: Vec<Key>,
    /// of `from`
    pub heads: Heads,
    pub known: Rc<Known>,
}

/// What is worked out of an equation when it is first asked.
#[derive(Default)]
pub struct Known {
    pub permutes: OnceCell<bool>,
    /// without and with function parts
    pub nests: [OnceCell<bool>; 2],
    pub congruence: OnceCell<Option<crate::iff::Congruence>>,
}

impl Equation {
    fn new(tc: &mut Tc, of: Copied, back: bool, gives: Gives, [from, to, ty]: [Val; 3]) -> Self {
        Equation {
            in_brackets: those_in_brackets(&of.args, &of.in_brackets),
            heads: tc.heads(Some(&of.open), from),
            known: Rc::default(),
            of,
            back,
            gives,
            from,
            to,
            ty,
        }
    }

    /// The round that tries it.
    fn round(&self) -> Round {
        match (self.gives, self.back) {
            (Gives::Path, false) => Round::Unmarked,
            (Gives::Path, true) => Round::Marked,
            _ => Round::Iff,
        }
    }

    pub(super) fn under(&self, tc: &mut Tc, face: Subst) -> Equation {
        let of = self.of.under(tc, face);
        let [from, to, ty] = [self.from, self.to, self.ty].map(|it| tc.m.subst(it, face));
        let heads = match from == self.from {
            true => self.heads.clone(),
            false => tc.heads(Some(&of.open), from),
        };
        // (whether it permutes goes by the equation as the call has it)
        let known = match [from, to] == [self.from, self.to] || self.gives == Gives::Proof {
            true => self.known.clone(),
            false => Rc::new(Known {
                permutes: crate::simp::apply::permutes(tc, self).into(),
                ..Known::default()
            }),
        };
        Equation {
            of,
            from,
            to,
            ty,
            heads,
            known,
            ..self.clone()
        }
    }
}

/// Whether the line of a path type, in head form, is one type all along.
fn is_constant(tc: &mut Tc, path: Val, at_0: Val) -> bool {
    let View::Ext(_, family, _) = tc.m.view(path) else {
        return false;
    };
    !tc.m.terms.mentions(family, 0, 1) || {
        let (under, i) = tc.m.assume(tc.cx, Val::INTERVAL);
        let at = tc.m.run_of(&[i]);
        let at_i = tc.m.family(path, at);
        tc.m.conv_ty(under.depth as usize, at_i, at_0)
    }
}

/// The copy, whose type ends in `end`, as an equation.
fn equation(tc: &mut Tc, (of, end): (Copied, Val), back: bool) -> Result<Equation, Unfit> {
    let head = tc.m.force(end);
    let (gives, (a, b, ty)) = match tc.m.view(head) {
        View::Ext(..) => (Gives::Path, tc.ends(head).ok_or(Unfit::NoEnds)?),
        _ => {
            let (a, b) = tc.converse(tc.cx, head).ok_or(Unfit::NoEnds)?;
            (Gives::Iff, (a, b, Val::NONE))
        }
    };
    if gives == Gives::Path && !is_constant(tc, head, ty) {
        return Err(Unfit::LineVaries);
    }
    let [from, to] = if back { [b, a] } else { [a, b] };
    let it = Equation::new(tc, of, back, gives, [from, to, ty]);
    if it.heads.last == Last::Any && it.heads.defs.is_empty() {
        return Err(Unfit::Bare(match (gives, &it.of.lemma) {
            (Gives::Iff, _) => CONVERSE,
            (_, Lemma::Con(_)) => "AConstructor",
            _ => "ADefinitionOrATerm",
        }));
    }
    Ok(it)
}

/// Whether a fact's conclusion shows some argument, and is no universe, variable or empty type.
fn may_become_unit(tc: &mut Tc, of: &Copied, proves: Val) -> bool {
    let head = tc.m.force(proves);
    !matches!(tc.m.view(head), View::Type(_) | View::Var(_))
        && !matches!(tc.m.view(head), View::Data(d, ..) if tc.m.data(d).cons.is_empty())
        && !of.shown_in(tc, proves).terms.is_empty()
}

const CONVERSE: &str = "ConverseFunctions";

pub fn opened(
    tc: &mut Tc,
    heads: Vec<(Unopened, Laid)>,
    givens: &[Given],
    at_need: bool,
) -> Result<Opened, NoEquation> {
    let records = at_records(tc, givens);
    let (mut equations, mut facts, mut passed) = (Vec::new(), Vec::new(), None);
    // the facts that may turn their statements into `Unit`, each with the number of equations before it
    let mut proving = Vec::new();
    for (it, laid) in heads {
        for (mut of, end) in copies(tc, (&it, laid), (givens, &records), at_need) {
            let given = match it.taken {
                Taken::Equation { given } => given,
                Taken::Fact { given, proves } => {
                    of.settled_by.extend(given);
                    proving.extend(proves.then_some((equations.len(), facts.len())));
                    facts.push(Fact {
                        of,
                        proves: end,
                        fitted: Rc::default(),
                        heads: Rc::default(),
                    });
                    continue;
                }
            };
            let entry = it.entry;
            match equation(tc, (of, end), it.back) {
                Ok(it) => equations.push(it),
                Err(why @ Unfit::Bare(is)) if is == CONVERSE || !it.back && given.is_some() => {
                    passed.get_or_insert(NoEquation { entry, why });
