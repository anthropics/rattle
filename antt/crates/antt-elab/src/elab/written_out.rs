// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a definition at the head of a pattern stands for (spec §4.10).

use std::sync::Arc;

use antt_terms::syntax::{ConRef, DefId};

use antt_matches::sem::Types;
use antt_matches::text::{CallArg, Kids, Labels};

use crate::ast::{ArgPat, GlobalId, Pat, PatHead};
use crate::scope::{Scoped, Toks};
use crate::session::instances::name_the_fields;
use crate::span::Span;

/// A group with its patterns written out, and its [`super::shows::Elab::patterns`].
pub(crate) type WrittenOut = (Scoped, Arc<[StandsFor]>);

/// What the call of a definition computes to.
#[derive(Clone, Debug)]
pub(crate) struct StandsFor {
    pub(crate) def: DefId,
    /// it has level parameters
    pub(crate) at_levels: bool,
    /// of each of its arguments: whether a pattern gives it
    pub(crate) given: Vec<bool>,
    /// outermost first
    pub(crate) parts: Vec<Part>,
}

#[derive(Clone, Debug)]
pub(crate) enum Part {
    /// the argument of that number, among those that a pattern gives
    Argument(usize),
    Tuple(usize),
    /// that argument, where it stands again
    Again(usize),
    /// a constructor, its row, and the numbers of its explicit fields
    Con(ConRef, GlobalId, Vec<u32>),
}

impl StandsFor {
    pub(crate) fn takes(&self) -> usize {
        self.given.iter().filter(|given| **given).count()
    }

    /// Its call at `args` as the text of a recursive call's argument: what [`at_these`] is to a pattern.
    pub(crate) fn spelled<T: Types<Con = ConRef>>(&self, args: &[CallArg<T>]) -> CallArg<T> {
        let mut done: Vec<CallArg<T>> = Vec::new();
        for part in self.parts.iter().rev() {
            let mut last = |n: usize| done.drain(done.len() - n..).rev().collect::<Vec<_>>();
            let made = match part {
                Part::Argument(k) => args[*k].clone(),
                Part::Again(k) => CallArg::Again(vec![args[*k].clone()].into()),
                Part::Tuple(0) => CallArg::Blank,
                Part::Tuple(n) => CallArg::Tuple(last(*n).into(), Labels::places()),
                Part::Con(c, _, fields) => CallArg::Con {
                    cons: vec![*c],
                    explicit: last(fields.len()).into(),
                    named: Kids::none(),
                },
            };
            done.push(made);
        }
        done.pop().expect("it has a head")
    }
}

/// What stands at a place of a case, for [`StandsFor::arguments_at`].
pub(crate) enum Holds<P> {
    /// with its explicit fields
    Con(ConRef, Vec<P>),
    Tuple(Vec<P>),
    /// a variable, for which a pattern may write more
    Anything,
    /// something else, at which only an argument may stand
