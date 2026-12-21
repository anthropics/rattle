// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a printed type back, to find which of its implicit arguments have to be written (`antt_text::copy::Copier::asking`; spec §7.2).
//!
//! The print goes through the parser, the scope checker and the elaborator, in a small task of its own, as the type of a `let` at the place would.

use super::{Cx, Elab, LevelKind};
use crate::ast::{Ast, Head, Tm, TmRef};
pub(crate) use crate::elab::read_again::*;
use crate::elab::shows::kcx::*;
use antt_terms::syntax::TmId;

/// The steps that it may take to read a type or a value of a hover's context, and all of them for one declaration's hovers.
const AN_ENTRY: u64 = 4096;

const ALL_ENTRIES: u64 = 200_000;

impl Elab<'_> {
    pub(super) fn ambient_at(&self, cx: &Cx) -> Ambient {
        let aside = (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside);
        let barred = !self.barred_instances().is_empty();
        // (one that comes to be admitted may fit, so each is looked at)
        let missing = self
            .instances_here()
            .into_iter()
            .flat_map(|it| &it.not_admitted);
        let missing = !Vec::from_iter(missing.map(|it| self.head_name(*it))).is_empty();
        let global = |name: &TmRef| match self.ast.get(*name) {
            Tm::Head(Head::Global(g, passes)) => Some((*g, passes.clone())),
            _ => None,
        };
        let named: Option<Vec<_>> = self.names_in_scope().iter().map(global).collect();
        let variables = || self.instances_that_count(cx).iter().map(|l| l.0).collect();
        let named = named.filter(|_| !aside && !barred && !missing);
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        let mut all = self.instance_variables_hidden_or_not(cx).into_iter();
        Ambient {
            public: self.is_seen_outside(),
            are_all: !self.of_a_line
                && !self.look_ups.stopped_in_a_copy
                && self.patterns.is_empty()
                && names.iter().all(|it| global(it).is_some())
                && !all.any(|l| cx.display.hidden.has(l)),
            candidates: named.map(|named| (variables(), named)),
            instances: self.what_a_look_up_reads(),
            matched: cx.matched_levels(),
        }
    }
}

/// What is kept of a hover's place until the declaration ends, for [`Elab::around_a_hover`].
pub(super) struct AtAHover<'a> {
    /// [`Cx::identity`]
    context: (usize, super::Held),
    assumed: Vec<(TmId, u32)>,
    /// the symbols, which the body's beginning sets
    pub(super) symbols: super::LineSymbols,
    arena: (&'a Ast, Option<(usize, crate::scope::ModuleId)>),
    /// as [`Ambient`]'s
    matched: Vec<u32>,
    public: bool,
}

impl AtAHover<'_> {
    fn has_no_face(&self) -> bool {
        self.assumed.len() <= usize::from(!self.symbols.is_empty())
    }

    /// It stands under no `elim` and no face.
    pub(super) fn is_in_one_case(&self) -> bool {
        self.matched.is_empty() && self.has_no_face()
    }

    /// Equal for two places at which a print is read alike.
    pub(super) fn key(&self) -> (usize, u32, Vec<u32>, bool) {
        let (context, arena) = (self.context.0, self.arena.0.tree());
        (context, arena, self.matched.clone(), self.public)
    }
}

impl<'a> Elab<'a> {
    pub(super) fn at_a_hover(&self, cx: &Cx) -> AtAHover<'a> {
        AtAHover {
            context: cx.identity(),
            assumed: cx.assumed.clone(),
            symbols: self.body_symbols.borrow().clone(),
            arena: (self.ast, self.block_in_hand),
            matched: cx.matched_levels(),
            public: self.is_seen_outside(),
        }
    }
