// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck call of a `where` function is shown by the function's name, where the text can write it.
//!
//! What is shown is read through such a function, so its call stands there as an eliminator. An application that is the function's body at some arguments, node for node, is shown as the
//! call at those.

use super::lift::WhereFn;
use super::seen::Seen;
use super::shown_calls::literal_of;
use super::{Cx, Elab, termmap};
pub(crate) use crate::elab::shown_helpers::*;
use antt_terms::syntax::{Name, Tm, TmId};
use std::rc::Rc;

/// How many nodes one body may have, and how many pairs of nodes one match may compare.
const MOST: u64 = 4_096;

impl Elab<'_> {
    /// [`Self::helpers_in_view`], for later prints of `shown`, terms of `cx`, if those may come to show an eliminator.
    pub(super) fn helpers_for(&self, cx: &Cx, shown: &[TmId]) -> Vec<Helper> {
        let mut wanted = false;
        if !self.where_names.is_empty() {
            let look = |_, it| match it {
                Tm::Def(d, _) => wanted = wanted || self.seen.is_a_memo(d),
                it => wanted |= matches!(it, Tm::Elim(..) | Tm::Meta(_)),
            };
            self.terms().for_each_reachable(shown, look);
        }
        match wanted {
            true => self.helpers_in_view(cx.lvl().0, &cx.reach().bound_with_no_entry()),
            false => Vec::new(),
        }
    }

    /// The functions that the text can write beneath `depth` binders, unless a variable hides them; the first declared first. `no_entry`: the names there that have no entry in the context.
    pub(super) fn wheres_in_view(&self, depth: u32, no_entry: &[Name]) -> Vec<Rc<WhereFn>> {
        let mut all = self.where_fns.in_order();
        all.retain(|f| {
            let hidden = (no_entry.iter()).any(|x| *self.terms().name_str(*x) == *f.name);
            f.shown_from.is_some_and(|from| from <= depth) && !hidden
        });
        all
    }

    /// [`Self::wheres_in_view`], those whose bodies may eliminate something. It takes no step.
    pub(super) fn helpers_in_view(&self, depth: u32, no_entry: &[Name]) -> Vec<Helper> {
        let shown = |f: Rc<WhereFn>| {
            let mut known = self.helpers_bodies.borrow_mut();
            let body = known.entry(f.lifted.meta);
            let (arguments, body) = (*body.or_insert_with(|| self.body_of(&f)))?;
            let told = super::determined::told_among_the_last(&f.determined, f.telescope.len());
            Some(Helper {
                name: f.name.clone(),
                telescope: super::telescope_in_hand(&f.telescope, &told),
                binders: (f.shown_from?, arguments),
                body,
            })
        };
