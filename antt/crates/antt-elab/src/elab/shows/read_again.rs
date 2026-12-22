












                    let closed = !self.metas.holds_any_metavariable(ts, t);
                    let t = self.metas.zonk_to_show(ts, st, t);
                    let t = super::read_back_to_show_in_steps(k, st, of, v, &[], AN_ENTRY)?;
                    super::moved_down(ts, closed.then_some(t)?, n - l)
                && !all.any(|l| cx.display.hidden.has(l)),
                && !self.look_ups.stopped_in_a_copy
                && names.iter().all(|it| global(it).is_some())
                && self.patterns.is_empty()
                (ty.filter(|_| value != Some(None)), value.flatten())
                .then(|| shared.parameters.borrow().get(&l).copied());
                continue;
                let (began, ty) = (st.steps(), k.lookup(st, n - 1 - l).expect("in range").ty);
                let (ty, value) = (read(None, ty), value.map(|v| read(Some(ty), v)));
                let mut read = |of, v| {
                let value = super::definition_in(st, k.env(), n, l);
                shared.spent.update(|it| it + st.steps() - began);
                super::derived::free_levels(ts, t, l, &mut |named| todo.push(named));
                };
            (shared.parameters.borrow_mut()).extend(kept.map(|_| (l, entry)));
            (shared.spent.get() < ALL_ENTRIES).then_some(())?;
            ..
            .flat_map(|it| &it.not_admitted);
            .instances_here()
            .into_iter()
            // (they lead every context of the declaration, and read alike where no face is assumed)
            _ => None,
            ambient,
            are_all,
            are_all,
            are_all: !self.of_a_line
            arena: (self.ast, self.block_in_hand),
            assumed: cx.assumed.clone(),
            assumed: there.assumed.clone(),
            candidates,
            candidates: candidates.filter(|_| there.matched.is_empty() && !bound),
            candidates: named.map(|named| (variables(), named)),
            context: cx.identity(),
            entries,
            entries[l as usize] = entry;
            for t in entry.0.into_iter().chain(entry.1) {
            if cubical || std::mem::replace(&mut met[l as usize], true) {
            instances,
            instances,
            instances: self.what_a_look_up_reads(),
            kinds,
            let cubical = matches!(kinds[l as usize], LevelKind::Dim | LevelKind::Cof);
            let entry = kept.flatten().unwrap_or_else(|| {
            let kept = (l < parameters && there.has_no_face())
            matched: cx.matched_levels(),
            matched: cx.matched_levels(),
            matched: there.matched.clone(),
            public: self.is_seen_outside(),
            public: self.is_seen_outside(),
            public: there.public,
            super::derived::free_levels(ts, t, n, &mut |l| todo.push(l));
            symbols: self.body_symbols.borrow().clone(),
            Tm::Head(Head::Global(g, passes)) => Some((*g, passes.clone())),
            }
            }
            });
        &mut self,
        &self,
        (context, arena, self.matched.clone(), self.public)
        (cx, st): (&Cx, &mut Reader<'_, '_>),
        (cx, st): (&Cx, &mut Reader<'_, '_>),
        (self.ast, self.block_in_hand) = here;
        (self.ast, self.block_in_hand) = there.arena;
        (shared.spent.get() < ALL_ENTRIES && left > 2 * ALL_ENTRIES).then_some(())?;
        (there, shared): (&AtAHover<'a>, &Shared),
        (there, shared): (&AtAHover<'a>, &Shared),
        // (one that comes to be admitted may fit, so each is looked at)
        // (which `where` functions were in scope is no longer known)
        Ambient {
        ambient: Ambient,
        AtAHover {
        for &t in types {
        let (context, arena) = (self.context.0, self.arena.0.tree());
        let (mut entries, mut met) = (vec![(None, None); n as usize], vec![false; n as usize]);
        let (ts, k, n) = (self.terms(), &cx.k, cx.lvl().0);
        let ambient = Ambient {
        let Ambient {
        let aside = (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside);
        let barred = !self.barred_instances().is_empty();
        let bound = (self.instances_here()).is_some_and(|it| it.names.iter().any(bound));
        let bound = |it: &TmRef| matches!(self.ast.get(*it), Tm::Head(Head::Where(_)));
        let global = |name: &TmRef| match self.ast.get(*name) {
        let here = (self.ast, self.block_in_hand);
        let kinds = Vec::from_iter((0..n).rev().map(|i| kind_of(st, k.value(st, i))));
        let left = st.steps_left();
        let missing = !Vec::from_iter(missing.map(|it| self.head_name(*it))).is_empty();
        let missing = self
        let mut all = self.instance_variables_hidden_or_not(cx).into_iter();
        let mut todo = Vec::from_iter((0..n).filter(|l| kinds[*l as usize] == LevelKind::Prf));
        let named = named.filter(|_| !aside && !barred && !missing);
        let named: Option<Vec<_>> = self.names_in_scope().iter().map(global).collect();
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        let parameters = self.modules.params().min(n);
        let variables = || self.instances_that_count(cx).iter().map(|l| l.0).collect();
        self.around((cx, st), (there, shared), ambient, &[t])
        self.assumed.len() <= usize::from(!self.symbols.is_empty())
        self.matched.is_empty() && self.has_no_face()
        Some(Around {
        t: TmId,
        todo.extend(0..parameters);
        todo.extend(ambient.candidates.iter().flat_map(|it| &it.0));
        types: &[TmId],
        while let Some(l) = todo.pop() {
        }
        }
        }
        }
        } = self.ambient_at(cx);
        })
        };
        };
    ) -> Option<Around> {
    ) -> Option<Around> {
    /// [`Cx::identity`]
    /// as [`Ambient`]'s
    /// Equal for two places at which a print is read alike.
    /// It stands under no `elim` and no face.
    /// The context `cx` of the hover's type `t`. It reads the entries that `t` names, the blocks' variables, the proofs and the instances. `None`: there are no steps left for that.
    /// The same of these types, with what the elaborator goes by there.
    /// the symbols, which the body's beginning sets
    arena: (&'a Ast, Option<(usize, crate::scope::ModuleId)>),
    assumed: Vec<(TmId, u32)>,
    context: (usize, super::Held),
    fn has_no_face(&self) -> bool {
    matched: Vec<u32>,
    pub(super) fn ambient_at(&self, cx: &Cx) -> Ambient {
    pub(super) fn around(
    pub(super) fn around_a_hover(
    pub(super) fn at_a_hover(&self, cx: &Cx) -> AtAHover<'a> {
    pub(super) fn is_in_one_case(&self) -> bool {
    pub(super) fn key(&self) -> (usize, u32, Vec<u32>, bool) {
    pub(super) symbols: super::LineSymbols,
    public: bool,
    super::termmap::size_at_most(ts, t, 4096).is_some()
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Reads a printed type back, to find which of its implicit arguments have to be written (`antt_text::copy::Copier::asking`; spec §7.2).
//! The print goes through the parser, the scope checker and the elaborator, in a small task of its own, as the type of a `let` at the place would.
/// The steps that it may take to read a type or a value of a hover's context, and all of them for one declaration's hovers.
/// What is kept of a hover's place until the declaration ends, for [`Elab::around_a_hover`].
/// Whether `t` is small enough, as a tree, to be read back or to stand in the context of a reading.
const ALL_ENTRIES: u64 = 200_000;
const AN_ENTRY: u64 = 4096;
impl AtAHover<'_> {
impl Elab<'_> {
impl<'a> Elab<'a> {
pub(crate) use crate::elab::read_again::*;
pub(super) fn is_small(ts: &antt_terms::syntax::Terms, t: TmId) -> bool {
pub(super) struct AtAHover<'a> {
use antt_terms::syntax::TmId;
use crate::ast::{Ast, Head, Tm, TmRef};
use crate::elab::shows::kcx::*;
use super::{Cx, Elab, LevelKind};
}
}
}
}
}
