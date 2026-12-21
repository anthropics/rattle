






















                                number,
                                word: DeclaredSyntax::of_an_option(&code.options()[which as usize]),
                            .collect(),
                            .map(|&(which, number)| cannot_infer::GivenOption {
                            })
                        (scope.writable(l) && b.shadows.is_empty()).then_some(b.hint)
                        let b = scope.facts(l);
                        longest: DeclaredSyntax::of_a_shape(longest),
                        options: (call.options.iter())
                        return found;
                        shorter: DeclaredSyntax::of_a_shape(shorter),
                        tactic: self.named_bare(&name, None),
                        tactic: self.named_bare(&name, None),
                        tactic: self.named_bare(&name, None),
                        tactic: self.named_bare(&name, None),
                        took: n,
                        took: n,
                        took: n,
                    .collect()
                    .map(|l| {
                    call.at,
                    call.at,
                    call.at,
                    call.at,
                    cannot_infer::Finding::TacticCallEndedByAnOptionHasNoGoal {
                    cannot_infer::Finding::TacticThatCouldTakeFewerHasNoGoal {
                    cannot_infer::Finding::TacticThatCouldTakeMoreHasNoGoal {
                    cannot_infer::Finding::TacticWithNoArgumentHasNoGoal {
                    found.push((t, format!("the {part} of `{name}`")));
                    if !all {
                    let name = crate::names::shown(&ts.name_str(entry.name)).into_owned();
                    tactic: self.named_bare(&name, None),
                    takes: n,
                    }
                    })
                    },
                    },
                    },
                    },
                (0..self.cx.k.lvl().0 as usize)
                )
                )
                )
                )
                call.at,
                cannot_infer::Finding::TacticAtItsFullArityHasNoGoal {
                continue;
                ElabError::of(
                ElabError::of(
                ElabError::of(
                ElabError::of(
                if self.holds_something_open(t) {
                let value = cx.k.eval(st, ts.add(K::Var(Ix(depth - 1 - l))));
                read(st, value)
                || self.written_names(st)[level.0 as usize].is_some();
                }
                },
            && let antt_terms::syntax::Tm::Var(i) = self.el.terms().get(last)
            && let Some(longest) = code.shapes().iter().find(|s| s.places.len() == s.arity())
            && n < longest.arity()
            && self.el.has_met_an_instance_binder()
            )
            .by_live_names(st, self.el, &[], self.cx.k.lvl().0, |scope, _| {
            .filter(|s| s.arity() < n)
            .max_by_key(|s| s.arity())
            // (a `let` by its terms: read back, each value would hold all those before it)
            cx.note_that_nothing_is_open();
            ElabError::of(
            false => seen.header_brings(name) && !super::own_item_named(seen, name),
            false => self.el.whole_name_said(&format!("{of}.{name}")),
            for (t, part) in [(value, "value"), (ty, "type")] {
            if no_term(st, entry.ty) {
            let entry = cx.k.lookup(st, depth - 1 - l).expect("in scope");
            let level = Lvl(self.cx.k.lvl().0 - 1 - i.0);
            let ty = (written.definition.and(written.ty)).unwrap_or_else(|| read(st, entry.ty));
            let value = written.definition.unwrap_or_else(|| {
            let written = elaborated[l as usize];
            named &= !self.cx.display.matched.has(Lvl(l))
            named &= !self.el.instance_variables(self.cx).contains(&level)
            return refused(|| {
            return refused(|| {
            return refused(|| {
            return refused(|| {
            self.has_shown(metas.not_in_scope);
            shown
            true => !seen.another_is_meant(&place.blocks, name),
            true => name.into(),
            }
            }
            })
            });
            });
            });
            });
            });
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        (said.as_slice().iter()).for_each(|part| whole.push(part.with_whole_paths()));
        (self.el).as_an_entry(|| self.el.show_tm_with_texts(self.cx, st, t, of, texts))
        (self.el).as_an_entry(|| self.show_tm_if_named(st, t, u32::MAX))
        (self.el).look_later_for_what_it_is_stuck_on(self.cx, st, at.0, &quoted, searched);
        (self.el).named_bare(&self.el.terms().name_str(name), None)
        (v, read_back): (&Val, TmId),
        // (An option ends its call. So in `search depth 7 L` the call is `search depth 7`, applied to `L`.)
        // (it could have taken more, so it is not given too many)
        // (left out at the end of a list's entry, it is not looked up: the entry stays a function of it)
        // (the innermost first, which as a rule is decided last)
        // (the one surprise of a tactic that can be called with fewer items)
        // (the scrutinee of an enclosing `elim`)
        all: bool,
        at: At,
        both.map(|(shown, metas)| {
        crate::matter::ShownTerm::of(&Self::show_tm(self, st, t))
        cx,
        cx: &Cx,
        el,
        first: &Val,
        first: &Val,
        for l in (below..depth).rev() {
        found
        found.extend(goal.map(|it| (it, "the goal".into())));
        goal: Option<Val>,
        if !call.options.is_empty()
        if found.is_empty() {
        if let antt_terms::syntax::Tm::App(_, last) = self.el.terms().get(t)
        if let Some(shorter) = without_a_word()
        if n == 0 {
        if without_a_word().any(|s| s.arity() > n) {
        let (at, kind, message) = (at.0, NoteKind::Tactic, whole.into());
        let (below, elaborated) = (cx.determined_below().0, cx.as_elaborated());
        let (code, name, shape) = self.tactic_of(call.tactic, call.shape);
        let (depth, ts) = (cx.k.lvl().0, self.terms());
        let (quoted, searched) = (shown.print(), (*v, read_back));
        let (seen, place) = (self.el.seen, self.el.place());
        let (shown, unnamed, _) = self.el.shown_tm(self.cx, st, t);
        let (shown, unnamed, print) = self.el.shown_tm(self.cx, st, t);
        let _begun = self.printing_beginnings(crate::tactic::A_BEGINNING.max(10 * most as usize));
        let both = (self.el).shown_together(self.cx, st, None, [first, second], false, false);
        let brought = match of == crate::session::PRIM_MODULE_NAME {
        let goal = goal.filter(|it| !no_term(st, *it)).map(|it| read(st, it));
        let goal = goal.filter(|it| self.holds_something_open(*it));
        let mut all = self.printed.take();
        let mut found = Vec::new();
        let mut named = unnamed.iter().all(|v| v.level >= of);
        let mut unnamed = self.unnamed.take();
        let mut whole = crate::message::Parts::default();
        let n = shape.arity();
        let no_term = |st: &Reader<'_, '_>, ty| ty == Val::NONE || st.is_a_binder_sort(ty);
        let read = |st: &mut Reader<'_, '_>, v| cx.k.quote(st, v);
        let without_a_word = || (code.shapes().iter()).filter(|s| s.places.len() == s.arity());
        match brought && !seen.means_something_of_the_declaration(&place, name) {
        most: u32,
        named.then_some(shown)
        of: Option<&Val>,
        of: u32,
        print.into_iter().for_each(|print| all.push(print));
        printed: Default::default(),
        refused(|| {
        second: &Val,
        second: &Val,
        self.cx
        self.el.note_once(Note { at, kind, message });
        self.el.printing_beginnings(bytes)
        self.el.what_the_text_writes(self.cx, st, t)
        self.has_printed(Some(print));
        self.has_shown(unnamed);
        self.printed.set(all);
        self.shown_tm(st, t).clipped(most)
        self.unnamed.set(unnamed);
        Self::show_two_vals(self, st, first, second).map(|part| crate::matter::ShownTerm::of(&part))
        shown
        shown: &crate::message::Part,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        super::derived::free_levels(self.el.terms(), t, self.cx.k.lvl().0, &mut |l| {
        t: (TmId, &super::WrittenHere),
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        texts: antt_text::copy::Texts,
        unnamed.extend(more);
        unnamed: Default::default(),
        use antt_terms::syntax::{Ix, Tm as K};
        use crate::report::NoteKind;
        {
        {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        })
        })
        });
        };
    (done, here.unnamed.take(), here.printed.take())
    ) -> [crate::matter::ShownTerm; 2] {
    ) -> [crate::message::Part; 2] {
    ) -> crate::matter::ShownTerm {
    ) -> Option<crate::message::Part> {
    ) -> Option<crate::message::Part> {
    ) -> Option<crate::message::Part> {
    ) -> super::WrittenHere {
    ) -> Vec<(TmId, String)> {
    ) -> Vec<Option<std::sync::Arc<str>>> {
    ) {
    // (private: nothing outside this module comes by the elaborator through a `Here`)
    /// The beginning of the term `t`.
    /// The refusal of a call that is only ever checked, where nothing supplies a type.
    /// the variables that the terms shown through this handle show, and that the text cannot name at `cx`
    /// those that may be shown computed
    /// What holds something open, as a term and in words: the types and values of variables, then `goal`. Without `all`: the first of them.
    cx: &'t Cx,
    cx: &Cx,
    el: &'t mut Elab<'a>,
    el: &mut Elab<'a>,
    fn has_printed(&self, print: Option<super::Printed>) {
    fn has_shown(&self, more: super::Few<super::NotInScope>) {
    let done = work(&mut here);
    let mut here = Here {
    printed: std::cell::Cell<super::Few<super::Printed>>,
    pub(crate) fn begun_tm(
    pub(crate) fn binder_named(&self, name: antt_terms::syntax::Name) -> crate::matter::NamedItem {
    pub(crate) fn note_in_a_probe(&mut self, at: At, said: crate::message::Parts) {
    pub(crate) fn printing_beginnings(&self, bytes: usize) -> super::Beginnings {
    pub(crate) fn searched_in_vain(
    pub(crate) fn show_an_entry_if_named(
    pub(crate) fn show_tm(&self, st: &mut Reader<'_, '_>, t: TmId) -> crate::message::Part {
    pub(crate) fn show_tm_if_named(
    pub(crate) fn show_tm_with_texts(
    pub(crate) fn show_two_vals(
    pub(crate) fn shown_tm(&self, st: &mut Reader<'_, '_>, t: TmId) -> crate::matter::ShownTerm {
    pub(crate) fn shown_two(
    pub(crate) fn spelled(&self, of: &str, name: &str) -> String {
    pub(crate) fn what_the_text_writes(
    pub(crate) fn written_names(
    pub(super) fn open_in_sight(
    pub(super) fn tactic_needs_a_goal<T>(&self, call: Written<'_>) -> EResult<T> {
    unnamed: std::cell::Cell<super::Few<super::NotInScope>>,
    work: impl FnOnce(&mut Here<'_, 'a>) -> T,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
) -> (T, super::Few<super::NotInScope>, super::Few<super::Printed>) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a tactic's words ask of the place where its call stands (spec §4.13).
/// `work` with a handle that shows terms at `cx`; and what they showed.
/// The elaborator at one place: what answers a tactic.
impl<'a> Elab<'a> {
impl<'a> Here<'_, 'a> {
impl<'a> Here<'_, 'a> {
pub(crate) struct Here<'t, 'a> {
pub(super) fn showing_at<'a, T>(
use antt_terms::syntax::TmId;
use crate::elab::shows::kcx::*;
use crate::matter::{DeclaredSyntax, cannot_infer};
use crate::report::Note;
use crate::tactic::At;
use super::call_words::Written;
use super::error::{EResult, ElabError, refused};
use super::{Cx, Elab};
}
}
}
}
}
