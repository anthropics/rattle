











                                        .any(|shown| !given.contains(&shown.name))
                                    && !on_names.field;
                                    && !on_names.hidden
                                    && !ty.contains('‹')
                                    && (names.not_in_scope_in(ty, &|_| None, &|_| None).iter())
                                    .then(|| format!("({name} : {ty})"))
                                    return None;
                                (whole && self.names_what_a_text_can(*t))
                                // (every mark that a print can hold: for a name that the place cannot write, `‹private …›`; on a name, `x@1`, `_@0`)
                                if to_paste
                                let (t, ty) = shown.as_ref()?;
                                let on_names = crate::report::marks_in(&ty);
                                let ty = crate::message::antt_syntax::part(ty);
                                let whole = !ty.contains(antt_text::print::CUT_MARKER)
                                {
                                }
                            "‹hidden›" => "_".into(),
                            .collect()
                            .map(|(name, shown)| {
                            name => crate::names::written(name),
                            })
                        && shown.printed.iter().all(|(t, _)| self.holds_only(*t, long))
                        (bare.iter().zip(&their_types))
                        (self.seen.row_of_kernel(&[Def(d), Sealed(d), Field(d)])).is_some()
                        .collect();
                        .map(|name| match &**name {
                        _ => bare.join(" "),
                        let d = self.seen.whose_twin(d).unwrap_or(d);
                        None => bare.join(" "),
                        said if said.len() <= READABLE => said,
                        Some(typed) => typed.join(" "),
                        use super::KernelRef::{Def, Field, Sealed};
                        })
                    !shown.printed.is_empty()
                    (of.not_in_scope.iter()).any(|shown| given.contains(&shown.name))
                    // (`to_paste`: nor a variable of the place's own context that the text does not name there: `(x : M)` cannot be pasted where the clause passes
                    // (one declared without a name, which no print shows, has none; one whose name is a reserved word is written as a text writes it, `«in»`)
                    // `M` over. The sentence keeps such a type, which tells its reader what `x` is.)
                    // cannot be pasted, being not written out, cut, or holding a mark or a definition that no text can name. Then the names alone,
                    // Each type as the sentence spells a term, not by its plain print, which shows a stuck call as a raw eliminator. `None`: a type that
                    // which a `λ` takes too.
                    _ => true,
                    beneath = joined(typed(true));
                    beneath_said = match joined(typed(false)) {
                    continue;
                    let bare: Vec<std::borrow::Cow<'_, str>> = (given.iter())
                    let joined = |typed: Option<Vec<String>>| match typed {
                    let typed = |to_paste: bool| -> Option<Vec<String>> {
                    st.in_a_share(|st| st.a_short_part(depth, whole, (READABLE / 8, true)))??;
                    stuck_on.push(name);
                    Tm::Def(d, _) => {
                    Tm::Elim(..) => eliminators,
                    }
                    };
                    };
                    };
                "the kernel's rules refuse this term, and antt could not say why",
                && let Some(def) = self.def_read(d)
                && match node {
                (it.clone(), it.sides, [false; 2])
                (less || !written).then(|| under.k.eval(st, t))
                .collect();
                .filter(|shown| shown.level < cx.k.lvl().0)
                .flat_map(|of| of.not_in_scope.iter())
                .flatten()
                .flatten())
                .is_some_and(|it| it.name.starts_with(NATIVE_MODULE_PREFIX))
                .map(|shown| shown.name.clone())
                .then(|| (clipped(wanted, &texts[0]), clipped(found, &texts[1])))
                .then(|| st.broken_off_at(st.steps() + STEPS, computed))
                // (a native operation unfolds nowhere: that it does not unfold here is no part of any mend)
                // (where neither half shows one of the binders nothing is said: the pair can be pasted as it stands)
                [&of_found, &of_wanted].iter().all(|shown| {
                antt_terms::ErrorKind::TypeMismatch,
                false => half,
                if !stuck_on.contains(&name) {
                if def.name.starts_with(NATIVE_MODULE_PREFIX) {
                if shows(&of_found) || shows(&of_wanted) {
                let given = &names.names[cx.k.lvl().0 as usize..];
                let it =
                let less = size(t, size(read, most).unwrap_or(most)).is_some();
                let name = self.said_in(&under, def.name).to_string();
                let shows = |of: &super::ShownMetas| {
                let t = st.quote_in(q, v, Unfolding::Everything);
                q.until(st.steps() + STEPS / 16),
                return v;
                self.shown_together_with(&under, st, [&sides[0], &sides[1]], &bound);
                true => half.clipped(READABLE as u32),
                Unfolding::Nothing.into(),
                v,
                || long && !around && begins(&texts[0]) != begins(&texts[1]);
                }
                }
                }
                })
                };
                };
            && !native(d)
            && !self.guard_of(d).into_iter().all(holds)
            (new && short && written())
            (wanted
            )
            );
            .into()
            .unwrap_or(v)
            .unwrap_or_else(plain)
            // (asked of the terms that were printed, not of their texts)
            // (beside two long types also the beginnings of a long pair tell something, if they differ)
            // (not the two types over again; and two that read alike tell nothing)
            // (the binders' types are printed with the pair, by one assignment of names: a binder declared without a name gets one only once a print shows it)
            antt_terms::Error::new(
            beneath,
            beneath.clear();
            beneath_said,
            beneath_said.clear();
            crate::values::refused::Pair::new(Val::NONE, types_here),
            cx.k.lvl().0,
            Err(()) => self.pointed(cx, st, both, types, &[])?.ok(),
            false => st.in_a_share(|st| st.refused_at(depth, types_here, natives))??,
            fine = fine
            for_good,
            if !long {
            if let Some((_, names)) = of_found.printed.first() {
            if let Some(d) = self.stuck_on(&under, st, v)
            let ([(found, of_found), (wanted, of_wanted)], their_types) =
            let (written, most) = (self.could_be_written(read), STEPS as usize);
            let begins = |text: &String| crate::message::antt_syntax::clipped(text, READABLE / 2);
            let clipped = |half: crate::message::Part, text: &String| match text.len() > READABLE {
            let computed = |st: &mut Reader<'_, '_>| {
            let name = st.name(name);
            let new = texts[0] != texts[1] && texts != *types;
            let q = Q::new(under.k.lvl().0);
            let read = st.quote_as_a_graph(
            let short = texts.iter().all(|text| text.len() <= READABLE)
            let size = |t, most| super::termmap::size_at_most(self.terms(), t, most);
            let texts = [&wanted, &found].map(|half| half.print().into_text());
            let wanted = !(written && size(read, SHORT).is_some());
            let written = || {
            Ok(it) => Some(it),
            pair,
            return Some(Err(()));
            return Some(Ok(None));
            self.def_read(d)
            stuck_on,
            true => {
            under = under.bind_unwritten(st, name, ty);
            unnamed = ([&of_wanted, &of_found].into_iter())
            unnamed,
            unnamed.clear();
            {
            }
            }
            }
            }
            };
            };
            };
        &self,
        &self,
        &self,
        &self,
        (closed.then(worded).flatten().flatten())
        (self.seen.row_of_kernel(&[super::KernelRef::Sealed(d)])).is_some()
        (st.in_a_share(|st| st.assumed_where_they_differ(depth.0, first))).unwrap_or_default()
        );
        // (beside two long types a side that no author writes is computed as far as it goes, and a long one if that shortens it)
        // (uncounted: each node of a term that has just been read back is looked at once)
        // (what was solved on the way here may have gone by a definition that did not unfold)
        [a, b]: [Val; 2],
        actual: Val,
        both: [Val; 2],
        cx: &Cx,
        cx: &Cx,
        depth: Lvl,
        expected: Val,
        fine
        for &(name, ty) in &bound {
        for v in parted.into_iter().rev() {
        if around && matches!(shown, None | Some(None)) {
        if pair.in_the_cube {
        if pair.is_none() {
        k: &KCxt,
        let (both, natives) = ([actual, expected], self.metas.natives().ops);
        let (depth, whole) = (
        let (mut beneath, mut beneath_said) = (String::new(), String::new());
        let (mut under, [a, b]) = (cx.clone(), pair.sides);
        let (pair, parted, [beneath_two_that_wait, for_good]) = match self.metas.anything_open() {
        let (ts, mut fine) = (self.terms(), true);
        let [ty, a, b] = [ty.unwrap_or(Val::NONE), a, b].map(|v| st.solved(v));
        let around = pair.sides != parted;
        let bound = st.bound_on_the_way(&pair);
        let bound = Vec::from_iter(bound.iter().map(|it| it.1));
        let closed = super::meta::a_metavariable_in(ts, t).is_none();
        let first = crate::values::refused::Pair::new(ty, [a, b]);
        let for_good = for_good && !st.reads().reads.iter().any(met);
        let holds = |s| cx.k.theory().holds(s);
        let levels = self.metas.level_names(&self.level_names);
        let long = crate::report::are_long(types);
        let met = |it: &Read| matches!(it.item(), ItemRef::Def(d) if self.is_shut(cx, d));
        let mut stuck_on = Vec::new();
        let mut unnamed = Vec::new();
        let native = |d| {
        let pair = shown.flatten();
        let plain = || {
        let shown = (!beneath_two_that_wait).then(|| {
        let sides = [a, b].map(|v| {
        let t = self.metas.zonk_to_show_what_the_kernel_shows(ts, t);
        let tells = pair.is_some() || !stuck_on.is_empty();
        let ts = self.terms();
        let types_here = both.map(|v| st.solved(v));
        let worded = || st.in_a_share(|st| k.denied(st, &levels, t, ty));
        match self.pointed(cx, st, both, types, natives)? {
        natives: &[antt_terms::syntax::DefId],
        self.holds_only(t, false)
        self.holds_only(t, true)
        self.note_reads(st);
        Some(Ok(tells.then_some(Pointed {
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        t: TmId,
        ts.for_each_reachable(&[t], |_, node| {
        ty: Option<Val>,
        ty: Option<Val>,
        types: &[String; 2],
        types: &[String; 2],
        }
        }
        }
        }
        }
        }
        })))
        });
        });
        });
        };
        };
        };
    ) -> Option<Option<Pointed>> {
    ) -> Option<Result<Option<Pointed>, ()>> {
    ) -> super::Denied {
    ) -> Vec<antt_terms::syntax::DefId> {
    ///
    ///
    /// `natives`: the operations of which two calls around the pair may be shown in its place. `Err`: there are two such calls, and they cannot be shown.
    /// `suc (g m)` against `suc (g n)`, where the last judgment is `m` against `n`, on the way to which `unW (wr m)` stands against `unW (wr n)`: those might be equal if `unW`
    /// `ty` (`None`: two types) down to the one at which the kernel's conversion answers "different". So of `suc (g m)` against `suc m`, with `g m = unW (wr m)`, it is `unW`; so too of
    /// `types`: the expected and the found type as the refusal prints them. `None` if it says nothing of where they differ, or what it
    /// a form that reads back.)
    /// A twin has no row either, and is asked after by its `abbrev`: a print writes it by that name or, where that gives no text, as its body. The
    /// body needs no look: only a plain shorthand gets a twin, which holds no eliminator, and no definition without a row but a twin.
    /// computed. Of `suc (unW (wr m))` against `zero` it is nothing, since those differ whatever `unW` computes to.
    /// It goes by the first judgment that does not hold, in conversion's order. `depth`: of the context in which they were compared.
    /// says cannot be printed in the refusal's terms.
    /// table of names. `eliminators`: whether a raw eliminator may stand in it.
    /// The constants that the two sides of a failed comparison are stuck on at their heads on the way to where they differ: at each judgment that does not hold, from `sides` at
    /// The refusal of `t` at `ty`, or as a type, by the kernel's rules.
    /// Walks `actual` and `expected` down to the pair at which they part (`values/refused.rs`); while something is open, to a short pair on the way.
    /// Whether `d` is sealed and does not unfold in `cx`, though a line might open it, be it by another definition's name. A native operation unfolds nowhere.
    /// Whether `t` holds no definition but such as a text can name. (A raw eliminator may stand in it: a print shows it as the call that was read, or in
    /// Whether `t` holds no raw eliminator, and no definition but such as a text can name.
    /// Whether every definition in `t` is one that a text can name: a case that antt lifted out of a function, or what a form made, has no row in the
    fn could_be_written(&self, t: TmId) -> bool {
    fn holds_only(&self, t: TmId, eliminators: bool) -> bool {
    fn is_shut(&self, cx: &Cx, d: antt_terms::syntax::DefId) -> bool {
    fn names_what_a_text_can(&self, t: TmId) -> bool {
    fn pointed(
    pub(crate) fn assumed_where_they_differ(
    pub(crate) fn denied(
    pub(crate) fn point_at_the_refusal(
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! texts agree as far as they are printed, that tells nothing, so the two are compared once more, down to the pair at which they part. The same finds a definition with holes that a refusal turns on.
//! Where conversion answered "different". A type mismatch shows its two types, and what they compute to. Where one of them cannot be computed within the display's steps, or the two
/// The most bytes of a side that is shown.
/// The most steps in which a side is computed.
const READABLE: usize = 400;
const STEPS: u64 = 200_000;
impl Elab<'_> {
pub(crate) use crate::elab::refused::*;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{Tm, TmId};
use antt_terms::trace::Read;
use crate::elab::shows::kcx::*;
use crate::session::NATIVE_MODULE_PREFIX;
use crate::values::refused::SHORT;
use super::{Cx, Elab};
}
