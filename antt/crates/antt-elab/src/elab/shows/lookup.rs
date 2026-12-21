// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on the look-up that fills an omitted `⦃x⦄` (spec §4.11a): which candidates fit, and what to write.

use super::error::ElabError;
use super::meta::SpineAt;
use super::termmap::same_node;
use super::{Cx, Elab, KernelRef, View, view, view_unless_defined};
use crate::ast::{Head, ImplicitBinder, InScope, Tm, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::implicit_required::{Finding, NotFilled};
use crate::matter::{NamedItem, ShownTerm};
use crate::span::Span;
use antt_terms::syntax::{DefId, Ix, RecordId, SortRef, Terms, Tm as K, TmId};
use antt_text::copy::{Found, Referent};
use antt_text::names::Made;

/// What a type ends in, where nothing that is unfolded, solved or assumed further can change that.
#[derive(Clone, Copy, PartialEq)]
enum Former {
    Record(RecordId),
    Data(SortRef),
    Path,
}

/// How many parts of a type are read: by an [`Outline`] and `has_values_apart`.
const PARTS_READ: u32 = 32;

/// How an [`Outline`] is read.
struct Reading {
    /// how many more parts
    left: u32,
}

impl Reading {
    fn new() -> Self {
        let left = PARTS_READ;
        Reading { left }
    }
}

/// A type or its argument, as far as its heads show: definitions are read through, and nothing is evaluated.
enum Outline {
    /// with its arguments; a path type with its family; a tuple type with its fields
    Former(Former, Vec<Outline>),
    /// alone, applied, projected or eliminated; and whether the whole is seen to be a type
    Stuck(Rigid, bool),
    /// a function type, by its codomain. One that may be over a dimension or a face is `Unknown`.
    Function(Box<Outline>),
    Unknown,
}

/// A head that does not compute.
#[derive(Clone, Copy, PartialEq)]
enum Rigid {
    Variable(Lvl),
}

impl Outline {
    /// It stands where a type does.
    fn a_type(self) -> Outline {
        match self {
            Outline::Stuck(head, _) => Outline::Stuck(head, true),
            other => other,
        }
    }

    /// True if the two differ. False says nothing.
    fn is_apart_from(&self, other: &Outline) -> bool {
        match (self, other) {
            (Outline::Unknown, _) | (_, Outline::Unknown) => false,
            (Outline::Function(_), Outline::Function(_)) => false,
            // (η can make two values with different heads equal, but no two types)
            (Outline::Stuck(x, a_type), Outline::Stuck(y, another)) => {
                x != y && (*a_type || *another)
            }
            (Outline::Former(f, xs), Outline::Former(g, ys)) => {
                f != g || xs.iter().zip(ys).any(|(x, y)| x.is_apart_from(y))
            }
            _ => true,
        }
    }

    /// Whether a candidate of the type `other`, at any arguments, has another type than this one.
    fn is_apart_from_the_end_of(&self, other: &Outline) -> bool {
        match other {
            Outline::Function(codomain) => self.is_apart_from_the_end_of(codomain),
            _ => self.is_apart_from(other),
        }
    }

    /// Whether this is a record or data type that none of `all` ends in, but for the one at the place `own`.
    fn is_alone_among(&self, all: &[Outline], own: Option<usize>) -> bool {
        matches!(
            self,
            Outline::Former(Former::Record(_) | Former::Data(_), _)
        ) && (all.iter().enumerate())
            .all(|(k, other)| Some(k) == own || self.is_apart_from_the_end_of(other))
    }
}

/// An omitted `⦃binder⦄` of `head`, at `at`, that was filled with an application: [`Applied::of`].
struct Filled {
    by: (Applied, u32),
    at: Span,
    in_the_signature: bool,
    head: String,
    binder: ImplicitBinder,
}

#[derive(PartialEq)]
enum Applied {
    Definition(DefId),
    Variable(Lvl),
}

impl Applied {
    /// What `t`, a term under `depth` variables, applies, through `in_s` and `out_s`, and to how many arguments. Each λ in front takes one off.
    fn of(ts: &Terms, mut t: TmId, depth: u32) -> Option<(Applied, u32)> {
        let (mut lambdas, mut arguments) = (0, 0u32);
        while let K::Lam(_, body) = ts.get(t) {
            (t, lambdas) = (body, lambdas + 1);
        }
        loop {
            match ts.get(t) {
                K::App(f, _) => (t, arguments) = (f, arguments + 1),
                K::InS(it) | K::OutS(it) => t = it,
                _ => break,
            }
        }
        let head = match ts.get(t) {
            K::Def(d, _) => Applied::Definition(d),
            K::Var(Ix(i)) => Applied::Variable(Lvl(depth + lambdas - 1 - i)),
            _ => return None,
        };
        Some((head, arguments.checked_sub(lambdas)?))
    }
}

/// Whether the two terms are made alike at the root, so that their parts stand for each other.
fn go_alike(ts: &Terms, [mut a, mut b]: [TmId; 2]) -> bool {
    while let (K::App(f, _), K::App(g, _)) = (ts.get(a), ts.get(b)) {
        (a, b) = (f, g);
    }
    same_node(ts, a, b)
}

impl<'a> Elab<'a> {
    pub(super) fn what_a_look_up_reads(&self) -> crate::records::Read {
        self.instances_here().map_or_else(
            || crate::incr::instances_read(self.block_in_hand.map(|it| it.1), std::iter::empty()),
            |it| it.read.clone(),
        )
    }

    fn reads_the_instances(&self) {
        let here = self.instances_here();
        self.seen.instances_are_read(self.what_a_look_up_reads());
        // (one that comes to be admitted may fit)
        for name in here.iter().flat_map(|it| &it.not_admitted) {
            self.head_name(*name);
        }
    }

    /// `show`, which prints the goal of a hole in `cx`. It leaves out just those instance variables and parents that the look-up finds again there.
    pub(super) fn showing_what_is_not_found_again<T>(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        show: impl FnOnce(&mut Self, &mut Reader<'_, '_>) -> T,
    ) -> T {
        let Some((found, calls)) = self.look_ups.found_here.take() else {
            return show(self, st);
        };
        self.look_ups.found_again = Some((cx.identity().0, found, calls));
        let shown = show(self, st);
        self.look_ups.found_again = None;
        shown
    }

    #[cold]
    pub(super) fn instance_is_not_filled(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (binder, head): (NamedItem, NamedItem),
        (goal, forced_to): (Val, Option<Val>),
        (why, asked): (NotFilled, Vec<super::error::Related>),
        at: Span,
    ) -> ElabError {
        let (wanted, unnamed, mut printed) = self.shown_val(cx, st, &goal, true);
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        // (what `IsSet A` or `Discrete A` unfolds to tells nothing)
        let a_function = matches!(view(st, goal), View::Pi { .. });
        (printed.iter_mut()).for_each(|it| it.told_computed = !a_function);
        let finding = Finding::InstanceIsNotFilled {
            binder,
            head: Box::new(head),
            wanted: ShownTerm::of(&wanted),
            level: is_a_level(cx, st, goal),
            for_a_host: cx.display.guest.is_some(),
            why: Box::new(why),
            forced: forced_to.is_some(),
            forced_to: (forced_to.map(|it| self.shown_val(cx, st, &it, false)))
                .filter(|(_, not_in_scope, _)| not_in_scope.is_empty())
                .and_then(|(shown, ..)| ShownTerm::try_of(&shown).map(Box::new)),
        };
        let mut refusal = ElabError::of(at, finding).with_related(asked);
        let mut unnamed = self.look_ups.unnamed.borrow().clone();
        unnamed.retain(|it| it.level < cx.lvl().0);
        let instances = self.instance_variables(cx);
        (unnamed.iter_mut()).for_each(|it| it.instance = instances.contains(&Lvl(it.level)));
        self.say_what_the_text_cannot_name(cx, &unnamed, &mut refusal);
        self.say_what_a_form_waits_for(cx, &mut refusal);
        self.compute_long_terms_later(cx, st, printed.as_slice(), &refusal);
        refusal
    }

    pub(super) fn is_seen_outside(&self) -> bool {
        let unfolds = self.of_an_abbrev || self.of_an_unfoldable;
        (self.signature_state.is_none() || unfolds)
            && self.ast.instances().is_some_and(|it| it.public)
    }

    /// The private instances that do not unfold everywhere, if other modules read the text in hand: the signature of what is `pub`, or the body of such an `abbrev` or `unfoldable` definition.
    pub(super) fn barred_instances(&self) -> Vec<(DefId, &'a str)> {
        if !self.is_seen_outside() {
            return Vec::new();
        }
        let private = |name: &TmRef| match self.ast.get(*name) {
            Tm::Head(Head::Global(g, _)) => Some(self.seen.row(*g))
                .filter(|row| row.private || Made::Generated.above(row.name).is_some()),
            _ => None,
        };
        let names = self.instances_here().into_iter().flat_map(|it| &it.names);
        (names.filter_map(private))
            .filter_map(|row| match row.kernel {
                KernelRef::Sealed(d) => Some((d, row.name.as_str())),
                KernelRef::Def(d) if row.axiom => Some((d, row.name.as_str())),
                _ => None,
            })
            .collect()
    }

    /// `refusal`, of two `types` that differ. If they differ only in instances, as they are written, one of which was looked up before that place, it gets the advice to leave that argument to the types.
    pub(super) fn with_what_was_looked_up(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        types: [Val; 2],
        mut refusal: ElabError,
    ) -> ElabError {
        // (a blank in the signature is not decided by the body)
        let before = |it: &&Filled| {
            it.at.start <= refusal.span.start
                && it.in_the_signature == self.signature_state.is_none()
        };
        let filled: Vec<&Filled> = self.look_ups.filled.iter().rev().filter(before).collect();
        if filled.is_empty() {
            return refusal;
        }
        let (ts, mut seen) = (self.terms(), crate::hash::Set::new());
        let graph = |ty| {
            let t = cx.k.quote(st, ty);
            self.metas.zonk_to_show(ts, st, t)
        };
        let (mut todo, mut first) = (vec![(types.map(graph), cx.lvl().0, None)], None);
        while let Some((sides, depth, inside)) = todo.pop() {
            st.step();
            let by = sides.map(|t| Applied::of(ts, t, depth));
            let found = |it: &&&Filled| by.iter().any(|by| by.as_ref() == Some(&it.by));
            let (inside, alike) = (inside.or(filled.iter().find(found)), go_alike(ts, sides));
            if alike {
                let [one, other] = sides.map(|t| ts.children_under(t));
                let parts = (one.into_iter().zip(other)).map(|(a, b)| ([a.0, b.0], depth + a.1));
                let parts = parts.filter(|it| seen.insert((*it, inside.is_some())));
                todo.extend(parts.map(|(sides, depth)| (sides, depth, inside)));
            } else if inside.is_some() {
                first = first.or(inside);
            } else {
                return refusal;
            }
        }
        if let Some(it) = first {
            let added = crate::matter::Added::AnInstanceWasLookedUp {
                binder: self.named_implicit(&it.binder),
                head: self.named_bare(&it.head, None),
            };
            (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
        }
        refusal
    }

    /// `found`, a term of `cx`, was put for the omitted `binder` of `head`.
    pub(super) fn was_looked_up(
        &mut self,
        cx: &Cx,
        (found, at): (TmId, Span),
        (head, binder): (String, ImplicitBinder),
    ) {
        let in_the_signature = self.signature_state.is_none();
        let by = Applied::of(self.terms(), found, cx.lvl().0);
        let filled = by.map(|by| Filled {
            by,
            at,
            in_the_signature,
            head,
            binder,
        });
        self.look_ups.filled.extend(filled);
    }

    pub(super) fn shown_whole(&self, cx: &Cx, st: &mut Reader<'_, '_>, v: Val) -> ShownTerm {
        let (shown, unnamed, _) = self.shown_val(cx, st, &v, false);
        (self.look_ups.unnamed.borrow_mut()).extend(unnamed.iter().cloned());
        ShownTerm::of(&shown)
    }

    pub(super) fn names_in_scope(&self) -> Vec<TmRef> {
        let key = (self.ast.tree(), self.block_in_hand.map(|it| it.0));
        if let Some((_, names)) =
            (self.look_ups.in_scope.borrow().as_ref()).filter(|it| it.0 == key)
        {
            return names.clone();
        }
        let all = self.instances_here().map_or(&[][..], |it| &it.names);
        let names: Vec<_> = (all.iter().copied().filter(|it| self.is_in_scope(*it))).collect();
        if !(all.iter()).any(|it| matches!(self.ast.get(*it), Tm::Head(Head::Where(_)))) {
            self.look_ups.in_scope.replace(Some((key, names.clone())));
        }
        names
    }

    pub(super) fn has_met_an_instance_binder(&self) -> bool {
        self.look_ups.a_binder_was_inserted
            // (a `pattern abbrev` may stand for a constructor with such a field)
            || !self.patterns.is_empty()
            || (self.ast.instances()).is_some_and(|it| !it.binders.is_empty())
    }

    /// Whether a `⦃ ⦄` binder has been met or a marked definition is in scope.
    pub(super) fn has_met_an_instance(&self) -> bool {
        self.has_met_an_instance_binder()
            || (self.instances_here()).is_some_and(|it| !it.names.is_empty())
    }

    /// The instance variables, each with whether a print leaves it out if no text can name it; and the candidates that the look-up is known to find again. At a hole the look-up has told both of
    /// the variables. Else a variable is left out unless the type of another is written alike (of two function types, the first domains are compared), or, outside a tactic's entry, that of a marked
    /// definition, where η does not make the two equal; and a candidate is in the second list if no other may end in its type. At a hole that list has the calls of parents too. It is empty in a host's term that is not read under its instances.
    pub(super) fn left_out_of_prints(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
        let (place, ups) = (cx.identity(), &self.look_ups);
        let how = [
            ups.found_again.is_some(),
            ups.for_an_entry.get(),
            self.signature_state.is_some(),
        ];
        let how = (how, super::solutions(self));
        let key = (
            place.0,
            std::rc::Rc::as_ptr(&cx.display).addr(),
            self.ast.tree(),
            how,
        );
        let known = ups
            .left_out
            .take()
            .filter(|it| it.0 == key && it.2.lists_as(self.seen));
        let anew = || {
            let (mut variables, mut found) = self.left_out_here(cx, st);
            let matched = |l: usize| cx.display.matched.has(Lvl(l as u32));
            variables.retain(|it| !matched(it.0.0 as usize));
            found.retain(|it| !matches!(it.1, Referent::Variable(l) if matched(l)));
            (variables, found)
        };
        let found = known.map_or_else(anew, |it| it.3);
        let held = (place.1, cx.display.clone());
        ups.left_out
            .set(Some((key, held, self.seen, found.clone())));
        found
    }

    fn left_out_here(&self, cx: &Cx, st: &mut Reader<'_, '_>) -> LeftOut {
        let told = (self.look_ups.found_again.as_ref()).filter(|it| it.0 == cx.identity().0);
        let asked = told.map(|it| &it.1);
        let all = self.instances_that_count(cx);
        let (ts, depth) = (self.terms(), cx.lvl().0);
        let typed = |l: &Lvl| {
            let mut ty = cx.k.lookup(st, depth - 1 - l.0).expect("in scope").ty;
            while let (w, Form::Sub(beneath, ..)) = (st.force(ty), st.m.view(st.peek(ty))) {
                ty = if w.glued { break } else { beneath };
            }
            (ty, cx.k.quote(st, ty))
        };
        let types = Vec::from_iter(all.iter().map(typed));
        let (numbered, named) = (&super::unify::ByNumber, &crate::fillings::tree::unrenamed);
        let mut trees = crate::fillings::tree::Walk::over(ts, numbered, named);
        let mut written = |t| match ts.get(t) {
            K::Pi(_, domain, _) => (true, trees.term(domain)),
            _ => (false, trees.term(t)),
        };
        let as_written = Vec::from_iter(types.iter().map(|it| written(it.1)));
        let mut times: crate::hash::Map<_, u32> = Default::default();
        (as_written.iter()).for_each(|it| *times.entry(*it).or_default() += 1);
        let alone = |(k, l): (usize, &Lvl)| match asked {
            Some(found) => (*l, found.contains(l)),
            None => (*l, times[&as_written[k]] == 1),
        };
        let mut alone: Vec<(Lvl, bool)> = all.iter().enumerate().map(alone).collect();
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        if self.look_ups.for_an_entry.get() || all.is_empty() && names.is_empty() {
            return (alone, Vec::new());
        }
        self.reads_the_instances();
        let bound = |it: &TmRef| {
            matches!(self.ast.get(*it), Tm::Head(Head::Where(_))) && self.is_in_scope(*it)
        };
        let bound = names.iter().copied().filter(bound).collect();
        let scope = Some((self.ast.tree(), self.block_in_hand.map(|it| it.0), bound));
        let mut kept = self.look_ups.outlined.borrow_mut();
        if kept.0 != scope {
            kept.1 = self.outlines_of(st, &self.names_in_scope());
            kept.0 = scope;
        }
        let outlined = |it: &(Val, _)| self.outline(st, (it.0, depth), &mut Reading::new());
        let variables: Vec<Outline> = types.iter().map(outlined).collect();
        let marked = kept
            .1
            .iter()
            .filter_map(|it| it.2)
            .filter(|_| asked.is_none());
        let marked = Vec::from_iter(marked.map(|it| (written(it), it)));
        for ((_, alone), its) in alone.iter_mut().zip(&as_written) {
            *alone &= !(marked.iter()).any(|it| it.0 == *its && self.has_values_apart(it.1));
        }
        if (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside) {
            return (alone, Vec::new());
        }
        let variable = |(k, its): (usize, &Outline)| {
            let apart = || {
                its.is_alone_among(&variables, Some(k))
                    && (kept.1.iter()).all(|it| its.is_apart_from_the_end_of(&it.1))
            };
            (asked.map_or_else(apart, |it| it.contains(&all[k])))
                .then_some(Referent::Variable(all[k].0 as usize))
        };
