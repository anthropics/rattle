
















                                .collect(),
                                .map(|k| self.a_label(labels.nth(k)))
                            && (projection || label || self.is_made_up(own, name, ty.is_none())))
                            .map(|(k, &part)| (Some(part), fields.get(k).cloned().flatten())),
                            labels: (0..slots.len())
                            parts: slots.len() as u32,
                        !(blank
                        (slots.iter().enumerate().rev())
                        **of = several;
                        *nth
                        .and_then(|&column| of.skeleton.get(column).cloned().flatten());
                        .as_ref()
                        .extend(asked.iter().filter(&mut same).map(|(to, _)| (*to, slot)));
                        .is_none_or(|kept| kept.spelled() != written.spelled())
                        // (a label is no name for a part: at a field with implicit arguments none may stand)
                        // (no pattern binds `p.0`)
                        constructor: self.con_in_a_pattern(*c),
                        crate::elab::shows::termmap::alike_where_read(ts, free, its, *other)
                        false => m::SkeletonHolds::Tuple {
                        false => todo.push(*part),
                        let blank = proposed && named != Some(own);
                        let label = labeled.contains(&slot) && !self.is_named_in_the_text(own);
                        let next = todo.pop()?;
                        let no_name = whole && self.may_write(label, slot, k) != MayWrite::APattern;
                        let projection = to_paste && name.spelled().contains('.');
                        let whole = matches!(label.row(part).parts, Parts::Whole);
                        None => m::SkeletonHolds::Dimension { name },
                        None => self.named_by_its_print(value),
                        operator: self.con_in_operator_form(*c),
                        parts: slots.len() as u32,
                        return Wholes::default();
                        Some(_) => m::SkeletonHolds::Variable { name },
                        Some(new) => self.variable(new),
                        Some(next)
                        todo.extend(label.row(next).parts.steps().map(|it| it.1));
                        todo.push(((!no_name).then_some(part), None));
                        true => m::SkeletonHolds::Record {
                        true => wholes.records.push((*part, None)),
                        },
                        },
                    && !(names.iter()).all(|(_, args)| args.iter().flatten().any(holds_it))
                    && !names.is_empty()
                    && crate::fixity::is_operator_name(name)
                    && el.seen.in_operator_form_at(&el.place(), whole, name),
                    && hidden.iter().any(|first| first == written.spelled())
                    && holds_it(&slot)
                    && kept
                    && let Some(written) = name
                    &mut place.holds
                    &mut places[at].holds
                    (Some(slot), binder)
                    (wholes.moves)
                    );
                    *name = None;
                    .any(|it| Some(it) == *kept)
                    .into_iter()
                    .is_read_as_something_else_in_a_pattern(&self.judge.el.place(), name.spelled()))
                    .map(|slot| (slot, self.held_at(label, slot))),
                    .or_else(|| written.map(|tok| el.named_at(tok)));
                    // (a slot that was itself taken apart has this constructor, but not what lies beneath it)
                    0 | 1 => names.len().checked_sub(1),
                    constructor: con, ..
                    continue;
                    false => Holds::Itself,
                    for (k, &part) in slots.iter().enumerate().rev() {
                    hidden = true;
                    hidden = wholes.moves.len() == before;
                    if hidden && !taken_apart.iter().any(|other| same(&other)) {
                    labeled.extend(slots.iter().filter(|_| by_labels));
                    let again = (self.bound_again.iter()).find(|(old, _)| *old == own);
                    let before = wholes.moves.len();
                    let binder = (of.columns.get(k))
                    let by_labels = self.takes_no_tuple(label, slot);
                    let fields = self.implicit_binders(*c);
                    let its = self.held_at(label, slot);
                    let mut same = |(_, other): &&(Slot, TmId)| {
                    let mut todo = vec![*from];
                    let name = shown.filter(|name| {
                    let shown = match again.map(|(_, new)| *new) {
                    m::SkeletonHolds::Con {
                    m::SkeletonHolds::Variable { name: None }
                    match by_labels {
                    match self.is_private(label, slot, k) {
                    match ty {
                    name.take_if(|name| taken.iter().any(|it| it == name.spelled()));
                    names.clear();
                    places.push(m::SkeletonPlace { implicit, holds });
                    several => std::mem::take(&mut first).then(|| {
                    slots.iter().partition(|field| label.row(**field).implicit);
                    std::iter::from_fn(|| {
                    taken.extend(name.iter().map(|name| name.spelled().to_string()));
                    todo.extend(
                    todo.extend(args.into_iter().rev().map(|slot| (slot, None)));
                    true => Holds::Con(*c, explicit),
                    value: self.term(value),
                    wholes.records.push((slot, None));
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    }),
                    });
                    };
                    };
                && (el.seen).in_operator_form_at(&el.place(), &el.whole_name_at(of.name), &name)
                && (projected.is_some() || self.takes_no_tuple(label, slot))
                && crate::fixity::is_operator_name(&name)
                && let projected = projected.filter(|(_, path)| leads_to_it(slot, path))
                && let Some(written) = self.judge.name_of_the_whole(self.member, label, slot)
                && whole.moves.is_empty()
                (&row.parts, ty, &mut by_names)
                (Parts::Con(c, slots), _) => {
                (Parts::Tuple(slots, _), _) if slots.is_empty() => {
                (Parts::Tuple(slots, labels), _) => {
                (Parts::Whole, None) => m::SkeletonHolds::Decided {
                (Parts::Whole, Some(own)) => {
                (true, Some(binder)) => Some(self.judge.el.named_implicit(&binder)),
                .arguments_at(slot, &at)
                .collect();
                .filter(|_| fit.len() < MOST_NAMES)
                .map(|(k, &slot)| {
                // (a prime is the printer's, put there to tell the binder's declared name from something else in scope: the name is then nobody's)
                _ => None,
                _ => None,
                _ => {}
                constructor: el.named_so(&crate::names::written(name), Some(whole)),
                continue;
                continue;
                continue;
                fit.push((name, g, args));
                for (k, part) in parts(slot).iter().enumerate() {
                if *kept != Some(slot)
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                if let m::SkeletonHolds::Variable { name } | m::SkeletonHolds::Dimension { name } =
                if let Some((holds, args)) = nth.map(|nth| names.swap_remove(nth)) {
                let (implicit, explicit): (Vec<Slot>, _) =
                let (implicit, holds) = (None, m::SkeletonHolds::Variable { name: None });
                let el = &*self.judge.el;
                let holds = m::SkeletonHolds::Variable { name: name.clone() };
                let holds_it = |from: &Slot| {
                let mut names = self.names_for(label, (slot, ty), named);
                let name = (projected.map(|(name, _)| el.named_bare(name, None)))
                let nth = match names.len() {
                level = level.into_iter().flat_map(parts).copied().collect();
                m::SkeletonHolds::Con {
                match implicit.into_iter().all(free) {
                operator: !el.toks.minted
                outside.push(slot);
                parts: args.len() as u32,
                Parts::Con(..) if hidden => {
                Parts::Tuple(..) if !hidden && self.takes_no_tuple(label, slot) => {
                patterns.push(it.at_blanks());
                places.push(m::SkeletonPlace { implicit, holds });
                places.push(m::SkeletonPlace { implicit, holds });
                slot = *from;
                slots
                view(self.judge.st, ty),
                View::Record { .. } | View::Labeled(_)
                wholes.push(places.len());
                wholes.records.push((slot, name));
                {
                {
                {
                || name.spelled().ends_with(['\'', '′'])
                || self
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
                } => (con.spelled().split_once('.')).map(|(first, _)| first.to_string()),
                })
                },
                };
                };
            !el.toks.minted
            && (bare == if dimension { "i" } else { "x" }
            (holds, args.clone())
            (label.columns.iter().enumerate().rev())
            )
            )
            .collect()
            .map(|field| field.implicit.clone())
            .trim_end_matches(|c: char| c == '\'' || c == '′' || c.is_ascii_digit());
            // (a definition marked `pattern` does not stand at or around a constructor that was moved)
            // (a refusal's label is settled where the refusal is made)
            _ => MayWrite::APattern,
            _ if self.judge.local.is_some() => None,
            arguments: (label.columns.len() - whole.left_out) as u32,
            else {
            false => Wholes::default(),
            for _ in path.split('.') {
            for at in Vec::from_iter(others.chain(wholes.iter().copied())) {
            for place in &mut places {
            Form::Clauses | Form::Statement => Some(self.function_named(of.name)),
            Form::LocalElim => None,
            head,
            if el.fits_at(&here.k, st, (g, &it), ty) {
            if let (Parts::Con(..), Some(ty), Some((nth, of, kept))) =
            if let Parts::Tuple(..) = label.row(slot).parts
            if let Some((_, from)) = whole.moves.iter().find(|(to, _)| *to == slot) {
            if let Some((_, name)) = whole.records.iter().find(|(record, _)| *record == slot) {
            k.is_some_and(|k| self.is_private(label, slot, k))
            let (name, g, args) = &fit[k];
            let (value, ty) = row.held.as_held();
            let el = &*self.judge.el;
            let first_of_a_path = |place: &m::SkeletonPlace| match &place.holds {
            let hidden: Vec<String> = places.iter().filter_map(first_of_a_path).collect();
            let holds = m::SkeletonHolds::Con {
            let holds = match (&row.parts, row.own) {
            let implicit = match (label.row(slot).implicit, binder) {
            let k = parts.position(|(_, part)| label.row(part).own == Some(y));
            let kept = named.and_then(|x| self.variable(x));
            let mut level = vec![slot];
            let mut parts = label.row(slot).parts.steps();
            let mut taken: Vec<String> = Vec::new();
            let name = self.spelled(el.name(of.name));
            let others = (0..places.len()).filter(|at| !wholes.contains(at));
            let row = label.row(slot).clone();
            let row = label.row(slot);
            let Some(args) = it
            let Some(mut slot) = slot else {
            let whole = el.whole_name_of(el.seen.kernel_of(*g)).expect("admitted");
            level.iter().any(|slot| label.row(*slot).own == named)
            match label.row(slot).parts {
            matches!(
            matches!(row.parts, Parts::Whole) && (named.is_none() || row.own != named)
            operator,
            Parts::Con(_, parts) | Parts::Tuple(parts, _) => &parts[..],
            Parts::Con(c, slots) => {
            Parts::Tuple(slots, _) => Holds::Tuple(slots.clone()),
            Parts::Whole => &[],
            Parts::Whole => Holds::Itself,
            Parts::Whole if free(slot) && label.row(slot).own.is_some() => Holds::Anything,
            places,
            places.push(m::SkeletonPlace { implicit, holds });
            return Vec::new();
            return wholes;
            Some(View::Record { id, .. }) => self.judge.may_write(id, k),
            stood.push(slot);
            todo.extend(parts(slot).iter().map(|part| (*part, hidden)));
            true => self.written_whole(label, named),
            Vec::from_iter(
            wholes.left_out = label.columns.len().saturating_sub(1);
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
            }
            }
            } else {
            };
            };
            };
            };
            };
            };
        !self.is_named_in_the_text(x)
        &mut self,
        &mut self,
        (declared.iter().flat_map(|declared| &declared.fields))
        (label.row(slot).held.as_held().1).is_some_and(|ty| {
        (proposed, to_paste): (bool, bool),
        (self.skeleton_naming(label, (proposed, proposed), None, None)).0
        (self.stands.iter()).any(|(y, stands)| *y == x && stands.named_in_the_text)
        (skeleton, stood)
        (slot, ty): (Slot, Val),
        // (asked as every proposal asks it: no for a `where` function, a member of a block and a function of a `module _` block, whatever fixity lines they have)
        // (no slot: an argument of a definition marked `pattern` that lies beneath a variable, or a field at which no name may stand)
        // (Nor does a proposal write a name that a pattern would not bind: a field that is declared under an operator's name, or spelled as a constructor is. The text's own names do bind.)
        // (One spelling names one place. A record that is written whole gives way, and so does the second place of a variable whose constructor was written twice.)
        // A variable hides a module of its spelling in the patterns of its own clause: beside `lib.Low.pa` a variable `lib` is proposed as a blank. Not the one that the
        // each slot that is still to be written, with its binder, if an implicit place is written by it; the next one last
        // each slot with whether it lies where nothing is written
        // proposal's right-hand side names.
        // whether `named` lies as many parts beneath `slot` as `path` has labels
        asked.retain(|slot| outside.contains(slot));
        each.collect()
        for (name, g, it) in el.patterns_to_propose(here, st) {
        if !wholes.is_empty() || !whole.moves.is_empty() {
        if fit.is_empty() {
        if label.form == Form::LocalElim && self.judge.cases_of.is_none() {
        if proposed {
        if wholes.records.is_empty() && left_out.is_empty() {
        label.in_order().into_iter().any(|slot| {
        label: &Label<K>,
        label: &Label<K>,
        let (el, st, here) = (&mut *self.judge.el, &mut *self.judge.st, &self.here);
        let (left_out, written) = label.columns.split_at(wholes.left_out);
        let (mut fit, mut patterns) = (Vec::new(), Vec::new());
        let (mut places, mut first) = (Vec::new(), true);
        let (mut wholes, mut labeled, mut stood) = (Vec::new(), Vec::new(), Vec::new());
        let (mut wholes, mut outside) = (Wholes::default(), Vec::new());
        let (ts, stack) = (self.judge.el.terms(), self.judge.el.seen.stack());
        let [taken_apart, asked] = [taken_apart, asked].map(|slots| {
        let at = |slot: Slot| match &label.row(slot).parts {
        let bare = (name.spelled())
        let case = el.as_a_pattern(st, slot, &at);
        let data = self.judge.el.seen.directory();
        let declared = (data.global_of_conref(c)).and_then(|g| data.constructors_of_any(g));
        let each = used.into_iter().flatten().map(|k| {
        let free = &mut crate::elab::shows::termmap::Uncounted::in_a_task(stack);
        let free = |slot: Slot| {
        let head = match label.form {
        let leads_to_it = |slot: Slot, path: &str| {
        let mut asked = self.judge.decided_and_matched(self.member, label);
        let mut taken_apart = outside.clone();
        let mut todo = Vec::from_iter(records.chain(left_out).map(|slot| (*slot, true)));
        let mut todo = written.to_vec();
        let mut todo: Vec<(Option<Slot>, Option<ImplicitBinder>)> =
        let of = self.function();
        let operator = head.is_some() && {
        let parts = |slot: Slot| match &label.row(slot).parts {
        let projected = shown.as_ref().and_then(|x| x.spelled().split_once('.'));
        let records = wholes.records.iter().map(|(slot, _)| slot);
        let row = label.row(slot);
        let shown = named.and_then(|x| self.variable(x));
        let skeleton = m::Skeleton {
        let ty = (row.held.as_held().1).filter(|_| matches!(row.parts, Parts::Tuple(..)));
        let used = names_that_cover(el, st, &here.k, (case, ty), &patterns);
        let value = label.row(slot).held.as_held().0;
        let value = self.judge.st.head_in_a_share(value);
        let whole = match to_paste {
        match ty.map(|ty| view(self.judge.st, ty)) {
        mut by_names: Option<(usize, &mut usize, Option<Slot>)>,
        named: Option<MVar>,
        named: Option<MVar>,
        self.here.k.quote(self.judge.st, value)
        self.may_write(label, slot, k) == MayWrite::Nothing
        self.skeleton_naming(label, (true, false), None, None).0
        taken_apart.retain(|slot| matches!(label.row(*slot).parts, Parts::Con(..)));
        todo.truncate(todo.len() - whole.left_out);
        while let Some((slot, binder)) = todo.pop() {
        while let Some((slot, mut hidden)) = todo.pop() {
        while let Some(slot) = todo.pop() {
        wholes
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
        })
        })
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> (m::Skeleton, Vec<Option<Slot>>) {
    ) -> Vec<(m::SkeletonHolds, Vec<Option<Slot>>)> {
    ///
    ///
    ///
    /// (`Judge::name_for`, `Judge::fresh_dims`), with whatever the printer put after it to tell it apart. (A binder that its declaration does call `x` is taken for one too; then a proposal has a blank
    /// [`Reads::skeleton`], in which `named` keeps its name whatever that is: the clause's body is to name it. `to_paste`: it must read as a clause ([`Reads::written_whole`]).
    /// `by_names`: a constructor is proposed by the definitions marked `pattern` that share out its values. At the first place where those are several, by the one of this number, and how many
    /// `proposed`: the refusal proposes it as a clause to write, and shows no term beside it. Then a variable that nothing names is a blank, as an author would write it: `f zero j _`. Anywhere else it
    /// a slot that is written, and the constructor's slot, in such a record or in a column that is left out, whose pattern is written there
    /// Also returns the slot of each place.
    /// clause writes a constructor. If one would then be written nowhere, the label is written as it stands.
    /// how many of the first columns are not written at all: the implicit binders that an `elim` with no motive opens (12.2)
    /// it (`named`, as `p.1`), it is written whole; a private field is written as a blank. Each constructor in those, or in a column that is left out, goes to the slots that an equation has decided to its value and at which some
    /// keeps the name that the message's terms show it by, so that a reader can tell where `x'` stands.
    /// Of each field of a constructor, in order, its binder if it is implicit.
    /// The definitions marked `pattern` that share out what `slot`, of type `ty`, holds: each as a proposal writes it, with the slots of its arguments.
    /// The label as it stands, with a blank for each variable that nothing names.
    /// The label's slots in preorder, by a work list: a pattern nests as deep as its author likes.
    /// The match opens a record by itself where an index equation wants a component (4.7, 8.2). If no clause takes that record apart, and it takes no tuple pattern or the body names a projection of
    /// the records that are written whole, each with its name, and the private fields
    /// there are is written back; at a later such place by none. The third part is a slot that keeps a place of its own: no definition is proposed that would hide it.
    /// What `slot` holds, computed at its head.
    /// What a pattern may write at part `k` of `slot`.
    /// where it could have had that name.)
    /// Whether `y` is such a field.
    /// Whether a proposal writes a blank for `x`. The name by which `x` is shown is nobody's: no clause of the text writes it, and it is the word that the judge falls back on where the signature or the declaration has no name either
    /// Whether that part is a field that cannot be named here.
    /// Whether what `slot` holds is of a record type at which no tuple pattern stands (8.1).
    fn held_at(&mut self, label: &Label<K>, slot: Slot) -> TmId {
    fn is_made_up(&self, x: MVar, name: &NamedItem, dimension: bool) -> bool {
    fn is_named_in_the_text(&self, x: MVar) -> bool {
    fn is_private(&mut self, label: &Label<K>, slot: Slot, k: usize) -> bool {
    fn may_write(&mut self, label: &Label<K>, slot: Slot, k: usize) -> MayWrite {
    fn names_for(
    fn takes_no_tuple(&mut self, label: &Label<K>, slot: Slot) -> bool {
    fn written_whole(&mut self, label: &Label<K>, named: Option<MVar>) -> Wholes {
    left_out: usize,
    moves: Vec<(Slot, Slot)>,
    pub(super) fn implicit_binders(&self, c: ConRef) -> Vec<Option<ImplicitBinder>> {
    pub(super) fn is_a_private_field(&mut self, label: &Label<K>, y: MVar) -> bool {
    pub(super) fn skeleton(&mut self, label: &Label<K>, proposed: bool) -> m::Skeleton {
    pub(super) fn skeleton_naming(
    pub(super) fn skeleton_with_blanks(&mut self, label: &Label<K>) -> m::Skeleton {
    records: Vec<(Slot, Option<NamedItem>)>,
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The label as a clause's left-hand side (18.2's `Skeleton`).
/// What a clause to paste does not take apart, though the match has ([`Reads::written_whole`]).
const MOST_NAMES: usize = 128;
impl<'v> Reads<'_, '_, '_, '_, 'v> {
struct Wholes {
use antt_matches::sem::MayWrite;
use antt_terms::syntax::TmId;
use crate::ast::ImplicitBinder;
use crate::elab::shows::written_out::{Holds, names_that_cover};
use crate::elab::shows::{View, view};
use super::*;
}
}
