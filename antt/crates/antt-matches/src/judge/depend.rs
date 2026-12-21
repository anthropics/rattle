// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a step leaves out (6.3). All of 6.3 is here; and the two judgments on a side of an equation at a record type (2.3e).
//!
//! Some steps leave movable entries after w out of Ξ, and then out of ρ_w as well. Three things are
//! left out: **the equation's block**, **a node's own copies Σ°** and **what the other side hangs on, D**.
//! [`left_out`] says which entries the first two are at a step; [`types_live_before`] is the premise on all
//! three; [`lives_before_but_for`] is the premise on the other side where Σ° is left out; [`hung_on`] reads D
//! (2.3c), where the premise on the other side has said no.
//!
//! At a record type nothing more is left out. There [`shut`] says that a side can become no variable at any instance, and
//! [`hangs_past`] that the other side's no holds at every instance: on those two yeses an equation is taken apart (7.2b; 7.5
//! and 7.6 at a record type).
//!
//! This module is a child of [`crate::judge`], and so the one place outside it that can make a
//! [`LivesBefore`]: "lives before w but for Σ°" is a yes of that kind, and 7.5's and 7.6's steps take
//! it as they take 6.2's. It is seen from outside as `crate::depend`.

use std::ops::ControlFlow;

use super::{
    AllStay, Elements, Firm, Hanging, HangsPast, Head, Key, LivesBefore, NoEta, NotBefore, Shut,
    firm, holds, holds_before, lives_before, neutral_of_a_part, one_element, type_head_or_none,
    value_head, value_head_for_hanging, variable_for_hanging, whole_from,
};
use crate::sem::{
    Ask, Asked, At, Bound, Dom, Field, Hint, Lv, Premise, SegEntry, Segment, Sem, Side, SortOf,
    Subject, Tele, TypeHead, Typed, Types, V, Var,
};
use crate::state::{Entry, Equation, NodeId, State, TargetStep};
use crate::stop::Stop;

/// What a solution of w leaves out of Ξ and of ρ_w, in Δ's order. Only what stands after w is in
/// question: what stands before it is left alone by position.
///
/// - **The equation's block** (3.7) is left out by Binder **where w is on the scrutinee's side**: the
///   other side is then the target's, which is what names the constructor's fields, and a field on the
///   target's side is never a candidate. (Field's w is on the target's side.)
/// - **Σ°**, the own copies of `node`: the caller names the node (a) at Field, in the
///   node's own case; (b) at Binder, at an equation that a `rec` node has put, or a part of one, where
///   w is that node's index variable, or a component of it.
pub fn left_out<T: Types>(
    st: &State<T>,
    equation: &Equation<T>,
    side: Side,
    w: T::Var,
    node: Option<NodeId>,
) -> Vec<T::Var> {
    let mut left = match side {
        Side::Scrutinee => st.block(equation, Some(w)),
        Side::Target => Vec::new(),
    };
    if let Some(node) = node {
        left.extend(st.copies_of(node));
    }
    let at_w = st.position(w);
    left.retain(|x| st.position(*x) > at_w);
    left.sort_by_key(|x| st.position(*x));
    left
}

/// 6.3's premise, asked before the step's own premises on T and on the other side: for each entry
/// that is left out, in order, its type lives before w, with ρ leaving out the earlier ones of them.
/// With it ρ_w is well typed. The no names the entry.
pub fn types_live_before<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    w: Var<S>,
    q: Var<S>,
    left: &[Var<S>],
    by: Asked,
) -> Ask<Result<Vec<LivesBefore<S::T>>, (Var<S>, NotBefore<S::T>)>> {
    let mut yeses = Vec::new();
    for (k, x) in left.iter().enumerate() {
        let from = st.copy_from(w, Some(q), &left[..k]);
        let entry = st.variable(*x).expect("what is left out is a variable");
        match super::ask(s, Subject::Type(entry.bound.ty), w, by, &from)? {
            Ok(yes) => yeses.push(yes),
            Err(no) => return Ok(Err((*x, no))),
        }
    }
    Ok(Ok(yeses))
}

/// *t lives before w but for Σ°* (6.3): t, read down through records and head constructors as 11.5
/// reads an index, has leaves each of which lives before w under the copy that takes, beside what
/// 6.1 takes, every entry of Σ°, wherever it stands; or IS a copy of Σ°, or a projection path on one.
///
/// `from` is what ρ_w copies, with Σ° left out of it; `copies` is all of Σ° that is live, also what
/// stands before w. The wider copy must be made in Δ's order, so the state is asked for it. `at` is
/// the text on whose account a declaration is read (11.5, 3: "no path constructor").
///
/// The yes is a [`LivesBefore`] of the whole t, before w, from `from` (Σ° is not in section 17's C:
/// it is left out, 17.1). The no is the [`NotBefore`] of the leaf that failed.
///
/// `t ≡ t[ρ_w]` alone, with Σ° left out of ρ_w, would admit a neutral over a copy, which a
/// substitution can turn into the copy itself (6.3).
pub fn lives_before_but_for<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Typed<V<S>>,
    w: Var<S>,
    by: Asked,
    from: &Segment<S::T>,
    copies: &[Var<S>],
    at: At<S>,
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
    let mut keys: Vec<Var<S>> = from
        .entries
        .iter()
        .map(|entry| match entry {
            SegEntry::Variable(b) => b.var,
            SegEntry::Cube(dims) => dims[0].0,
        })
        .collect();
    keys.extend(copies);
    // The wider copy is a whole final segment of Δ: everything from the first of those entries on, including what
    // stays and any entry that stands between a copy of Σ° and w. Such an entry can be typed over the copy, so a
    // copy that skipped it would not be a well-typed substitution; a copy of a final segment always is one (6.1).
    let first = st
        .delta
        .iter()
        .position(|entry| keys.contains(&entry.key()))
        .expect("w is live (3.4)");
    let mut leaves = ButForTheCopies {
        w,
        by,
        wider: whole_from(st, st.delta[first].key()),
        copies,
    };
    Ok(match read_down(s, &mut leaves, t, at)? {
        Some(no) => Err(no),
        None => Ok(LivesBefore {
            subject: Subject::Value(t),
            before: w,
            from: from.clone(),
        }),
    })
}

/// 6.3's leaves: one that lives before w under the wider copy, or IS a copy of Σ°.
struct ButForTheCopies<'a, S: Sem> {
    w: Var<S>,
    by: Asked,
    /// All of Δ from the first entry on that ρ_w copies or that is of Σ°.
    wider: AllStay<S::T>,
    copies: &'a [Var<S>],
}

impl<S: Sem> Leaves<S> for ButForTheCopies<'_, S> {
    type No = NotBefore<S::T>;
    type Stopped = Stop;

    /// A stop goes up as it came: the step that asked settles it.
    fn asked<R>(&self, _: &mut S, answer: Ask<R>, _: Premise, _: Typed<V<S>>) -> Ask<R> {
        answer
    }

    fn names_nothing(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<bool> {
        Ok(holds_before(s, t, self.w, &self.wider)?.is_some())
    }

    fn may_name(&mut self, x: Var<S>) -> bool {
        self.copies.contains(&x)
    }

    /// Step 1's question, which the walk has just asked of this same leaf and had answered no, asked again
    /// through [`lives_before`], whose no carries the refusal's words (19.4). It is one question, so the answer
    /// is the same; were it a yes, the leaf would live before w, as at step 1.
    fn no(&mut self, s: &mut S, leaf: Typed<V<S>>) -> Ask<Option<NotBefore<S::T>>> {
        Ok(lives_before(s, leaf, self.w, self.by, &self.wider)?.err())
    }
}

// ---------------------------------------------------------------------------------------------
// 6.3's third left-out: what the other side hangs on (2.3c, 2.3d)
// ---------------------------------------------------------------------------------------------

/// **D, what the other side hangs on** (6.3): the least set of entries of Ξ₁ that holds R(a : T) ∩ Ξ₁ and, with each member
/// x, R(the type of x) ∩ Ξ₁, in Δ's order. Ξ₁ is the movable variables between w and the equation in hand q, less `left`,
/// which the step leaves out already. R(t : A), **the entries on which t hangs at every instance,** is 2.3c's reading.
///
/// It is asked where the step's premise on the other side has said no under `under`, the step's own copy, and the step
/// leaves no Σ° out (7.5; 7.6, 4). T comes out of the token of 2.3d: it has no η at any instance. Empty: a's head form is
/// not as 2.3d asks, or the reading finds nothing; then the premise's no stands.
///
/// **Every member is a yes that conversion and σ keep** (2.9: Lemma H's induction, over head forms that are kept). That an
/// entry is NOT a member is kept by neither, and fires nothing: what is not in D is copied, so the step's premise on the
/// other side, asked again with D left out, refuses.
pub fn hung_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    a: V<S>,
    at: &NoEta<S::T>,
    w: Var<S>,
    q: Var<S>,
    left: &[Var<S>],
    under: &AllStay<S::T>,
) -> Ask<Vec<Var<S>>> {
    let a = Typed {
        value: a,
        ty: at.ty(),
    };
    if !is_never_a_variable(s, a, at)? {
        return Ok(Vec::new());
    }
    let mut reading = Reading {
        st,
        w,
        q: Some(q),
        left,
        in_question: between(st, w, q, left),
        found: Vec::new(),
        of_delta: under.from().clone(),
        joined: Vec::new(),
        any_will_do: false,
    };
    reading.read(s, a)?;
    let mut found = reading.found;
    found.sort_by_key(|x| st.position(*x));
    Ok(found)
}

/// The entries of `among` on which `t` hangs (2.3c), with those on which their types hang, in the order in which they are found (11.9.3, 3 (c)).
/// `left`: the parameter columns so far.
pub fn those_it_hangs_on<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    t: Subject<V<S>>,
    among: Vec<Var<S>>,
    left: &[Var<S>],
) -> Ask<Vec<Var<S>>> {
    let mut reading = Reading {
        st,
        w: st.delta[0].key(),
        q: None,
        left,
        in_question: among,
        found: Vec::new(),
        of_delta: Segment::empty(),
        joined: Vec::new(),
        any_will_do: false,
    };
    reading.of_delta = reading.all_but(left);
    match t {
        Subject::Type(ty) => reading.read_a_type(s, ty)?,
        Subject::Value(t) => reading.read(s, t)?,
    }
    Ok(reading.found)
}

/// The variables of `among` that `v` spells, with those that their types spell. It turns on a spelling, so no rule reads it: it is for [`crate::state::Label::plain_order`] alone.
pub fn spelled_among<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    v: V<S>,
    mut among: Vec<Var<S>>,
) -> Vec<Var<S>> {
    let (mut found, mut todo) = (Vec::new(), vec![v]);
    while let Some(v) = todo.pop() {
        let mut names = |these: &[Var<S>]| !s.surely_free_of(v, &st.segment(these), Key(()));
        if among.is_empty() || !names(&among) {
            continue;
        }
        let named: Vec<Var<S>> = among.extract_if(.., |x| names(&[*x])).collect();
        todo.extend(named.iter().filter_map(|x| Some(st.variable(*x)?.bound.ty)));
        found.extend(named);
    }
    found
}

/// Ξ₁ (6.3): the movable variables between w and the equation in hand q, less `left`, which the step leaves out already.
fn between<T: Types>(st: &State<T>, w: T::Var, q: T::Var, left: &[T::Var]) -> Vec<T::Var> {
    let (Some(at_w), Some(at_q)) = (st.position(w), st.position(q)) else {
        unreachable!("w and q are live (3.4)")
    };
    (st.movable_after(at_w, left).into_iter())
        .filter(|x| st.position(*x).is_some_and(|at_x| at_x < at_q) && st.variable(*x).is_some())
        .collect()
}

/// 2.3d's Lemma V: T has no η, so a answers `var` or `comp` only if it is a neutral whose spine is empty, or projections
/// alone. If a's head form is `con`, a type former, or `ne x s̄` with something in s̄ other than projections, a answers
/// neither at any σ. That is the reason that 6.3 asks of every left-out: a never IS an entry of D.
fn is_never_a_variable<S: Sem>(s: &mut S, a: Typed<V<S>>, at: &NoEta<S::T>) -> Ask<bool> {
    if at.universe && !matches!(type_head_or_none(s, a.value)?.0, TypeHead::Stuck) {
        return Ok(true);
    }
    Ok(match value_head_for_hanging(s, a.value, &at.firm())? {
        Hanging::Con(_) => true,
        Hanging::Neutral(neutral) => !neutral.projections_only,
        Hanging::Is(_) | Hanging::Other => false,
    })
}

/// 2.3c's reading, as it goes.
struct Reading<'a, S: Sem> {
    st: &'a State<S::T>,
    w: Var<S>,
    /// The equation in hand; with none, all of Δ is copied but what is left out.
    q: Option<Var<S>>,
    /// What the step leaves out already.
    left: &'a [Var<S>],
    /// Ξ₁.
    in_question: Vec<Var<S>>,
    /// The members of D so far, in the order in which they were found.
    found: Vec<Var<S>>,
    /// Of Δ, what row 1's copy takes: the step's copy, less what has been found ([`Reading::narrow`]).
    of_delta: Segment<S::T>,
    /// The reading's own fresh binders that row 1's copy takes as well, while their scopes last ([`Reading::beneath`]).
    joined: Vec<Bound<S::T>>,
    /// The reading is asked only WHETHER it finds an entry ([`hangs_past`]): it ends at its first find, with no closure over
    /// that entry's type, and so its copy never shrinks.
    any_will_do: bool,
}

impl<S: Sem> Reading<'_, S> {
    /// What row 1's copy takes.
    fn copied(&self) -> Segment<S::T> {
        let mut from = self.of_delta.clone();
        let joined = self.joined.iter().copied().map(SegEntry::Variable);
        from.entries.extend(joined);
        from
    }

    /// The step's copy, with `left` left out.
    fn all_but(&self, left: &[Var<S>]) -> Segment<S::T> {
        if self.q.is_some() {
            return self.st.copy_from(self.w, self.q, left);
        }
        let keys = self.st.delta.iter().map(Entry::key);
        let rest: Vec<Var<S>> = keys.filter(|x| !left.contains(x)).collect();
        self.st.segment(&rest)
    }

    /// R(t : A), read top down by head forms (2.3c). Each part that is read asks judgments, which spend the task's steps
    /// (18.5): there is no bound of its own, and no silent stop.
    fn read(&mut self, s: &mut S, t: Typed<V<S>>) -> Ask<()> {
        // It goes as deep as a value does.
        s.probe_stack();
        if self.any_will_do && !self.found.is_empty() {
            return Ok(());
        }
        // Row 1, asked as a guard asks: t lives before w under the copy. It only ever STOPS the reading, and changes no
        // answer: by Lemma H a part that hangs on an entry that the copy takes cannot say yes, so nothing that is still in
        // question is lost below a yes; and a no refuses nothing: the reading goes on.
        if holds(s, Subject::Value(t), self.w, &self.copied())?.is_some() {
            return Ok(());
        }
        // Row 2: A is not firm: the part may stop counting at σ.
        let Some((firm, ty_head)) = firm(s, t.ty)? else {
            return Ok(());
        };
        match ty_head {
            // A ⇓ record: row 3 first: if t IS y, or a component of y, that is all; else each field at its type. (Row 3 must
            // come first for the cost's sake alone: the fields of y would each find y again, through the whole tree of a nested
            // record's fields, for as long as the copy cannot shrink.)
            TypeHead::Record { fields, tele, .. } => {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                    return self.find(s, y);
                }
                let mut earlier = Vec::new();
                for f in fields {
                    let value = s.project(t.value, f)?;
                    let ty = s.tele_type(&tele, &earlier)?;
                    self.read(s, Typed { value, ty })?;
                    earlier.push(value);
                }
                Ok(())
            }
            // A ⇓ Π from a Kan type, which "firm" has asked: row 3; else t x at C[x], x fresh.
            TypeHead::Pi {
                dom: Dom::Term(dom),
                cod,
            } => {
                if let Some(y) = variable_for_hanging(s, t.value, &firm)? {
                    return self.find(s, y);
                }
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                    let value = s.apply(t.value, x)?;
                    let ty = s.inst(cod, x)?;
                    reading.read(s, Typed { value, ty })
                })
            }
            // A ⇓ Type ℓ, and t has a head form. (A type that has one IS no variable, so row 3 does not come first.)
            TypeHead::Universe => match type_head_or_none(s, t.value)?.0 {
                TypeHead::Stuck => self.read_by_its_head(s, t.value, &firm),
                former => self.read_a_former(s, former),
            },
            _ => self.read_by_its_head(s, t.value, &firm),
        }
    }

    /// Rows 3 and 10 to 13: at a type with no η, by t's own head form.
    fn read_by_its_head(&mut self, s: &mut S, t: V<S>, at: &Firm<S::T>) -> Ask<()> {
        match value_head_for_hanging(s, t, at)? {
            // var y, comp y π: y.
            Hanging::Is(y) => self.find(s, y),
            // con c ā: each field at its type.
            Hanging::Con(fields) => self.read_all(s, fields),
            // ne x s̄: x, if it is a variable; then what conversion compares along the spine.
            Hanging::Neutral(neutral) => {
                if let Some(x) = neutral.at_the_head {
                    self.find(s, x)?;
                }
                self.read_all(s, neutral.along_the_spine)
            }
            // σ can change it: the reading stops.
            Hanging::Other => Ok(()),
        }
    }

    fn read_all(&mut self, s: &mut S, parts: Vec<Typed<V<S>>>) -> Ask<()> {
        for part in parts {
            self.read(s, part)?;
        }
        Ok(())
    }

    /// Rows 6 to 9: a type that has a head form, read as a value of a universe.
    fn read_a_former(&mut self, s: &mut S, former: TypeHead<S::T>) -> Ask<()> {
        match former {
            // data X ps ē: ps and ē, at the declared types.
            TypeHead::Data { ps, indices, .. } => {
                self.read_all(s, ps)?;
                self.read_all(s, indices)
            }
            // a declared record type: its parameters.
            TypeHead::Record {
                declared: Some((_, ps)),
                ..
            } => self.read_all(s, ps),
            // Π (x : B). C: B, then C under a fresh x.
            TypeHead::Pi {
                dom: Dom::Term(dom),
                cod,
            } => {
                self.read_a_type(s, dom)?;
                self.beneath(s, dom, Hint::Binder(cod), |reading, s, x| {
                    let cod = s.inst(cod, x)?;
                    reading.read_a_type(s, cod)
                })
            }
            // a × type: each field's type, under fresh variables for the earlier fields.
            TypeHead::Record { tele, .. } => self.read_the_fields(s, &tele, Vec::new()),
            // Another former: the reading stops.
            _ => Ok(()),
        }
    }

    fn read_the_fields(&mut self, s: &mut S, tele: &Tele<S::T>, mut earlier: Vec<V<S>>) -> Ask<()> {
        // It goes as deep as the type has fields.
        s.probe_stack();
        if earlier.len() == tele.len {
            return Ok(());
        }
        let ty = s.tele_type(tele, &earlier)?;
        self.read_a_type(s, ty)?;
        self.beneath(s, ty, Hint::Nothing, |reading, s, x| {
            earlier.push(x);
            reading.read_the_fields(s, tele, earlier)
        })
    }

    /// A Kan type, read as a value of its universe. At a pretype the reading stops.
    fn read_a_type(&mut self, s: &mut S, ty: V<S>) -> Ask<()> {
        match s.sort(ty)? {
            SortOf::Kan(level) => self.read_at_level(s, ty, level),
