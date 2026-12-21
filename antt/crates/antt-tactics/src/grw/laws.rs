// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The list of `grw`: what each entry states, and what it is by the shape of that.

use crate::added::*;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Is};
use crate::matcher::{Frame, Key, Spine, Var, Vars};
use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::finding::Kind as Refusal;
use antt_tree::syntax::TmId;
use antt_values::{Cx, DefId, Name, Val, View};

/// What tells one relation from another.
#[derive(Clone, Copy, PartialEq)]
pub enum Former {
    Declared([u32; 3]),
    Defined(DefId),
    Bound(u32),
    /// a field, of whatever record
    Field(Name),
}

/// A type that applies a relation to two sides.
#[derive(Clone)]
pub struct Stated {
    pub whole: Val,
    pub former: Former,
    /// of a field, what the record comes from, if that has a name
    pub head: Option<Former>,
    /// what carries the relation's levels, if it has any
    carrier: Option<Val>,
    /// what stands before the sides: the arguments, or the field itself
    before: Vec<Val>,
    pub sides: [Val; 2],
    /// the variable of a pattern whose field the relation is
    field_of: Option<Key>,
}

impl Stated {
    pub fn is_like(&self, other: &Stated) -> bool {
        (self.former, self.before.len()) == (other.former, other.before.len())
    }

    /// The relation as a function of its sides.
    pub fn relation(&self, tc: &mut Tc, cx: Cx) -> Option<Val> {
        let Former::Declared(_) = self.former else {
            let spine = tc.spine(self.whole)?;
            return Some(tc.cut(&spine, spine.frames.len() - 2));
        };
        let former = tc.m.constant_node(self.whole);
        let former = tc.m.eval_in(cx.env, former);
        Some(tc.m.apps(former, self.before.iter().copied()))
    }

    /// What stands before the sides of the two, pair by pair; levels as their universes.
    pub fn beside(&self, tc: &mut Tc, other: &Stated) -> Vec<(Val, Val)> {
        let levels = [self, other].map(|it| it.carrier.map(|it| tc.m.levels_at(it)));
        let [mine, its] = levels.map(|it| it.map_or(&[][..], |it| tc.m.terms.levels(it)));
        let universes = |(&p, &l)| (tc.m.universe_at(p), tc.m.universe_at(l));
        let args = self
            .before
            .iter()
            .copied()
            .zip(other.before.iter().copied());
        mine.iter().zip(its).map(universes).chain(args).collect()
    }
}

/// The relations in which a listed transitivity ends.
#[derive(Default)]
pub struct Relations(Vec<Former>);

fn is_a_where_call(tc: &mut Tc, v: Val) -> bool {
    let called = (v.waits() && !tc.locals.is_empty()).then(|| tc.called(v));
    let at = called
        .flatten()
        .and_then(|d| tc.locals.iter().position(|&it| it == d));
    at.is_some_and(|k| tc.local_rows[k].of.is_some())
}

/// The statement that a folded type is, as it stands.
fn stated(tc: &mut Tc, whole: Val) -> Option<Stated> {
    if let Some((carrier, args, [kind, item, sort])) = tc.constant(whole) {
        // (a data type or a record type)
        let n = args
            .len()
            .checked_sub(2)
            .filter(|_| kind == 0 || kind == 2)?;
        return Some(Stated {
            whole,
            former: Former::Declared([kind, item, sort]),
            head: None,
            carrier: Some(carrier),
            before: args.to(n).to_vec(),
            sides: [args.get(n), args.get(n + 1)],
            field_of: None,
        });
    }
    let spine = tc.spine(whole)?;
    let &[ref front @ .., Frame::App(left), Frame::App(right)] = &spine.frames[..] else {
        return None;
    };
    let own = tc.key_of(spine.head);
    let (named, carrier) = match tc.m.view(spine.head) {
        View::Call(d, ..) | View::Rigid(d, ..) => (Some(Former::Defined(d)), Some(spine.head)),
        View::Var(l) if own.is_none() => (Some(Former::Bound(l)), None),
        _ => (None, None),
    };
    let (former, head, carrier, before) =
        match front.iter().rfind(|it| !matches!(it, Frame::App(_))) {
            None => (
                named?,
                None,
                carrier,
                spine.arguments().take(front.len()).collect(),
            ),
            Some(&Frame::Proj(label)) => {
                let field = tc.cut(&spine, front.len());
                (Former::Field(label), named, None, vec![field])
            }
            Some(_) => return None,
        };
    Some(Stated {
        whole,
        former,
        head,
        carrier,
        before,
        sides: [left, right],
        field_of: own.filter(|_| matches!(front[..], [Frame::Proj(_), ..])),
    })
}

/// Folded, with the calls of `where` functions at its head opened.
fn as_written(tc: &mut Tc, ty: Val) -> Val {
    let mut v = tc.fold(ty);
    while is_a_where_call(tc, v) {
        v = tc.unfolding(v);
    }
    v
}

/// Goes through the unfoldings of a type until `each` has an answer.
fn unfoldings<T>(
    tc: &mut Tc,
    ty: Val,
    mut each: impl FnMut(Option<Stated>) -> Option<T>,
) -> Option<T> {
    let mut v = as_written(tc, ty);
    loop {
        if let found @ Some(_) = each(stated(tc, v)) {
            return found;
        }
        v.waits().then_some(())?;
        let next = tc.unfolding(v);
        v = as_written(tc, next);
    }
}

/// The name, the domain and the head form of a function type.
pub fn binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
    let (dom, pi) = tc.term_pi(ty)?;
    Some((tc.m.terms.binder(tc.m.text_in(pi)), dom, pi))
}

/// The same of a type that is written as one.
pub fn written_binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
    let ty = as_written(tc, ty);
    binder(tc, Some(ty).filter(|it| !it.waits())?)
}

/// The statements among the unfoldings of a type.
pub fn stages(tc: &mut Tc, ty: Val) -> Vec<Stated> {
    let mut all = Vec::new();
    unfoldings(tc, ty, |it| {
        all.extend(it);
        None::<()>
    });
    all
}

impl Relations {
    /// The type at the first unfolding that shows a listed relation; else as it is written.
    pub fn read(&self, tc: &mut Tc, ty: Val) -> Option<Stated> {
        let mut written = None;
        let listed = unfoldings(tc, ty, |it| match it {
            Some(it) if self.0.contains(&it.former) => Some(Some(it)),
            it if self.0.is_empty() => Some(it),
            it => {
                written.get_or_insert(it);
                None
            }
        });
        listed.or(written).flatten()
    }

    fn shows_in(&self, tc: &mut Tc, ty: Val) -> bool {
        let listed = |it: Option<Stated>| it.filter(|it| self.0.contains(&it.former));
        !self.0.is_empty() && unfoldings(tc, ty, listed).is_some()
    }
}

/// A premise whose sides are two arguments of its entry, under so many binders of its own.
#[derive(Clone, Copy)]
pub struct Link {
    pub premise: usize,
    pub ends: [usize; 2],
    pub under: u32,
}

impl Link {
    /// The end on this side, then the other.
    pub fn ends_from(&self, right: bool) -> [usize; 2] {
        [right, !right].map(|it| self.ends[usize::from(it)])
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Reflexivity,
    /// the arguments that are its sides, the one between them, and the premises on the left and on the right
    Transitivity {
        sides: [usize; 2],
        middle: usize,
        premises: [usize; 2],
    },
    Congruence,
    Rule,
}

/// An entry's type, with a variable for each argument.
pub struct Telescope {
    pub lemma: Lemma,
    pub function: Function,
    pub vars: Vec<Var>,
    pub names: Vec<Name>,
    /// of each argument, whether the text after it names it
    named: Vec<bool>,
    /// what is left of the type before each argument, and after the last
    rests: Vec<Val>,
    /// of each argument, whether nothing after it depends on it
    premise: Vec<bool>,
}

