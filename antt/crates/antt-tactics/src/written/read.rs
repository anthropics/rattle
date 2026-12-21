// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a value as a term in one of the forms: its head is computed as far as the form asks, and then its parts are written, each at its type.
//! Which bounded readings succeed turns on the steps charged here: beside what computing costs, one for each value that is new.

use super::{How, Written, bare};
use crate::tc::Tc;
use antt_values::cube::INDICES;
use antt_values::{
    Binder, Cx, DataId, FIELDS, Held, Kind, Machine, Name, Node, Ren, Run, Tag, Tm, Val, View,
};
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Form {
    As(How),
    /// [`Tc::evaluated`]
    Evaluated,
    /// the same, with every call unfolded
    Whole,
}

/// What a reading depends on: the value, its type if it is an introduction, the form and the place. How a blank is written depends on the values
/// of the context (`env`); for anything else the depth and the symbols that hold are enough.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Key {
    v: Val,
    ty: Val,
    env: Val,
    depth: u32,
    held: Held,
    form: Form,
}

/// Its reading may turn on its type.
fn wants_a_type(m: &Machine, v: Val) -> bool {
    use Kind::{Box, ExtLam, InS, VIn};
    matches!(v.tag(), Tag::Lam | Tag::Rec | Tag::Con)
        || matches!(m.kind_of(v), Some(ExtLam | InS | VIn | Box))
}

pub(super) struct Reader<'r, 'a, 'h> {
    tc: &'r mut Tc<'a, 'h>,
    /// where readings are kept; if none, in `tc.normals`
    own: Option<&'r mut Written>,
    /// of a bounded reading: the count of steps past which it gives up
    until: Option<u64>,
    /// the renaming for what is left to the machine's read-back
    by: Ren,
}

impl<'r, 'a, 'h> Reader<'r, 'a, 'h> {
    /// None if some part has no reading, or if `until` has passed.
    pub fn read(
        tc: &'r mut Tc<'a, 'h>,
        (own, until): (Option<&'r mut Written>, Option<u64>),
        cx: Cx,
        (v, ty): (Val, Val),
        form: Form,
    ) -> Option<Tm> {
        let by = Ren {
            calls: !matches!(form, Form::As(How::Letter | How::Ordered | How::Computed)),
            ..Ren::own(bare(cx))
        };
        let (moves, mut it) = (tc.m.moves(), Reader { tc, own, until, by });
        if std::mem::replace(&mut it.kept().moves, moves) != moves {
            it.kept().terms.clear();
        }
        it.term(cx.depth, v, ty, form)
    }

    fn kept(&mut self) -> &mut Written {
        self.own.as_deref_mut().unwrap_or(&mut self.tc.normals)
    }

    /// For a type, or a value that tells its own.
    fn untyped(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        self.term(d, v, Val::NONE, form)
    }

    /// `v` under `d` variables, those of the context and those that the reading has bound.
    fn term(&mut self, d: u32, v: Val, ty: Val, form: Form) -> Option<Tm> {
        self.tc.m.meter.probe();
        if let Form::As(How::From(level)) = form
            && let v = self.tc.fold(v)
            && v.tag() != Tag::Lam
            && !self.may_name(v, level)
        {
            return match level {
                0 => self.term(d, v, ty, Form::As(How::Folded)),
                _ => Some(self.tc.mk(Node::Star)),
            };
        }
        let v = self.head(v, form);
        if self.tc.m.kind_of(v).is_none_or(|it| it == Kind::Var) {
            return self.as_it_stands(d, v, Val::NONE);
        }
        let ty = match wants_a_type(self.tc.m, v) {
            true => self.tc.m.force(ty),
            false => Val::NONE,
        };
        let key = Key {
            v,
            ty,
            env: if v.meta() || ty.meta() {
                self.by.env
            } else {
                Val::NONE
            },
            depth: d,
            held: self.by.home.held(),
            form,
        };
        if let Some(&known) = self.kept().terms.get(&key) {
            return Some(known);
        }
        self.tc.m.deeper();
        if self.until.is_some() {
            self.tc.spend(1);
        }
        self.in_time()?;
        self.tc.m.meter.enters();
        let t = self.anew(d, v, ty, form);
        self.tc.m.meter.leaves();
        if let (Some(t), Some(())) = (t, self.in_time()) {
            self.kept().terms.insert(key, t);
            self.tc.m.holds_beside(2 * size_of::<(Key, Tm)>());
        }
        t
    }

    fn in_time(&self) -> Option<()> {
        (self.until.is_none_or(|it| self.tc.steps() <= it)).then_some(())
    }

    fn may_name(&mut self, v: Val, level: u32) -> bool {
        let own = self.own.as_deref_mut();
        own.is_none_or(|it| it.may_name(self.tc, v, level))
    }

    fn head(&mut self, v: Val, form: Form) -> Val {
        match form {
            Form::As(How::Folded | How::Letter | How::Ordered) => self.tc.fold(v),
            Form::As(How::Computed) => self.functions_unfolded(v),
            Form::Evaluated => self.tc.fold_calls(v),
            Form::As(How::From(_)) | Form::Whole => {
                let v = self.tc.fold(v);
                self.tc.m.force(v)
            }
        }
    }

    /// The head of `How::Computed`.
    fn functions_unfolded(&mut self, v: Val) -> Val {
        let tc = &mut *self.tc;
        let (mut v, mut unfolded) = (tc.fold(v), false);
        while let Some(d) = tc.called(v) {
            let ty = tc.m.type_text(d);
            v = match tc.m.node(ty) {
                Node::Pi(..) => tc.unfolding(v),
                _ if unfolded && tc.m.is_eliminated(v) => {
                    let whole = tc.m.force(v);
                    return if whole.neutral() { v } else { whole };
                }
                _ => break,
            };
            tc.m.tick();
            unfolded = true;
        }
        v
    }

    /// By the machine's read-back.
    fn as_it_stands(&mut self, d: u32, v: Val, ty: Val) -> Option<Tm> {
        self.tc.m.read_at(&self.by, v, ty, d).ok()
    }

    /// Each of `all`, at the type that `ty` gives for its number.
    fn each(
        &mut self,
        d: u32,
        all: Run<'h>,
        ty: &dyn Fn(&mut Machine<'h>, usize) -> Val,
        form: Form,
    ) -> Option<Vec<Tm>> {
        let one = |(k, x)| {
            let mut x = self.tc.fold(x);
            if form == Form::Whole {
                x = self.tc.m.force(x);
            }
            let m = &mut *self.tc.m;
            let ty = if wants_a_type(m, x) {
                ty(m, k)
            } else {
                Val::NONE
            };
            self.term(d, x, ty, form)
        };
        all.iter().enumerate().map(one).collect()
    }

    /// `v` is an application, or a constant at arguments.
    fn applied(&mut self, d: u32, v: Val, head: Tm, args: Run<'h>, form: Form) -> Option<Tm> {
        let at = |m: &mut Machine<'h>, k| {
            let ty = m.function(v).0;
            m.along(ty, args.to(k), true)
        };
        let args = self.each(d, args, &at, form)?;
        Some(self.tc.app(head, &args))
    }

    /// A constant at its arguments, which follow the first `front` parts of `v`.
    fn constant(&mut self, d: u32, v: Val, front: usize, form: Form) -> Option<Tm> {
        let (head, args) = (self.tc.m.constant_node(v), self.tc.m.parts(v).from(front));
        self.applied(d, v, head, args, form)
    }

    /// An eliminator at all its arguments: parameters, motives and cases, then indices and what it eliminates.
    fn eliminated(&mut self, d: u32, v: Val, form: Form) -> Option<Tm> {
        let m = &mut *self.tc.m;
        let View::Elim(sort, on, cases, indices) = m.view(v) else {
            unreachable!("an eliminator")
        };
