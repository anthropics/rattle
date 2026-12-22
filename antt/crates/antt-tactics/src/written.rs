

















                let all = (kids.iter()).fold(u64::from(own), |n, &it| n.saturating_add(it));
                let own = (tc.m.terms.def(t)).is_some_and(|it| tc.m.unfolds(it.0, held));
                tc.m.holds_beside(2 * size_of::<(Tm, Held, u64)>());
                tc.normals.calls.insert((t, held), all);
            && !self.m.unfolds(d, lv.held())
            && let (Kind::Call, View::Call(d, lv, _)) = (self.m.kind(head), self.m.view(head))
            && let head = self.head_of(v)
            ..Ren::own(bare(cx))
            ..without_lets(self, self.cx)
            env: Val::NONE,
            if whole { Form::Whole } else { Form::Evaluated },
            let next = self.m.step(v);
            None => Ok(self.m.eval_in(cx.env, t)),
            return None;
            return Ok(ty);
            root,
            self,
            self.normals = Written::default();
            self.steps(),
            Some(open) => Err(open),
            stamp: self.m.stamp(),
            stamp: tc.m.stamp(),
            through,
            v = self.fold(next);
            way: Way::Normal,
            |tc, t, kids| {
            |tc, t| tc.normals.calls.get(&(t, held)).copied(),
            },
        &mut self,
        (self.if_any(tc, cx, (v, ty), how)).unwrap_or_else(|| tc.m.quote_at(cx, v, ty))
        (self.looks).row_of(Kernel::Con(antt_tree::ids::Con { data, con }))
        (whole || self.calls_in(t, cx.held()) <= steps).then(|| self.unnamed(t))
        )
        );
        _ => Ren {
        cx: Cx,
        if !self.is_open(cx, ty) {
        let (began, form) = (
        let (data, con) = (self.m.outer_id(it.data.0).1, it.at);
        let by = Ren {
        let form = if whole { Form::Whole } else { Form::Evaluated };
        let holders = Vec::from_iter(through.iter().filter_map(|&d| self.holder(d)));
        let it = self.m.con_ref(c);
        let mut v = self.fold(v);
        let read = |tc: &mut Self| Reader::read(tc, (None, Some(until)), cx, it, form);
        let root = (self.m.terms, t);
        let Some(read) = self.within(steps.saturating_mul(2), read) else {
        let t = read?;
        let t = Reader::read(self, (None, None), cx, (v, ty), form)?;
        let t = Written::default().of(self, cx, (ty, Val::NONE), How::Folded);
        let until = began.saturating_add(steps);
        match self.m.first_in_term(t) {
        order::upward(
        Reader::read(self, (None, None), cx, (v, ty), Form::Evaluated)
        Reader::read(tc, (Some(self), None), cx, it, Form::As(how))
        self.m.read_at(&by, v, ty, self.cx.depth).ok()
        Some(self.unnamed(t))
        through.extend(holders);
        ty: Val,
        use antt_values::value::{ATOMS, atom_bit};
        v
        v.flags() & ATOMS >= atom_bit(level) || tc.m.reach(v, &mut self.reach) > level
        Val::NONE => Ren::own(cx),
        while v.waits()
        {
        }
        }
        }
        },
        };
        };
    ) -> Result<Val, Result<antt_values::BlankId, u32>> {
    /// [`Tc::evaluated`] without the names of binders; `whole` unfolds every call as well. Callers use the term as a key: equal readings are one node.
    /// `Folded` with every eliminator written as one. By this form `simp` tells whether a step changed its term.
    /// `Letter` with the cases computed too: what [`Written::order`] compares.
    /// `Machine::moves` when `terms` was last used: the readings are dropped once a blank is solved
    /// `normal` under a bound. Each value that is new to the reading costs a step more than there. The reading gives up at the first new value past `steps`,
    /// `Ordered` with functions unfolded, that is, definitions whose type is written as a Π. Any other definition stays, unless an unfolding has put it
    /// `ty` without open blanks and levels: itself, or else the value of its `How::Folded` form, where computing may have dropped them.
    /// `v` as a term of `cx`. `ty` is its type; `NONE` will do for a type and for a value that tells its own.
    /// `v` computed further than `How::Folded` does: each head by [`Tc::fold_calls`], and also inside the cases of an eliminator, the line of a coercion
    /// `v`, a value of `self.cx`, as a message shows it: computed by `Way::Normal`, with `let`s written out. Only the definitions in `through` unfold,
    /// and for a sealed one the definition that holds its body.
    /// and keeps the parts that it finished in time; at twice as many it is broken off, and `normals` is emptied.
    /// and the term that a Kan operation moves. None if some part has no reading. `normals` keeps the readings.
    /// As `of`, but none if some part has no reading.
    /// As `Tc::fold`, but it goes on past a waiting call of a definition that does not unfold under the symbols which the call itself holds.
    /// computed, calls included. The other parts are not looked at: `Node::Star` stands for them, or at level 0 their `Folded` form.
    /// For proofs, goals and messages: calls are not unfolded, nor are the cases of a stuck eliminator computed.
    /// How many references in `t`, as a tree, are to definitions that unfold where these symbols hold.
    /// If some part has no reading in this form, the whole is quoted as it stands.
    /// Shows which variables from this level on a value needs once it has computed. Each λ, and each part that may name such a variable, has its head
    /// So it ends at a call that unfolds there, at a native operation, or at no call.
    /// The error is the first one that is left.
    /// The session's row for a constructor, if it has one.
    /// Under `Ren::calls` such an eliminator can come out under the name of the function whose body holds it.
    /// under an eliminator and the whole computes to something that is not neutral. `simp` orders by it in the rounds that see fired calls.
    /// Whether a variable from `level` on, of a term, a dimension or a face, may occur in `v` as it stands. Nothing is computed, so `true` may say too much.
    /// Without `whole` there is also no term if, as a tree, it holds more than `steps` calls that unfold in `cx`.
    alike: Map<(Tm, Tm), bool>,
    calls: Map<(Tm, Held), u64>,
    Computed,
    cx
    cx.lets = Val::NONE;
    fn calls_in(&mut self, t: Tm, held: Held) -> u64 {
    Folded,
    From(u32),
    Letter,
    match cx.lets {
    moves: u32,
    names: Map<Tm, Rc<str>>,
    Ordered,
    pub fn computed(&mut self, v: Val, ty: Val, mut through: Vec<DefId>) -> Option<Tm> {
    pub fn determined(
    pub fn evaluated(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Tm> {
    pub fn fold_calls(&mut self, v: Val) -> Val {
    pub fn if_any(&mut self, tc: &mut Tc, cx: Cx, it: (Val, Val), how: How) -> Option<Tm> {
    pub fn item_of(&self, c: ConId) -> Option<antt_tree::Item> {
    pub fn may_name(&mut self, tc: &mut Tc, v: Val, level: u32) -> bool {
    pub fn normal(&mut self, cx: Cx, v: Val, ty: Val, whole: bool) -> Option<Tm> {
    pub fn normal_within(&mut self, steps: u64, cx: Cx, it: (Val, Val), whole: bool) -> Option<Tm> {
    pub fn of(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Val, Val), how: How) -> Tm {
    reach: Reach,
    sizes: Map<Tm, u64>,
    terms: Map<Key, Tm>,
    unnamed: Map<Tm, Tm>,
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
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Values written as terms, in the forms that the tactics ask for (`read`); terms compared, measured and ordered (`order`);
//! what is still open in a value (`open`).
/// `cx` with its `let`s forgotten, so that no value is written as the variable of a `let`.
/// a path type with a face that is not one clause, a binder of a proof, and the other forms of the cube.
/// also under binders, and reads an introduction at the type of its place. What a form does not enter is left to the machine's read-back:
/// How far a value is computed before it is written. Every form computes β-redexes and projections of records and leaves out `let`s and ascriptions,
/// The renaming that names no `let` of `cx`, not even in the text of a closure.
/// What has been read, compared and measured so far, so that a shared part is paid for once.
fn bare(mut cx: Cx) -> Cx {
fn without_lets(tc: &mut Tc, cx: Cx) -> Ren {
impl Tc<'_, '_> {
impl Written {
mod open;
mod order;
mod read;
pub enum How {
pub struct Written {
pub use order::{parts, same_literal, same_node};
use antt_tree::rows::Kernel;
use antt_values::{ConId, Cx, DefId, Held, Kind, Map, Reach, Ren, Tm, Val, View, Way};
use crate::tc::Tc;
use read::{Form, Key, Reader};
use std::rc::Rc;
}
}
}
}
}
}
