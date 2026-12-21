// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values written as terms, in the forms that the tactics ask for (`read`); terms compared, measured and ordered (`order`);
//! what is still open in a value (`open`).

mod open;
mod order;
mod read;

use crate::tc::Tc;
use antt_tree::rows::Kernel;
use antt_values::{ConId, Cx, DefId, Held, Kind, Map, Reach, Ren, Tm, Val, View, Way};
pub use order::{parts, same_literal, same_node};
use read::{Form, Key, Reader};
use std::rc::Rc;

/// How far a value is computed before it is written. Every form computes β-redexes and projections of records and leaves out `let`s and ascriptions,
/// also under binders, and reads an introduction at the type of its place. What a form does not enter is left to the machine's read-back:
/// a path type with a face that is not one clause, a binder of a proof, and the other forms of the cube.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum How {
    /// For proofs, goals and messages: calls are not unfolded, nor are the cases of a stuck eliminator computed.
    /// Under `Ren::calls` such an eliminator can come out under the name of the function whose body holds it.
    Folded,
    /// `Folded` with every eliminator written as one. By this form `simp` tells whether a step changed its term.
    Letter,
    /// `Letter` with the cases computed too: what [`Written::order`] compares.
    Ordered,
    /// `Ordered` with functions unfolded, that is, definitions whose type is written as a Π. Any other definition stays, unless an unfolding has put it
    /// under an eliminator and the whole computes to something that is not neutral. `simp` orders by it in the rounds that see fired calls.
    Computed,
    /// Shows which variables from this level on a value needs once it has computed. Each λ, and each part that may name such a variable, has its head
    /// computed, calls included. The other parts are not looked at: `Node::Star` stands for them, or at level 0 their `Folded` form.
    From(u32),
}

/// What has been read, compared and measured so far, so that a shared part is paid for once.
#[derive(Default)]
pub struct Written {
    terms: Map<Key, Tm>,
    /// `Machine::moves` when `terms` was last used: the readings are dropped once a blank is solved
    moves: u32,
    reach: Reach,
    alike: Map<(Tm, Tm), bool>,
    sizes: Map<Tm, u64>,
    names: Map<Tm, Rc<str>>,
    unnamed: Map<Tm, Tm>,
    calls: Map<(Tm, Held), u64>,
}

impl Written {
    /// `v` as a term of `cx`. `ty` is its type; `NONE` will do for a type and for a value that tells its own.
    /// If some part has no reading in this form, the whole is quoted as it stands.
    pub fn of(&mut self, tc: &mut Tc, cx: Cx, (v, ty): (Val, Val), how: How) -> Tm {
        (self.if_any(tc, cx, (v, ty), how)).unwrap_or_else(|| tc.m.quote_at(cx, v, ty))
    }

    /// As `of`, but none if some part has no reading.
    pub fn if_any(&mut self, tc: &mut Tc, cx: Cx, it: (Val, Val), how: How) -> Option<Tm> {
        Reader::read(tc, (Some(self), None), cx, it, Form::As(how))
    }

    /// Whether a variable from `level` on, of a term, a dimension or a face, may occur in `v` as it stands. Nothing is computed, so `true` may say too much.
    pub fn may_name(&mut self, tc: &mut Tc, v: Val, level: u32) -> bool {
        use antt_values::value::{ATOMS, atom_bit};
        v.flags() & ATOMS >= atom_bit(level) || tc.m.reach(v, &mut self.reach) > level
    }
}

/// `cx` with its `let`s forgotten, so that no value is written as the variable of a `let`.
fn bare(mut cx: Cx) -> Cx {
    cx.lets = Val::NONE;
    cx
}

/// The renaming that names no `let` of `cx`, not even in the text of a closure.
fn without_lets(tc: &mut Tc, cx: Cx) -> Ren {
    match cx.lets {
        Val::NONE => Ren::own(cx),
        _ => Ren {
            env: Val::NONE,
            stamp: tc.m.stamp(),
            ..Ren::own(bare(cx))
        },
    }
}

impl Tc<'_, '_> {
    /// As `Tc::fold`, but it goes on past a waiting call of a definition that does not unfold under the symbols which the call itself holds.
    /// So it ends at a call that unfolds there, at a native operation, or at no call.
    pub fn fold_calls(&mut self, v: Val) -> Val {
        let mut v = self.fold(v);
        while v.waits()
            && let head = self.head_of(v)
