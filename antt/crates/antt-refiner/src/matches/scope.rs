// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Binders and substitutions.

use super::tm::Bound as Binder;
use super::{Judge, K, V, X};
use crate::Called;
use antt_matches::sem::*;
use antt_tree::names::{Made, bare};
use antt_values::value::{ATOMS, Imm, OPEN};
use antt_values::{Binder as Class, Kind, Name, Node, Puts, Scope, Tm, Val};

/// From this number on a word of kind `Imm::None` is no value: it names an entry of `rests` (`binder_by_binder`).
const FIRST_REST: u32 = 1 << 8;

impl Judge<'_, '_, '_> {
    /// A value as the faces that are assumed make it.
    #[inline]
    pub fn amb(&mut self, v: Val) -> Val {
        let v = self.as_a_value(v);
        self.el.m.subst(v, self.face)
    }

    /// The text and its environment, if the word stands for what is left of a long method's type.
    pub fn rest_of_a_method(&self, v: Val) -> Option<(Scope, Tm)> {
        match v.as_imm()? {
            (Imm::None, k @ FIRST_REST..) => Some(self.el.matches.rests[(k - FIRST_REST) as usize]),
            _ => None,
        }
    }

    pub fn as_a_value(&mut self, v: Val) -> Val {
        let rest = self.rest_of_a_method(v);
        rest.map_or(v, |(at, t)| self.el.m.eval_in(at, t))
    }

    /// A type whose leading binders are gone through with no closure for each: n of them would hold n² values.
    pub fn binder_by_binder(&mut self, at: Scope, t: Tm) -> Val {
        if !matches!(self.el.m.node(t), Node::Pi(..)) {
            let v = self.el.m.eval_in(at, t);
            return self.amb(v);
        }
        let rests = &mut self.el.matches.rests;
        rests.push((at, t));
        Val::imm(Imm::None, FIRST_REST + rests.len() as u32 - 1)
    }

    pub fn binder(&mut self, ty: Val, hint: Hint<K>) -> (X, V) {
        let (name, named, like) = match hint {
            Hint::Like(x) => (self.bound(x).name, false, Some(x)),
            Hint::Pattern(..) => (self.called(hint), true, None),
            Hint::Nothing if ty == Val::INTERVAL => (self.el.m.name("i"), false, None),
            _ => (self.called(hint), false, None),
        };
        let (level, ty) = (self.cx.depth(), self.amb(ty));
        let val;
        (self.cx, val) = self.el.bind(self.cx, Called::Hint(name), ty);
        let class = match ty {
            Val::INTERVAL => Class::Dim,
            Val::COF_SORT => Class::Cof,
            _ if val == Val::STAR => Class::Proof(Tm(0)),
            _ => Class::Term,
        };
        let x = self.new_binder(Binder {
            level,
            class,
            val,
            name,
            named,
            like,
        });
        self.own.resize((level - self.base) as usize, None);
        self.own.push(Some(x));
        (x, val.into())
    }

    pub fn new_binder(&mut self, it: Binder) -> X {
        // (with its name and what substitutions keep of it)
        self.holds(size_of::<Binder>() + 128);
        let store = &mut self.el.matches.store;
        store.top = store.top.max(it.level + 1);
        store.binders.push(it);
        X(store.binders.len() as u32 - 1)
    }

    /// The match's own binder of this level.
    pub fn own_at(&self, level: u32) -> Option<X> {
        *self.own.get(level.checked_sub(self.base)? as usize)?
    }

