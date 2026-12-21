















                    .for_each(|i| these.add(self.el.m, i.1.val, Val::NONE)),
                    .iter()
                    antt_matches::text::FieldLabel::Place(_)
                    super::pats::label(self.el, f),
                (state.prepared.entry(k)).or_insert_with(|| (Puts::default(), state.used.push(k)).0)
                ) =>
                if !matches!(
                let field = self.el.m.text_of(self.bound(x).name);
                let of = tree[self.text.members[self.drive.member].0].name.name;
                let tree = self.el.tree;
                return f;
                return self.el.m.name(&format!("h{field}"));
                return self.el.m.name(&Made::Eliminator.below(bare(tree.name(of))));
                return;
                SegEntry::Cube(dims) => dims
                SegEntry::Variable(x) => these.add(self.el.m, x.value.val, Val::NONE),
            &mut Default::default(),
            &mut self.el.matches.reach,
            &these,
            (Imm::None, k @ FIRST_REST..) => Some(self.el.matches.rests[(k - FIRST_REST) as usize]),
            (it.name, next) = (name, it.like);
            0 => &mut own,
            _ => (self.called(hint), false, None),
            _ => Class::Term,
            _ => None,
            _ if val == Val::STAR => Class::Proof(Tm(0)),
            class,
            Hint::Below => "H",
            Hint::Binder(pi) => return self.el.m.terms.binder(self.el.m.text_in(pi)),
            Hint::Coherence => "α",
            Hint::Component(_) | Hint::Nothing => "x",
            Hint::Component(f)
            Hint::Eliminator => {
            Hint::Equation => "q",
            Hint::Field(c, k) => return self.con_decl(c).names[k],
            Hint::Hypothesis(x) => {
            Hint::Index(..) => "y",
            Hint::Like(x) => (self.bound(x).name, false, Some(x)),
            Hint::Like(x) => return self.bound(x).name,
            Hint::Nothing if ty == Val::INTERVAL => (self.el.m.name("i"), false, None),
            Hint::Pattern(..) => (self.called(hint), true, None),
            Hint::Pattern(_, _, x) => return self.el.pattern_name(x),
            if std::mem::replace(&mut it.named, true) {
            k => {
            let it = &mut self.el.matches.store.binders[x.0 as usize];
            let v = self.el.m.eval_in(at, t);
            level,
            like,
            match entry {
            name,
            named,
            puts.add(self.el.m, state.store.binders[x.0 as usize].val, to.val);
            return self.amb(v);
            return self.amb(v);
            v,
            val,
            Val::COF_SORT => Class::Cof,
            Val::INTERVAL => Class::Dim,
            {
            }
            }
            }
            }
            }
            }
        !(self.el.m).names_one_of(
        (self.cx, val) = self.el.bind(self.cx, Called::Hint(name), ty);
        (x, val.into())
        )
        *self.own.get(level.checked_sub(self.base)? as usize)?
        // (with its name and what substitutions keep of it)
        for &(x, to) in &rho.puts()[puts.len()..] {
        for entry in &seg.entries {
        if !matches!(self.el.m.node(t), Node::Pi(..)) {
        if v.flags() & (OPEN | ATOMS) == 0 || rho.puts().is_empty() {
        let (level, ty) = (self.cx.depth(), self.amb(ty));
        let (mut own, state) = (Puts::default(), &mut self.el.matches);
        let (name, named, like) = match hint {
        let class = match ty {
        let mut next = Some(x);
        let mut these = antt_values::Puts::default();
        let puts = match rho.number() {
        let rest = self.rest_of_a_method(v);
        let rests = &mut self.el.matches.rests;
        let store = &mut self.el.matches.store;
        let v = self.amb(v);
        let v = self.as_a_value(v);
        let v = self.el.m.put(v, puts, &mut state.reach);
        let val;
        let word = match hint {
        let x = self.new_binder(Binder {
        match v.as_imm()? {
        rest.map_or(v, |(at, t)| self.el.m.eval_in(at, t))
        rests.push((at, t));
        Rho::numbered(puts, self.el.matches.numbers)
        self.amb(v)
        self.el.m.kind_of(v)
        self.el.m.name(word)
        self.el.m.subst(v, self.face)
        self.el.matches.numbers += 1;
        self.holds(size_of::<Binder>() + 128);
        self.own.push(Some(x));
        self.own.resize((level - self.base) as usize, None);
        store.binders.push(it);
        store.top = store.top.max(it.level + 1);
        Val::imm(Imm::None, FIRST_REST + rests.len() as u32 - 1)
        while let Some(x) = next {
        X(store.binders.len() as u32 - 1)
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
    #[inline]
    /// A pattern's name for the binder, and for those for which it stands, unless they have one (matches 9.3).
    /// A type whose leading binders are gone through with no closure for each: n of them would hold n² values.
    /// A value as the faces that are assumed make it.
    /// The match's own binder of this level.
    /// The text and its environment, if the word stands for what is left of a long method's type.
    /// The value does not name these binders, as it is spelled.
    fn called(&mut self, hint: Hint<K>) -> Name {
    pub fn amb(&mut self, v: Val) -> Val {
    pub fn as_a_value(&mut self, v: Val) -> Val {
    pub fn binder(&mut self, ty: Val, hint: Hint<K>) -> (X, V) {
    pub fn binder_by_binder(&mut self, at: Scope, t: Tm) -> Val {
    pub fn is_free_of(&mut self, v: Val, seg: &Segment<K>) -> bool {
    pub fn kind(&self, v: Val) -> Option<Kind> {
    pub fn moved(&mut self, v: Val, rho: &Rho<K>) -> Val {
    pub fn name_binder(&mut self, x: X, name: Name) {
    pub fn new_binder(&mut self, it: Binder) -> X {
    pub fn numbered(&mut self, puts: Vec<(X, V)>) -> Rho<K> {
    pub fn own_at(&self, level: u32) -> Option<X> {
    pub fn rest_of_a_method(&self, v: Val) -> Option<(Scope, Tm)> {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Binders and substitutions.
/// From this number on a word of kind `Imm::None` is no value: it names an entry of `rests` (`binder_by_binder`).
const FIRST_REST: u32 = 1 << 8;
impl Judge<'_, '_, '_> {
use antt_matches::sem::*;
use antt_tree::names::{Made, bare};
use antt_values::value::{ATOMS, Imm, OPEN};
use antt_values::{Binder as Class, Kind, Name, Node, Puts, Scope, Tm, Val};
use crate::Called;
use super::tm::Bound as Binder;
use super::{Judge, K, V, X};
}
