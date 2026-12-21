// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Atoms: classes of terms that convert. Terms are compared only if nothing tells them apart at sight.

use super::Call;
use super::kit::K;
use super::read::{Look, Shape};
use super::write::{Ex, Node};
use antt_values::{Cx, DataId, Lenv, Levels, Machine, Map, Reach, Run, Set, Tag, Val, View};
use std::rc::Rc;

/// A term with more nodes than this is long.
const SHORT: u32 = 100;
/// The steps in which to see whether an atom computes to a predecessor.
const A_LOOK: u64 = 2_000;

/// A class of terms that convert, by the order in which the call has met it; or a product of such classes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Atom(pub u32);

#[derive(Clone)]
pub enum Is {
    Plain,
    /// of `* - / % min max ^`
    Op(K, Val, Val),
    Pred(Val),
    /// of two atoms or more, sorted; no text has written it
    Monomial(Rc<[Atom]>),
}

pub struct Class {
    pub is: Is,
    /// those whose variables are in sight, and all
    writings: Vec<Val>,
    anywhere: Vec<Val>,
    /// of the first: with its calls folded, and in head form
    folded: Val,
    pub head: Val,
    /// of each argument in the head form, a number that equal values share, if one is seen
    prints: Option<Rc<[Option<u64>]>>,
    /// no text has written it, and it is not shown
    pub own: bool,
    /// of one that no text writes as a predecessor: of what it is one
    after: Option<Option<Val>>,
}

/// The classes that have one head under the same frames: all, and those with an argument that shows no print.
#[derive(Default)]
struct Kin {
    all: Vec<Atom>,
    unseen: Vec<Atom>,
}

#[derive(Default)]
pub struct Atoms {
    pub all: Vec<Class>,
    by_value: Map<Val, Atom>,
    /// the class among whose writings a value stands
    written: Map<Val, Atom>,
    /// an operation on numbers that are read is told by these
    by_operands: Map<(u8, Ex, Ex), Atom>,
    families: Map<Val, u64>,
    kin: Map<u64, Kin>,
    by_prints: Map<(u64, Rc<[Option<u64>]>), Vec<Atom>>,
    monomials: Map<Rc<[Atom]>, Atom>,
    /// the depth and the variables of the context in which a number was read last
    home: (u32, Val),
    /// The writings that were met under a binder of the goal's, each with a front of that context in which it stands; and those that are out of sight.
    inner: Vec<(Atom, Val, (u32, Val))>,
    hidden: Set<Val>,
    /// the classes whose writings in sight have changed
    unsettled: Vec<Atom>,
    reach: Reach,
    /// above all variables that atoms name
    depth: u32,
    /// What is read now is of our own writing. Work that was broken off may have left it set.
    pub writes: bool,
}

fn mix(h: u64, x: u64) -> u64 {
    (h.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

impl<'h> Call<'_, '_, 'h> {
    pub fn class(&self, it: Atom) -> &Class {
        &self.known.atoms.all[it.0 as usize]
    }

    pub fn class_mut(&mut self, it: Atom) -> &mut Class {
        &mut self.known.atoms.all[it.0 as usize]
    }

    /// The class of a term that is read as an atom.
    pub fn atom(&mut self, cx: Cx, v: Val) -> Atom {
        self.known.atoms.writes = false;
        let e = self.number(cx, v, false);
        match *self.known.exs.node(e) {
            Node::At(it) => Atom(it),
            _ => self.class_of(cx, v, Is::Plain, None),
        }
    }

    /// Its writings, the first met first.
    pub fn writings(&self, it: Atom) -> &[Val] {
        &self.class(it).writings
    }

    /// The writing that proofs and messages show.
    pub fn shown(&mut self, it: Atom) -> Val {
        let class = self.class(it);
        let first = class.writings.first().unwrap_or(&class.anywhere[0]);
        let (first, head) = (*first, class.head);
        match first != head && !self.is_short(first) && self.is_short(head) {
            true => head,
            false => first,
        }
    }

    /// Whether the value has few nodes as it is written, each counted where it stands.
    pub fn is_short(&mut self, v: Val) -> bool {
        let (m, mut todo, mut size) = (&*self.tc.m, vec![v], 0);
        while let Some(v) = todo.pop().filter(|_| size <= SHORT) {
            size += 1;
            if v.tag() > Tag::Lit && v.tag() != Tag::Var {
                if m.is_closure(v) {
                    size += u32::from(m.terms.weight(m.text_in(v)));
                }
                todo.extend(m.parts(v).from(m.has_lenv(v).into()).iter());
            }
        }
        self.toil(u64::from(size) / 8);
        size <= SHORT
    }

    pub fn at(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Ex {
        let it = self.class_of(cx, v, is, operands);
        self.ex(Node::At(it.0))
    }

    fn class_of(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Atom {
        let look = self.top(v);
        let (key, all) = (
            operands.map(|(op, a, b)| (op as u8, a, b)),
            &mut self.known.atoms,
        );
        all.depth = all.depth.max(cx.depth);
        let known = (key.and_then(|it| all.by_operands.get(&it)))
            .or_else(|| all.by_value.get(&look.folded))
            .copied();
        let it = known.unwrap_or_else(|| {
            let [folded, head] = self.compared_as(&look);
            let told = key.is_some() && !matches!(is, Is::Pred(_));
            let known = self.known.atoms.by_value.get(&head).copied();
            let it = known.unwrap_or_else(|| self.among_its_kin(folded, head, told));
            self.known.atoms.by_value.insert(head, it);
            it
        });
        let (is, all) = (self.or_a_power(is, look.head), &mut self.known.atoms);
        all.by_value.insert(look.folded, it);
        let met = all.written.insert(v, it).is_some();
        all.by_operands.extend(key.map(|key| (key, it)));
        if !met && cx.depth > self.tc.cx.depth {
            all.inner.push((it, v, (cx.depth, cx.env.list)));
        }
        let class = &mut all.all[it.0 as usize];
        // (what a text has written is shown before what we have)
        let (first, unseen) = (class.own && !all.writes, class.writings.is_empty());
        for list in [&mut class.writings, &mut class.anywhere] {
            list.retain(|it| !first || *it != v);
            match first {
                true => list.insert(0, v),
                false => list.extend((!met).then_some(v)),
            }
        }
        class.own &= !first;
        if unseen && class.anywhere.len() > 1 {
            all.unsettled.push(it);
            self.settle_all();
        } else if matches!(class.is, Is::Plain) && !matches!(is, Is::Plain) {
            class.is = is;
            if !unseen {
                self.known.forms.forget();
            }
        }
        it
    }

    fn or_a_power(&self, is: Is, head: Val) -> Is {
        match (is, self.tc.m.view(head)) {
            (Is::Plain, View::Rigid(d, _, args))
                if args.len() == 2 && self.kit.operation(d) == Some(K::Pow) =>
            {
                Is::Op(K::Pow, args.get(0), args.get(1))
            }
            (is, _) => is,
        }
    }

    /// Conversion tells variables by their levels, and a proof names what is in sight. So a class goes by its writings in sight.
    pub fn enters(&mut self, cx: Cx) {
        let (m, all) = (&mut *self.tc.m, &mut self.known.atoms);
        let in_sight =
            |m: &Machine, (depth, list)| depth <= cx.depth && m.cut(cx.env.list, depth) == list;
        let here = (cx.depth, cx.env.list);
        if all.home != here && !(all.hidden.is_empty() && in_sight(m, all.home)) {
            // (what may be broken off comes first)
            m.meter.tick(all.inner.len() as u64);
            for (_, v, front) in &mut all.inner {
                if !in_sight(m, *front) {
                    let depth = m.reach(*v, &mut all.reach);
                    *front = (depth, m.cut(front.1, depth));
                }
            }
            for &(it, v, front) in &all.inner {
                let changed = match in_sight(m, front) {
