






























                    *front = (depth, m.cut(front.1, depth));
                    false => all.hidden.insert(v),
                    let depth = m.reach(*v, &mut all.reach);
                    size += u32::from(m.terms.weight(m.text_in(v)));
                    true => all.hidden.remove(&v),
                (mark, (!empty).then_some(on))
                (same == Some(true)).then_some(on)
                // (any two elements of an empty type may be equal)
                all.unsettled.extend(changed.then_some(it));
                break;
                false => list.extend((!met).then_some(v)),
                family = known;
                if !in_sight(m, *front) {
                if args.len() == 2 && self.kit.operation(d) == Some(K::Pow) =>
                if m.is_closure(v) {
                Is::Op(K::Pow, args.get(0), args.get(1))
                let (data, sort) = self.tc.eliminator(v);
                let (depth, nat) = (self.known.atoms.depth as usize, self.kit.numbers);
                let changed = match in_sight(m, front) {
                let empty = self.tc.m.data(DataId(data)).cons.is_empty();
                let less = self.operation(cx, K::Pred, &[on]);
                let mark = mix(5 << 32 | u64::from(data), sort.into());
                let same = (self.tc).a_look(A_LOOK, |tc| tc.m.conv(depth, nat, folded, less));
                return (1 << 32 | u64::from(d.0), args, None);
                return it;
                self.known.forms.forget();
                todo.extend(m.parts(v).from(m.has_lenv(v).into()).iter());
                true => list.insert(0, v),
                }
                }
                };
            &mut self.known.atoms,
            (is, _) => is,
            (Is::Plain, View::Rigid(d, _, args))
            (its.iter().zip(&*prints)).all(|(a, b)| a.is_none() || b.is_none() || a == b)
            .copied();
            .or_else(|| all.by_value.get(&look.folded))
            // (arguments count one by one, however they are grouped)
            // (what may be broken off comes first)
            _ => (7 << 32, None),
            _ => [look.folded, look.head],
            _ => None,
            _ => None,
            _ => self.class_of(cx, v, Is::Plain, None),
            after: None,
            all.extend(args.iter().rev().map(|x| self.tc.m.print_of(x)));
            all.inner.push((it, v, (cx.depth, cx.env.list)));
            all.inner.retain(|it| it.2.0 > self.tc.cx.depth);
            all.unsettled.push(it);
            anywhere: Vec::new(),
            class.is = is;
            class.writings = seen.copied().collect();
            false => all.kin.entry(family).or_default().unseen.push(it),
            false => first,
            family = (0..args).fold(family, |h, _| mix(h, 1));
            family = if mark == 0 { family } else { mix(family, mark) };
            folded,
            for &(it, v, front) in &all.inner {
            for (_, v, front) in &mut all.inner {
            head,
            if !unseen {
            if let Some(&known) = self.known.atoms.families.get(&v) {
            if self.tc.m.conv(depth, nat, other, folded) {
            if v.tag() > Tag::Lit && v.tag() != Tag::Var {
            is,
            it
            let (_, args, below) = self.layer(v);
            let (mark, args, below) = self.layer(v);
            let [folded, head] = self.compared_as(&look);
            let all = &mut self.known.atoms;
            let class = &mut all.all[it.0 as usize];
            let it = known.unwrap_or_else(|| self.among_its_kin(folded, head, told));
            let it = self.new_class(Is::Plain, folded, head);
            let its = all.all[it.0 as usize].prints.as_deref().unwrap_or_default();
            let known = self.known.atoms.by_value.get(&head).copied();
            let other = self.class(it).folded;
            let prints = self.prints(self.class(first).head);
            let seen = class.anywhere.iter().filter(|v| !all.hidden.contains(*v));
            let told = key.is_some() && !matches!(is, Is::Pred(_));
            list.retain(|it| !first || *it != v);
            m.meter.tick(all.inner.len() as u64);
            match first {
            next = below;
            next = below;
            Node::At(it) => Atom(it),
            operands.map(|(op, a, b)| (op as u8, a, b)),
            own: true,
            prints: None,
            return it;
            return it;
            return known;
            return known;
            return self.new_class(Is::Plain, folded, head);
            return;
            self.filed(family, first, prints);
            self.known.atoms.by_value.insert(head, it);
            self.known.atoms.families.insert(v, family);
            self.known.atoms.kin.entry(family).or_default().all.push(it);
            self.known.atoms.unsettled.pop();
            self.settle(it);
            self.settle_all();
            self.toil(args.len() as u64);
            Shape::Op(..) => [look.head; 2],
            Shape::Op(op, a, b) => Some(Is::Op(op, a, b)),
            Shape::Pred(_) => [look.folded, self.tc.m.force(look.head)],
            Shape::Pred(a) => Some(Is::Pred(a)),
            size += 1;
            true => all.by_prints.entry((family, prints)).or_default().push(it),
            true => head,
            View::App(f, args) => return (0, args, Some(self.tc.m.force(f))),
            View::Elim(_, on, ..) => {
            View::Elim(_, on, ..) if self.tc.eliminator(head).0 == self.kit.nat.0.0 => {
            View::ExtApp(p, _) => (3 << 32, Some(p)),
            View::OutS(x) => (4 << 32, Some(x)),
            View::Proj(r, label) => (2 << 32 | u64::from(label.0), Some(r)),
            View::Rigid(d, _, args) | View::Call(d, _, args) => {
            View::Var(l) => (6 << 32 | u64::from(l), None),
            way.push((v, mark, args.len()));
            writings: Vec::new(),
            {
            |m: &Machine, (depth, list)| depth <= cx.depth && m.cut(cx.env.list, depth) == list;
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
        &mut self.known.atoms.all[it.0 as usize]
        &self.class(it).writings
        &self.known.atoms.all[it.0 as usize]
        (class.is, class.folded, class.head, class.after) = (is, folded, head, None);
        (mark, Run::EMPTY, below.map(|it| self.tc.m.force(it)))
        (self.known.atoms.kin.entry(family).or_default().all).push(it);
        );
        // (the first of its kin is looked at when there is a second)
        // (what a text has written is shown before what we have)
        all.all.push(Class {
        all.by_operands.extend(key.map(|key| (key, it)));
        all.by_value.insert(look.folded, it);
        all.depth = all.depth.max(cx.depth);
        all.home = here;
        all.into()
        Atom(all.all.len() as u32 - 1)
        class.own &= !first;
        family
        for (v, mark, args) in way.into_iter().rev() {
        for it in likely {
        for list in [&mut class.writings, &mut class.anywhere] {
        found
        if !met && cx.depth > self.tc.cx.depth {
        if all.home != here && !(all.hidden.is_empty() && in_sight(m, all.home)) {
        if let [it] = factors[..] {
        if let Some(&known) = self.known.atoms.monomials.get(&factors[..]) {
        if let Some(known) = class.after {
        if self.class(first).prints.is_none() {
        if told || head.tag() == Tag::Var {
        if unseen && class.anywhere.len() > 1 {
        it
        it
        it
        let (d, lv) = (self.kit.def(op), Lenv::new(Levels::NONE, cx.held()));
        let (depth, nat) = (self.known.atoms.depth as usize, self.kit.numbers);
        let (first, head) = (*first, class.head);
        let (first, unseen) = (class.own && !all.writes, class.writings.is_empty());
        let (head, folded) = (class.head, class.folded);
        let (is, all) = (self.or_a_power(is, look.head), &mut self.known.atoms);
        let (key, all) = (
        let (kin, seen) = (&all.kin[&family], prints.iter().all(Option::is_some));
        let (m, all) = (&mut *self.tc.m, &mut self.known.atoms);
        let (m, mut todo, mut size) = (&*self.tc.m, vec![v], 0);
        let (mark, below) = match self.tc.m.view(v) {
        let (mut all, mut next) = (Vec::new(), Some(v));
        let (mut way, mut next, mut family) = (Vec::new(), Some(v), 0);
        let (prints, all) = (self.prints(head), &self.known.atoms);
        let [folded, head] = self.compared_as(first);
        let alike = alike.flatten().into_iter().flatten();
        let alike = seen.then(|| all.by_prints.get(&(family, prints.clone())));
        let all = &mut self.known.atoms;
        let all = &mut self.known.atoms;
        let class = &mut all.all[it.0 as usize];
        let class = self.class(it);
        let class = self.class(it);
        let class = self.class_mut(it);
        let e = self.number(cx, v, false);
        let factors = Rc::<[Atom]>::from(factors);
        let family = self.family(head);
        let first = class.writings.first().unwrap_or(&class.anywhere[0]);
        let first = self.known.atoms.kin.get(&family).map(|it| it.all[0]);
        let found = match self.tc.m.view(head) {
        let here = (cx.depth, cx.env.list);
        let in_sight =
        let in_sight = |it: &&Atom| !all.all[it.0 as usize].writings.is_empty();
        let is = self.or_a_power(told.unwrap_or(Is::Plain), first.head);
        let it = known.unwrap_or_else(|| {
        let it = self.class_of(cx, v, is, operands);
        let it = self.new_class(Is::Monomial(factors.clone()), Val::NONE, Val::NONE);
        let it = self.new_class(Is::Plain, folded, head);
        let known = (key.and_then(|it| all.by_operands.get(&it)))
        let likely = alike.chain(others.iter().filter(may_be)).filter(in_sight);
        let likely = Vec::from_iter(likely.copied());
        let look = self.top(v);
        let looked = others.len() as u64;
        let looks = Vec::from_iter(self.writings(it).to_vec().into_iter().map(|v| self.top(v)));
        let may_be = |it: &&Atom| {
        let met = all.written.insert(v, it).is_some();
        let others = if seen { &kin.unseen } else { &kin.all };
        let Some(first) = first else {
        let Some(first) = looks.first() else {
        let told = looks.iter().find_map(|look| match look.shape {
        match (is, self.tc.m.view(head)) {
        match *self.known.exs.node(e) {
        match first != head && !self.is_short(first) && self.is_short(head) {
        match look.shape {
        match prints.iter().all(Option::is_some) {
        self.class_mut(it).after = Some(found);
        self.class_mut(it).prints = Some(prints.clone());
        self.ex(Node::At(it.0))
        self.filed(family, it, prints);
        self.known.atoms.monomials.insert(factors, it);
        self.known.atoms.writes = false;
        self.known.forms.forget();
        self.settle_all();
        self.tc.m.call_value(d, lv, args)
        self.toil(1 + factors.len() as u64 / 4);
        self.toil(1);
        self.toil(looked / 4);
        self.toil(u64::from(size) / 8);
        size <= SHORT
        while let Some(&it) = self.known.atoms.unsettled.last() {
        while let Some(v) = next {
        while let Some(v) = next {
        while let Some(v) = todo.pop().filter(|_| size <= SHORT) {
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
        }
        }
        }
        }
        }
        }
        }
        } else if matches!(class.is, Is::Plain) && !matches!(is, Is::Plain) {
        });
        });
        });
        };
        };
        };
        };
        };
    (h.rotate_left(23) ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15)
    /// A number for its head and the kinds of its frames, which terms that convert share.
    /// above all variables that atoms name
    /// an operation on numbers that are read is told by these
    /// Conversion tells variables by their levels, and a proof names what is in sight. So a class goes by its writings in sight.
    /// Its writings, the first met first.
    /// no text has written it, and it is not shown
    /// of `* - / % min max ^`
    /// Of a head form or a call: a mark for its outermost frame or its head, the arguments there, and what the frame stands on.
    /// of each argument in the head form, a number that equal values share, if one is seen
    /// Of each argument.
    /// of one that no text writes as a predecessor: of what it is one
    /// of the first: with its calls folded, and in head form
    /// of two atoms or more, sorted; no text has written it
    /// the class among whose writings a value stands
    /// The class of a term that is read as an atom.
    /// The class with which the term converts, or a new one. `told`: its operands have told that there is none.
    /// the classes whose writings in sight have changed
    /// the depth and the variables of the context in which a number was read last
    /// The number of which the atom computes to the predecessor, though no text writes it so.
    /// The operation at these numbers, as a value.
    /// The product of these atoms, which are sorted.
    /// The value that is compared, and the head form. An operation is compared by its operands.
    /// The writing that proofs and messages show.
    /// The writings that were met under a binder of the goal's, each with a front of that context in which it stands; and those that are out of sight.
    /// those whose variables are in sight, and all
    /// What is read now is of our own writing. Work that was broken off may have left it set.
    /// What the class is, by its writings in sight.
    /// Whether the value has few nodes as it is written, each counted where it stands.
    after: Option<Option<Val>>,
    all: Vec<Atom>,
    anywhere: Vec<Val>,
    by_operands: Map<(u8, Ex, Ex), Atom>,
    by_prints: Map<(u64, Rc<[Option<u64>]>), Vec<Atom>>,
    by_value: Map<Val, Atom>,
    depth: u32,
    families: Map<Val, u64>,
    fn among_its_kin(&mut self, folded: Val, head: Val, told: bool) -> Atom {
    fn class_of(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Atom {
    fn compared_as(&mut self, look: &Look) -> [Val; 2] {
    fn family(&mut self, v: Val) -> u64 {
    fn filed(&mut self, family: u64, it: Atom, prints: Rc<[Option<u64>]>) {
    fn layer(&mut self, v: Val) -> (u64, Run<'h>, Option<Val>) {
    fn new_class(&mut self, is: Is, folded: Val, head: Val) -> Atom {
    fn or_a_power(&self, is: Is, head: Val) -> Is {
    fn prints(&mut self, v: Val) -> Rc<[Option<u64>]> {
    fn settle(&mut self, it: Atom) {
    fn settle_all(&mut self) {
    folded: Val,
    hidden: Set<Val>,
    home: (u32, Val),
    inner: Vec<(Atom, Val, (u32, Val))>,
    kin: Map<u64, Kin>,
    Monomial(Rc<[Atom]>),
    monomials: Map<Rc<[Atom]>, Atom>,
    Op(K, Val, Val),
    Plain,
    Pred(Val),
    prints: Option<Rc<[Option<u64>]>>,
    pub all: Vec<Class>,
    pub fn at(&mut self, cx: Cx, v: Val, is: Is, operands: Option<(K, Ex, Ex)>) -> Ex {
    pub fn atom(&mut self, cx: Cx, v: Val) -> Atom {
    pub fn class(&self, it: Atom) -> &Class {
    pub fn class_mut(&mut self, it: Atom) -> &mut Class {
    pub fn computes_to_a_predecessor(&mut self, cx: Cx, it: Atom) -> Option<Val> {
    pub fn enters(&mut self, cx: Cx) {
    pub fn is_short(&mut self, v: Val) -> bool {
    pub fn monomial(&mut self, factors: Vec<Atom>) -> Atom {
    pub fn operation(&mut self, cx: Cx, op: K, args: &[Val]) -> Val {
    pub fn shown(&mut self, it: Atom) -> Val {
    pub fn writings(&self, it: Atom) -> &[Val] {
    pub head: Val,
    pub is: Is,
    pub own: bool,
    pub writes: bool,
    reach: Reach,
    unseen: Vec<Atom>,
    unsettled: Vec<Atom>,
    writings: Vec<Val>,
    written: Map<Val, Atom>,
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Atoms: classes of terms that convert. Terms are compared only if nothing tells them apart at sight.
/// A class of terms that convert, by the order in which the call has met it; or a product of such classes.
/// A term with more nodes than this is long.
/// The classes that have one head under the same frames: all, and those with an argument that shows no print.
/// The steps in which to see whether an atom computes to a predecessor.
const A_LOOK: u64 = 2_000;
const SHORT: u32 = 100;
fn mix(h: u64, x: u64) -> u64 {
impl<'h> Call<'_, '_, 'h> {
pub enum Is {
pub struct Atom(pub u32);
pub struct Atoms {
pub struct Class {
struct Kin {
use antt_values::{Cx, DataId, Lenv, Levels, Machine, Map, Reach, Run, Set, Tag, Val, View};
use std::rc::Rc;
use super::Call;
use super::kit::K;
use super::read::{Look, Shape};
use super::write::{Ex, Node};
}
}
}
}
}
}
