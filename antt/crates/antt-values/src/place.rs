// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text belongs to the context in which it was written, and goes to another by a map on levels alone. A blank's node is such a
//! map too, from the blank's context to its place: the first levels go to themselves, and each other to a term or to nothing.
//! A node shares a level only if the place's variable of that level IS the entry; and no text that is put at a place may name
//! a level for which the place gives nothing. Nodes are made and taken apart here alone, and so are the texts of blanks kept.

use crate::hash::Set;
use crate::hold::Held;
use crate::machine::{Exact, Machine};
use crate::read::Ren;
use crate::scope::{Cx, Entry, Scope};
use crate::term::{BlankId, Node, Terms, Tm};
use crate::value::*;

/// A term with the context in which it stands.
#[derive(Clone, Copy)]
pub struct At {
    pub tm: Tm,
    pub cx: Cx,
}

/// A text of a blank's context that names no let, and so may be put at any place.
#[derive(Clone, Copy, Default)]
pub(crate) struct Bare(Tm);

impl Bare {
    /// To be looked at.
    pub(crate) fn text(self) -> Tm {
        self.0
    }
}

/// Of a blank, in its context as it is now; 0 until they are there.
#[derive(Default)]
pub(crate) struct Texts {
    bare: Bare,
    ty: Bare,
    /// the term that it was given, which may name lets
    written: Tm,
    /// that, or the bare one, with all put in that had been solved
    finished: Tm,
    /// the text of which these are to be read again, so that they name nothing that it did not
    stale: Tm,
    /// `Blanks::taken` when these were last looked at
    seen: u32,
    /// the finished term has been noted for the hold (hold.rs)
    held: bool,
}

/// What a place gives for a level of the blank's context.
#[derive(Clone, Copy)]
pub enum Given {
    Shared,
    Term(Tm),
    /// the level is a let's or is dead, or the blank has lost it
    Nothing,
}

/// A node, as it counts now that its blank may have lost levels.
pub struct Place<'h> {
    terms: &'h Terms,
    pub shared: u32,
    /// of the place, if anything is shared; of the blank's context
    depth: u32,
    home: u32,
    rest: &'h [Tm],
}

impl<'h> Place<'h> {
    /// The levels past those that are shared, in runs: the first, how many, and the term for it if there is one.
    fn runs(&self) -> impl Iterator<Item = (u32, u32, Option<Tm>)> + use<'h> {
        let (terms, home, mut next) = (self.terms, self.home, self.shared);
        self.rest.iter().map_while(move |&x| {
            let (l, none) = (next, nothing(terms, x));
            next += none.max(1);
            (l < home).then(|| (l, next.min(home) - l, (none == 0).then_some(x)))
        })
    }

    pub fn terms(&self) -> impl Iterator<Item = (u32, Tm)> + use<'h> {
        self.runs().filter_map(|it| Some((it.0, it.2?)))
    }

    pub fn gives(&self, level: u32) -> Given {
        match self.runs().find(|it| level < it.0 + it.1) {
            _ if level < self.shared => Given::Shared,
            Some((.., Some(x))) => Given::Term(x),
            _ => Given::Nothing,
        }
    }

    /// The indices of the levels that are shared.
    pub fn shared_indices(&self) -> std::ops::Range<u32> {
        self.depth - self.shared..self.depth
    }

    pub(crate) fn is_home(&self) -> bool {
        self.shared == self.home
    }
}

/// For how many levels a child of a node gives nothing.
fn nothing(terms: &Terms, t: Tm) -> u32 {
    match terms.node(t) {
        Node::Nothing(levels) => levels,
        _ => 0,
    }
}

/// From one depth to another: the levels below `fixed` stay, and the others go to terms of the new depth, or nowhere.
struct Move<'a, 'h> {
    from: u32,
    to: u32,
    fixed: u32,
    /// the depths count only by their difference, so that no blank comes to share anything
    loose: bool,
    /// an open blank may stand at a level that goes nowhere; if it comes to name it, its solution cannot be put there
    lenient: bool,
    /// names it in a memo that is kept
    stamp: u32,
    f: &'a Goes<'a, 'h>,
}

type Goes<'a, 'h> = dyn Fn(&mut Machine<'h>, u32) -> Option<Tm> + 'a;

impl<'h> Machine<'h> {
    /// The first variables of `inner` are those of `outer`, as far as can be seen: faces and solutions may have changed types, and
    /// what is dead in either may be anything.
    pub fn extends(&mut self, inner: Cx, outer: Cx) -> bool {
        if self.is_made_from(inner, outer) {
            return true;
        }
        let (mut a, mut b) = (self.cut(inner.tys, outer.depth), outer.tys);
        let key = [a.0 | 1, b.0];
        if inner.depth < outer.depth || a == b || self.reading.fronts.get(key) != 0 {
            return inner.depth >= outer.depth;
        }
        let (mut level, mut plain) = (outer.depth, true);
        while a != b {
            self.meter.walk(1);
            level -= 1;
            let (x, y, class) = (self.part(a, 1), self.part(b, 1), |m: &Self, it| {
                m.class_of(it)
            });
            let told = (x.flags() | y.flags()) & (ATOMS | META | SYM) == 0;
            let lets = |m: &Self, it| m.class_of(it) <= Entry::Let;
            let alike = class(self, a) == class(self, b) || lets(self, a) && lets(self, b);
            if !alike || told && self.differ(inner.depth, Val::NONE, 1 << 8, |_| [x, y]) {
                // (one binder has two types on two faces)
                let [own, other] = [inner, outer].map(|cx| self.binders_of(cx, level + 1));
                if own != other
                    && [inner, outer]
                        .map(|cx| self.entry_at(cx, level))
                        .iter()
                        .all(|it| *it != Entry::Dead)
                {
                    return false;
                }
                plain = false;
            }
            (a, b) = (self.part(a, 0), self.part(b, 0));
        }
        if plain {
            self.reading.fronts.put(key, 1);
        }
        true
    }

    /// A name for the first `n` binders of the context, whatever has become of them.
    pub fn binders_of(&self, cx: Cx, n: u32) -> Val {
        self.cut(cx.born, n)
    }

    /// By more binders, faces, or what is said anew of its entries.
    pub fn is_made_from(&self, inner: Cx, outer: Cx) -> bool {
        inner.depth >= outer.depth && self.cut(inner.born, outer.depth) == outer.born
    }

    /// The term in a context whose first variables were bound again as those of its own.
    pub fn rebound(&mut self, it: At, to: Cx) -> Tm {
        assert!(
            self.terms.fits(it.tm, it.cx.depth),
            "a term of another context"
        );
        assert!(
            self.extends(to, it.cx),
            "a context that is not like the term's"
        );
        if self.has_dead(to.env.list) {
            let named = self.levels_named(it.tm, it.cx.depth, false);
            let live = named.iter().all(|&l| self.entry_at(to, l) != Entry::Dead);
            assert!(live, "a term names what is dead where it goes");
        }
        self.shift(it.tm, to.depth - it.cx.depth)
    }

    /// The term in a context that was made from its own.
    #[track_caller]
    pub fn weaken(&mut self, it: At, to: Cx) -> Tm {
        self.weaken_under(it, 0, to)
    }

    /// The same of a term that stands under so many more variables, which stay innermost.
    #[track_caller]
    pub fn weaken_under(&mut self, it: At, under: u32, to: Cx) -> Tm {
        assert!(
            self.terms.fits(it.tm, it.cx.depth + under),
            "a term names a variable that its context lacks"
        );
        let same = self.is_made_from(to, it.cx);
        assert!(same, "a context that does not extend the term's");
        match to.depth - it.cx.depth {
            0 => it.tm,
            by => self.shifted(it.tm, by, under),
        }
    }

    /// A term of depth `from` at depth `to`: the levels below `fixed` stay, and each other level goes to the term of depth
    /// `to` that `f` gives. None: it names a level for which there is none, or an open blank in it may come to.
    pub fn moved_by(&mut self, t: Tm, depths: [u32; 3], f: &Goes<'_, 'h>) -> Option<Tm> {
        self.moved_so(t, depths, f, [false; 2], None)
    }

    /// The same, but an open blank may stand at such a level; with a memo that is kept, in which the number names the depths
    /// and `f`.
    pub fn moved_with(
        &mut self,
        t: Tm,
        depths: [u32; 3],
        f: &Goes<'_, 'h>,
        kept: (u32, &mut Exact<2>),
    ) -> Option<Tm> {
        self.moved_so(t, depths, f, [false, true], Some(kept))
    }

    /// As `moved_by`, to a place whose depth is not in hand.
    pub fn moved_off(&mut self, t: Tm, from: u32, f: &Goes<'_, 'h>) -> Option<Tm> {
        self.moved_so(t, [from, 0, 0], f, [true, false], None)
    }

    fn moved_so(
        &mut self,
        t: Tm,
        [from, to, fixed]: [u32; 3],
        f: &Goes<'_, 'h>,
        [off, lenient]: [bool; 2],
        kept: Option<(u32, &mut Exact<2>)>,
    ) -> Option<Tm> {
        assert!(
            self.terms.fits(t, from) && fixed <= from.min(to),
            "a term names a variable that its context lacks"
        );
        // (only a term that shares shows that its depth is what it is said to be)
        let loose = off || !self.terms.rooted(t);
        let mut by = Move {
            from,
            to,
            fixed,
            loose,
            lenient,
            stamp: 0,
            f,
        };
        if let Some((stamp, done)) = kept {
            by.stamp = stamp;
            return self.move_under(t, 0, &by, done);
        }
        let mut done = self.reading.memos.pop().unwrap_or_default();
        let new = self.move_under(t, 0, &by, &mut done);
        done.clear();
        self.reading.memos.push(done);
        new
    }

    /// The term with `f` put for each free variable, by its index; `f` gives terms of the new context.
    pub fn substitute(&mut self, t: Tm, f: &dyn Fn(&mut Self, u32) -> Tm) -> Tm {
        let from = self.terms.loose(t);
        let new = self.moved_off(t, from, &|m, l| Some(f(m, from - 1 - l)));
        new.expect("a variable of the term was given no value")
    }

    /// The same where levels go to levels.
    pub fn renamed(
        &mut self,
        t: Tm,
        [from, to]: [u32; 2],
        f: &dyn Fn(u32) -> Option<u32>,
    ) -> Option<Tm> {
        let fixed = (0..from.min(to))
            .find(|&l| f(l) != Some(l))
            .unwrap_or(from.min(to));
        self.moved_by(t, [from, to, fixed], &|m, l| {
            f(l).map(|l| m.out().var(to - 1 - l))
        })
    }

    /// The term in the first `depth` variables of its context. None: it names another.
    pub fn strengthen(&mut self, it: At, depth: u32) -> Option<Tm> {
        self.moved_by(it.tm, [it.cx.depth, depth, depth], &|_, _| None)
    }

    /// A term under `with.len()` more variables than `depth`, at these terms of that depth, the outermost first.
    pub fn put_for(&mut self, t: Tm, depth: u32, with: &[Tm]) -> Tm {
        let depths = [depth + with.len() as u32, depth, depth];
        let put = |_: &mut Self, l: u32| Some(with[(l - depth) as usize]);
        self.moved_by(t, depths, &put)
            .expect("a variable of the term was given no value")
    }

    fn move_under(
        &mut self,
        t: Tm,
        under: u32,
        by: &Move<'_, 'h>,
        done: &mut Exact<2>,
    ) -> Option<Tm> {
        let terms = self.terms;
        if terms.loose(t) <= under && !terms.rooted(t) {
            return Some(t);
        }
        let level = |m: &mut Self, l: u32| match l {
            _ if l < by.fixed => Some(m.out().var(by.to + under - 1 - l)),
            _ if l >= by.from => Some(m.out().var(by.from + under - 1 - l)),
            _ => (by.f)(m, l).map(|it| m.shift(it, under)),
        };
        if let Some(x) = terms.var(t) {
            return level(self, by.from + under - 1 - x);
        }
        let pair = |a: u32, b: u32| u64::from(a) << 32 | u64::from(b);
        let key = [pair(t.0, by.stamp), pair(by.from, under)];
        match done.get(key) {
            0 => {}
            known => return (known != u64::MAX).then_some(Tm(known as u32)),
        }
        self.deeper();
        let new = if let Node::Blank(id) = self.node(t) {
            let place = self.place(t);
            let kept = place.shared.min(by.fixed);
            let mut read = self.bound_from(self.row(id).cx, kept);
            read.retain(|l| self.row(id).dead().binary_search(l).is_err());
            let (mut all, mut lost) = (Vec::new(), Vec::new());
            for l in kept..place.shared {
                let given = self.row(id).guard || read.binary_search(&l).is_ok();
                let new = given.then(|| level(self, l)).flatten();
                lost.extend((given && new.is_none()).then_some(l));
                all.push((1, new));
            }
            for (l, count, x) in place.runs() {
                let new = x.and_then(|x| self.move_under(x, under, by, done));
                lost.extend((x.is_some() && new.is_none()).then_some(l));
                all.push((count, new));
            }
            let named = match self.solution(id) {
                _ if lost.is_empty() => false,
                Some(_) => {
                    let named = self.support(id, !by.lenient);
                    lost.iter().any(|l| named.binary_search(l).is_ok())
                }
                None => !by.lenient && lost.iter().any(|l| read.binary_search(l).is_ok()),
            };
            let dead = |l: &u32| self.row(id).dead().binary_search(l).is_ok();
            let bound = |l: &u32| read.binary_search(l).is_ok() || dead(l);
            for l in Vec::from_iter(lost.iter().copied().filter(|l| !named && bound(l))) {
                self.blanks.short.insert((id, l));
            }
            (!named).then(|| self.node_at(id, kept, if by.loose { 0 } else { by.to + under }, &all))
        } else {
            let new = self.over_kids(t, |m, c, more| m.move_under(c, under + more, by, done));
            new.map(|new| self.reduced(new))
        };
        if new.is_some() || by.stamp == 0 || !terms.hole(t) {
            done.put(key, new.map_or(u64::MAX, |it| it.0.into()));
        }
        new
    }

    /// A text that is put in its place may name that level: a written term may name a let, and what a let computes away.
    fn is_given_at(&self, id: BlankId, level: u32) -> bool {
        self.row(id).guard || self.may_read(id, level)
    }

    pub(crate) fn may_read(&self, id: BlankId, level: u32) -> bool {
        !matches!(
            self.entry_at(self.row(id).cx, level),
            Entry::Let | Entry::Dead
        )
    }

    // Nodes.

    pub fn place(&self, node: Tm) -> Place<'h> {
        let (Node::Blank(id), (prefix, skip, rest)) = (self.node(node), self.terms.placing(node))
        else {
            unreachable!("this term is no blank")
        };
        let home = self.row(id).cx.depth;
        Place {
            terms: self.terms,
            shared: prefix.min(home),
            depth: prefix + skip,
            home,
            rest: if home > prefix { rest } else { &[] },
        }
    }

    /// The node at this depth that shares so many levels, and then gives a term for one level or nothing for some. It shares
    /// more as far as a term IS the variable of its level.
    pub(crate) fn node_at(
        &mut self,
        id: BlankId,
        shared: u32,
        depth: u32,
        at: &[(u32, Option<Tm>)],
    ) -> Tm {
        let var = |x: Option<Tm>| self.terms.var(x?);
        let itself =
            |&(it, l): &(&(u32, Option<Tm>), u32)| l < depth && var(it.1) == Some(depth - 1 - l);
        let more = at.iter().zip(shared..).take_while(itself).count();
        let (shared, mut rest, mut none) = (shared + more as u32, Vec::new(), 0);
        for &(count, x) in at[more..].iter().chain([&(0, Some(Tm(0)))]) {
            let Some(x) = x else {
                none += count;
                continue;
            };
            rest.extend((none > 0).then(|| self.out().mk(Node::Nothing(none))));
            rest.extend((count > 0).then_some(x));
            none = 0;
        }
        self.out().blank(id, shared, depth - shared, &rest)
    }

    /// Its node in a context that was made from its own.
    pub fn blank_node(&mut self, id: BlankId, cx: Cx) -> Tm {
        assert!(
            self.is_made_from(cx, self.row(id).cx),
            "a context that does not extend the blank's"
        );
        self.blank_node_under(id, cx, 0)
    }

    /// The same in one that is like such a context, under so many more variables.
    pub fn blank_node_under(&mut self, id: BlankId, cx: Cx, under: u32) -> Tm {
        let home = self.row(id).cx;
        assert!(
            self.extends(cx, home),
            "a context that does not extend the blank's"
        );
        self.out()
            .blank(id, home.depth, cx.depth + under - home.depth, &[])
    }

    /// Its node with all written out, for each level of its context.
    pub fn blank_at(&mut self, id: BlankId, at: &[Option<Tm>]) -> Tm {
        assert!(at.len() == self.row(id).cx.depth as usize);
        self.node_at(id, 0, 0, &Vec::from_iter(at.iter().map(|&x| (1, x))))
    }

    /// A node that is a number for another task, and no blank of this one.
    pub fn numbered(&mut self, n: u32) -> Tm {
        self.out().blank(BlankId(n), 0, 0, &[])
    }

    /// What a node gives for a level, as a term of its place.
    pub fn entry_of(&mut self, node: Tm, level: u32) -> Option<Tm> {
        let place = self.place(node);
        match place.gives(level) {
            Given::Shared => Some(self.out().var(place.depth - 1 - level)),
            Given::Term(x) => Some(x),
            Given::Nothing => None,
        }
    }

    /// The same node with what it shares written out, but for what is dead.
    pub(crate) fn written_out(&mut self, node: Tm) -> Tm {
        let (Node::Blank(id), (1.., ..)) = (self.node(node), self.terms.placing(node)) else {
            return node;
        };
        let place = self.place(node);
        let entry = |l| {
            (
                1,
                self.is_given_at(id, l)
                    .then(|| self.out().var(place.depth - 1 - l)),
            )
        };
        let mut all = Vec::from_iter((0..place.shared).map(entry));
        all.extend(place.runs().map(|it| (it.1, it.2)));
        self.node_at(id, 0, 0, &all)
    }

    /// Of a node that shares nothing, at this depth, with `f` of each term.
    pub(crate) fn sharing(&mut self, node: Tm, depth: u32, f: impl Fn(&mut Self, Tm) -> Tm) -> Tm {
        let (Node::Blank(id), place) = (self.node(node), self.place(node)) else {
            unreachable!("this term is no blank")
        };
        let all = Vec::from_iter(place.runs().map(|it| (it.1, it.2.map(|x| f(self, x)))));
        self.node_at(id, 0, depth, &all)
    }

    /// The same node under `by` more variables, past the innermost `under`; `kids` have been moved so.
    pub(crate) fn node_weakened(&mut self, node: Tm, by: u32, under: u32, kids: &[Tm]) -> Tm {
        let (Node::Blank(id), (prefix, skip, _)) = (self.node(node), self.terms.placing(node))
        else {
            unreachable!("this term is no blank")
        };
        let inner = (skip..under.min(skip + prefix))
            .rev()
            .map(|x| self.out().var(x));
        let all = [&Vec::from_iter(inner), kids].concat();
        let kept = prefix - under.saturating_sub(skip).min(prefix);
        self.out().blank(id, kept, skip.max(under) + by, &all)
    }

    /// The environment that a node denotes in a frame.
    pub(crate) fn place_in(&mut self, env: Env, node: Tm) -> Scope {
        let place = self.place(node);
        let mut list = self.root_of(env, place.depth, place.shared);
