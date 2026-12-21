// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An entry at a place or a statement: what its arguments are, held to their types before anything is computed with them.

use super::laws::{Kind, Law, Link, Relations, stages, written_binder};
use crate::matcher::{Binds, HeldBack, LooksUp};
use crate::tc::Tc;
use crate::written::{How, Written};
use antt_values::{At, Binder, Cx, Level, Map, Name, Set, Tm, Val, View};

/// How many choices of levels that stand under binders are tried.
const GUESSES: usize = 4;

/// What lasts for a call.
pub struct Call<'l> {
    pub laws: &'l [Law],
    relations: &'l Relations,
    written: Written,
    typed: Map<Val, Val>,
    /// its `wanted` is raised if a fit at the recursive call that a fired clause has left was refused
    pub fired: HeldBack,
    /// an instance was looked up in vain
    pub missed: bool,
}

/// An instance of a listed law: its head with levels chosen, and a value for each argument.
pub struct Instance {
    pub law: usize,
    pub head: Tm,
    ty: Val,
    pub values: Vec<Val>,
    pub types: Vec<Val>,
    pub end: Val,
    /// The premises that are to be proved. Each has for its value a variable of `inner`, which `end` may name where that computes away.
    pub open: Vec<usize>,
    inner: Cx,
    /// the instances that were looked up
    looked_up: Vec<usize>,
}

/// Why an entry that fits in shape does not apply.
pub enum Unfit {
    NotShown(usize),
    OfAnotherType(usize),
    /// a level is not found, or it states something else than is wanted
    Untold,
}

/// A premise that is to be proved by rewriting one of its sides, under the binders that have been entered.
pub struct Wanted<'w> {
    pub of: &'w Instance,
    pub premise: usize,
    /// the argument that is its other side
    pub far: usize,
    pub bound: &'w [Val],
    pub names: &'w [Name],
    /// the premise with the old side at both ends
    pub statement: Val,
}

/// A part of a goal that a rule or congruence may rewrite.
pub struct Site<'w> {
    pub cx: Cx,
    pub old: Val,
    pub ty: Val,
    /// it is the right side of what is wanted
    pub back: bool,
    pub wanted: Wanted<'w>,
}

/// A rewriting of one part: the new part, and the proof that relates it to the old one.
#[derive(Clone, Copy)]
pub struct Step {
    pub new: Val,
    pub proof: Tm,
    pub states: Val,
}

/// An entry with terms for its arguments.
pub type Applied = (Instance, Vec<Tm>);

/// Whether what is open in the value stands bare, applied, or under constructors and records. For any other value the call waits.
fn is_open_in_sight(tc: &mut Tc, v: Val) -> bool {
    let (mut todo, mut seen) = (vec![v], Set::default());
    while let Some(v) = todo.pop() {
        if !v.meta() || !seen.insert(v) {
            continue;
        }
        let v = tc.m.force(v);
        match tc.m.view(v) {
            View::Con(_, parts) | View::Rec(_, parts) => todo.extend(parts.iter()),
            View::Blank(..) => {}
            View::App(f, _) if matches!(tc.m.view(f), View::Blank(..)) => {}
            _ if tc.m.first_open(v).is_some() => return false,
            _ => {}
        }
    }
    true
}

/// Whether `v` has the type, and what is open in it is in sight. For what a step has built; what a match proposes goes through `holds`.
pub fn is_of(tc: &mut Tc, cx: Cx, v: Val, ty: Val) -> bool {
    is_open_in_sight(tc, v) && tc.is_of(cx, v, ty)
}

fn abstracted(tc: &mut Tc, names: &[Name], body: Tm) -> Tm {
    (names.iter().rev()).fold(body, |t, &x| tc.m.out().lam(x, Binder::Term, t))
}

/// What a function type ends in at these arguments.
fn beneath(tc: &mut Tc, ty: Val, bound: &[Val]) -> Option<Val> {
    let next = |ty, &x| tc.term_pi(ty).map(|it| tc.m.pi_cod(it.1, x));
    bound.iter().try_fold(ty, next)
}

impl Instance {
    fn of(law: usize, head: Tm, ty: Val, cx: Cx) -> Instance {
        Instance {
            law,
            head,
            ty,
            values: Vec::new(),
            types: Vec::new(),
            end: ty,
            open: Vec::new(),
            inner: cx,
            looked_up: Vec::new(),
        }
    }

    fn leaves(&mut self, tc: &mut Tc, k: usize, dom: Val) -> Val {
        let (inner, proof) = tc.m.assume(self.inner, dom);
        self.open.push(k);
        self.inner = inner;
        proof
    }

    fn takes(&mut self, tc: &mut Tc, (dom, pi): (Val, Val), v: Val) {
        self.values.push(v);
        self.types.push(dom);
        self.end = tc.m.pi_cod(pi, v);
    }

    /// With each value written as it stands.
    pub fn applied(self, tc: &mut Tc, cx: Cx) -> Applied {
        let both = self.values.iter().zip(&self.types);
        let args = both.map(|(&v, &ty)| tc.m.quote_at(cx, v, ty)).collect();
        (self, args)
    }
}

/// What is known of an entry's arguments and levels while they are sought.
#[derive(Clone)]
pub struct Notes<'l> {
    law: &'l Law,
    b: Binds,
    /// how many notes have had their types read
    read: usize,
    guesses: Vec<(u32, Level)>,
}

impl<'l> Notes<'l> {
    pub fn of(law: &'l Law) -> Self {
        Notes {
            law,
            b: Binds::default(),
            read: 0,
            guesses: Vec::new(),
        }
    }

    pub fn value(&self, k: usize) -> Option<Val> {
        self.b.of(self.law.vars[k].key)
    }

    pub fn forget(&mut self, k: usize) {
        let had = self.b.terms.len();
        self.b.terms.retain(|it| it.0 != self.law.vars[k].key);
        self.read -= had - self.b.terms.len();
    }

    pub fn note(&mut self, k: usize, v: Val) {
        self.b.terms.push((self.law.vars[k].key, v));
    }

    /// The links of which just one end is noted, each with whether that is the right one. Until a part is rewritten, its other end is the same.
    pub fn parts(&mut self) -> Vec<(Link, bool)> {
        let part = |&link: &Link| {
            let [left, right] = link.ends.map(|k| self.value(k).is_some());
            (left != right).then_some((link, right))
        };
        let parts = Vec::from_iter(self.law.links.iter().filter_map(part));
        for (link, back) in &parts {
            let [near, far] = link.ends_from(*back);
            if let (Some(v), None) = (self.value(near), self.value(far)) {
                self.note(far, v);
            }
        }
        parts
    }

    /// Whether an argument has no note that is neither among these nor an instance.
    pub fn lack_more_than(&self, these: &[usize]) -> bool {
        let aside = |k| these.contains(&k) || self.law.is_an_instance(k);
        (0..self.law.vars.len()).any(|k| !aside(k) && self.value(k).is_none())
    }

    /// Each argument and level is found, but for premises that are to be proved and the ends of links.
    fn is_whole(&self) -> bool {
        let linked = |k| self.law.links.iter().any(|it| it.ends.contains(&k));
        let found = |k| self.law.is_proved(k) || linked(k) || self.value(k).is_some();
        (0..self.law.vars.len()).all(found) && self.b.has_each_of(&self.law.function.levels)
    }

    /// What pairs tell, if all of them fit; then those of them that have binders unread.
    fn reads(
        &mut self,
        tc: &mut Tc,
        cx: Cx,
        mut pairs: Vec<(Val, Val)>,
        types: bool,
    ) -> Option<Vec<(Val, Val)>> {
        let (mut more, mut fit) = (self.b.clone(), true);
        more.in_a_type = types;
        pairs.retain(|&pair| {
            more.unread = false;
            fit = fit && tc.instance(cx, self.law.pattern(), pair, &mut more);
            more.unread
        });
        (more.in_a_type, more.unread) = (false, self.b.unread);
        fit.then(|| self.b = more).map(|()| pairs)
    }

    /// The type of the next note against its argument's, if the value tells one. None: all have been read.
    fn next_type_fits(&mut self, tc: &mut Tc, cx: Cx) -> Option<bool> {
        let &(key, v) = self.b.terms.get(self.read)?;
        self.read += 1;
        let var = self.law.vars.iter().find(|it| it.key == key)?;
        let its = tc.type_in(cx, v);
        Some(its.is_none_or(|its| self.reads(tc, cx, vec![(var.ty, its)], true).is_some()))
    }

    fn by_types(&mut self, tc: &mut Tc, cx: Cx) {
        while !self.is_whole() && self.next_type_fits(tc, cx).is_some() {}
    }

    /// What stands before the sides, at each unfolding at which both apply one relation; then what shows under binders there, of which the
    /// levels are guesses. None if it differs.
    fn by_what_is_wanted(&mut self, tc: &mut Tc, cx: Cx, wanted: Val) -> Option<()> {
        let (own, mut unread) = (stages(tc, self.law.end.whole), Vec::new());
        for there in stages(tc, wanted) {
            for here in own.iter().filter(|it| it.is_like(&there)) {
                if self.is_whole() {
                    return Some(());
                }
                let pairs = here.beside(tc, &there);
                match self.reads(tc, cx, pairs, false) {
                    Some(more) => unread.extend(more),
                    None => (here.head != there.head).then_some(())?,
                }
                self.by_types(tc, cx);
            }
        }
        for pair in unread {
            if self.is_whole() {
                break;
            }
            let (terms, levels, misfit) = tc.beneath(cx, self.law.pattern(), pair, &self.b);
            if !misfit {
                self.b.terms.extend(terms);
                self.guesses.extend(levels);
                self.by_types(tc, cx);
            }
        }
        Some(())
    }

    /// The levels that are noted, or that joins show; and whether these are all.
    pub fn levels(&self, tc: &mut Tc, cx: Cx) -> (Vec<(u32, Level)>, bool) {
        let function = &self.law.function;
        let known = match self.b.has_each_of(&function.levels) {
            true => self.b.levels.clone(),
            false => (self.b).levels_at_last(tc, cx, function.ty, &function.levels, &[]),
        };
