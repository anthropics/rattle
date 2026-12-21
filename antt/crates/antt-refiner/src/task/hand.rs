// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The task as terms, and its answer as terms of the context.

use super::sight::Named as NamedOutside;
use super::{Arg, Is, Met, Reading};
use crate::told::{blank, meta};
use crate::wait::{Ending, Ends, On, Role, When};
use crate::{Cx, El, Named, Res};
use antt_tree::Finding;
use antt_tree::call::{self, For, Reads, Root, Task};
use antt_tree::finding::parts::ForTheKernel;
use antt_tree::finding::{BlankOrigin, CannotInfer};
use antt_tree::ids::{Ref, Table};
use antt_tree::syntax::{Item, LamBinder, Tm as Text, TmId, Var};
use antt_values::{
    self as values, At, BlankId, Entry, GONE, Level, Machine, Map, Name, Node, Open, Set, Tm, Val,
    View, Writer,
};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// The parameters that stand for an entry's own levels where the kernel is asked about it: above a declaration's, below `NAMED_LEVELS`.
const ASKED: std::ops::Range<u32> = 40_000..56_384;

/// Name, type and the value of a `let`. What cannot be read, and what a face has fixed, is a `let` that nothing names.
type Bound = (Name, Tm, Option<Tm>);

/// A blank with the entries of its context from some level on, over which it is closed.
pub struct Closed {
    pub id: BlankId,
    /// its context when it was handed, or the call's if that is longer
    at: values::Cx,
    /// how many entries it shares with `home`, the context of which its function is a term
    from: u32,
    home: values::Cx,
    binders: Vec<Bound>,
    /// the levels of those that cannot be read
    unread: Vec<u32>,
    /// it stands under no variable, and under no further face or symbol
    plain: bool,
    /// the levels at which it takes an argument
    args: Vec<u32>,
    /// a term of `home`
    ty: Tm,
    /// an instance whose own type was open, be it through a `let`
    open_type: bool,
}

/// What an entry is handed over.
#[derive(Default)]
pub struct Own {
    pub blanks: Vec<Closed>,
    pub levels: Vec<u32>,
    /// those whose types are being read; one whose type leads to itself
    around: Vec<On>,
    ring: Option<On>,
}

impl Own {
    pub fn has(&self, on: On) -> bool {
        match on {
            On::Blank(b) => self.blanks.iter().any(|c| c.id == b),
            On::Level(p) => self.levels.contains(&p),
        }
    }
}

/// What it takes to read a tactic's answer.
#[derive(Default)]
pub struct Handed {
    /// the values of the call's context, and how many
    at: Option<values::Cx>,
    pub open: Vec<Closed>,
    pub levels: Vec<u32>,
    around: Vec<On>,
    ring: Option<On>,
    /// of the call's context
    depth: u32,
    /// how many level parameters the declaration has
    params: u32,
    /// The values of the entries past the context's own: variables that a match has solved, then, from `calls` on, the recursive calls in
    /// the text.
    more: Vec<Tm>,
    calls: usize,
    pub own: Vec<(TmId, Own)>,
    /// the texts that were checked while the task ran
    pub checked: Vec<TmId>,
    /// the last of those holds a hole, so the task has ended there
    pub met_a_hole: Cell<bool>,
    /// the task has ended at a text in which a call was refused that a row goes past
    pub undone: Cell<bool>,
    /// the levels that have no type, and what was found since that names one
    bare: Vec<u32>,
    pub over_bare: RefCell<Vec<Tm>>,
    /// the task's steps where it last asked whether to begin anew
    pub spent: Cell<u64>,
    /// without the hypotheses that nothing names
    pub lean: bool,
    /// the task may not go through them; it has asked to
    pub barred: bool,
    pub wanted: Cell<bool>,
    /// the `let`s whose values were open
    lets: Vec<u32>,
    /// the `let`s that are handed as variables because their terms wait
    pub withheld: Vec<u32>,
    /// `withheld`, and the `let`s whose values are or hold holes
    pub to_come: Vec<u32>,
    /// a type names a `let` of a hole
    pub hides_a_hole: bool,
    /// a hole is a part of the value of a `let` that no type names
    pub shows_a_hole: bool,
    /// after a no the task is made again without that value, or is to wait for the hole that a type names
    pub asks_again: bool,
    /// the tactic has asked what follows a no
    pub was_told: Cell<bool>,
}

/// Which `let`s a task gets as variables, with no value.
#[derive(Clone, Copy)]
pub enum Holes {
    /// each whose value is a hole
    Whole,
    /// each whose value is a hole, if no type names it
    Shown,
    /// as `Whole`, and each whose value holds a hole, if no type names it
    Hidden,
}

impl Closed {
    pub fn has_an_open_type(&self, el: &El) -> bool {
        self.open_type && el.m.terms.hole(self.ty)
    }

    pub fn blank(&self) -> BlankId {
        self.id
    }
}

impl Handed {
    /// How many entries the task has past the context's own.
    pub fn entries_past(&self) -> usize {
        self.more.len()
    }

    /// Notes the term if it names a level that has no type.
    pub fn hears_of(&self, el: &mut El, found: Tm) {
        let mut named = vec![false; self.depth as usize];
        el.needs(found, self.depth, &mut named);
        if self.bare.iter().any(|&l| named[l as usize]) {
            self.over_bare.borrow_mut().push(found);
        }
    }

    /// The blank of this number: those that are open, then the own ones.
    pub fn numbered(&self, k: u32) -> &Closed {
        let mut all = (self.open.iter()).chain(self.own.iter().flat_map(|it| &it.1.blanks));
        all.nth(k as usize).expect("a blank of the task")
    }
}

/// How a term of the context is written.
struct Plan<'p> {
    /// None: as a term of the context still, with further parameters for the own levels
    handed: Option<&'p Handed>,
    own: &'p Own,
    /// how many of the own blanks are bound
    bound: u32,
    /// the calls that are written as their entries
    calls: Vec<Tm>,
    done: Map<(Tm, u32), Tm>,
    /// a blank that is named before it is bound
    lost: Option<On>,
}

/// A reading as terms of the context.
pub(super) struct Seen {
    pub own: Own,
    tm: Tm,
    ty: Tm,
}

impl El<'_, '_> {
    pub(super) fn nothing(&mut self) -> (Tm, Option<Tm>) {
        let [zero, one] = [0, 1].map(|n| self.m.level_nat(n));
        (self.mk(Node::Type(one)), Some(self.mk(Node::Type(zero))))
    }

    /// The names of the entries, by level.
    fn entry_names(&self, cx: Cx, depth: u32) -> Vec<Name> {
        let mut names = vec![(Name(0), false); depth as usize];
        for (var, named, name) in self.names_of(cx) {
            if let Named::Level(l) = named
                && let Some(it @ (_, false)) = names.get_mut(l as usize)
            {
                *it = (name, var.is_some());
            }
        }
        names.into_iter().map(|it| it.0).collect()
    }

    fn over_binders(&mut self, all: &[Bound], t: Tm, lam: bool) -> Tm {
        (all.iter().rev()).fold(t, |t, &(x, a, value)| match value {
            Some(value) => self.m.out().let_in(x, a, value, t),
            None if lam => {
                let binder = self.binder_for(a);
                self.m.out().lam(x, binder, t)
            }
            None => self.m.out().pi(x, a, t),
        })
    }

    /// The entries of `k` from a level on, with the names of `cx`.
    /// An entry that names one of `but`, or an entry that cannot be read, cannot be read.
    /// Returns the levels of all that cannot.
    fn telescope(
        &mut self,
        cx: Cx,
        k: values::Cx,
        from: u32,
        but: &[On],
    ) -> (Vec<Bound>, Vec<u32>) {
        let (names, mut unread) = (self.entry_names(cx, k.depth), Vec::new());
        let mut gone = Vec::new();
        let entry = |l: u32| {
            let (outer, kind) = (self.m.outer(k, l), self.m.entry_at(k, l));
            if let Entry::Proof | Entry::Fixed | Entry::Dead = kind {
                let (ty, value) = self.nothing();
                gone.push(l);
                return (Name(0), ty, value);
            }
            let (ty, value) = (self.m.type_at(k, l), self.m.value_at(k, l));
            // (a solution that holds a hole may read more than its context has)
            let mut reads = |v| self.m.read(&values::Ren::own(outer), v).is_ok();
            let has_a_term = !self.sketch || reads(ty) && (kind != Entry::Let || reads(value));
            let (mut ty, mut value) = match kind {
                _ if !has_a_term => {
                    let (ty, value) = self.nothing();
                    unread.push(l);
                    return (Name(0), ty, value);
                }
                Entry::Var | Entry::Dim | Entry::Cof => (self.m.quote(outer, ty), None),
                _ => (self.m.quote(outer, ty), Some(self.m.quote(outer, value))),
            };
            let (mut open, both) = (Vec::new(), [ty].into_iter().chain(value));
            both.clone().for_each(|t| self.all_open(t, &mut open));
            let mut named = vec![
                false;
                if gone.len() + unread.len() > 0 {
                    l as usize
                } else {
                    0
                }
            ];
            (both
                .filter(|_| !named.is_empty())
                .collect::<Vec<_>>()
                .into_iter())
            .for_each(|t| self.name_levels(t, l, &mut named));
            if open.iter().any(|on| but.contains(on))
                || gone.iter().chain(&unread).any(|&at| named[at as usize])
            {
                unread.push(l);
                (ty, value) = self.nothing();
            }
            (names[l as usize], ty, value)
        };
        let all = (from..k.depth).map(entry).collect();
        (all, [gone, unread].concat())
    }

    /// How many entries the two share, if neither extends the other: a part of a solution has its binders in the place of the call's
    /// last entries, where the whole did not see those.
    pub(super) fn parts_from(&self, k: values::Cx, call: values::Cx) -> Option<u32> {
        let shares = |&n: &u32| self.m.binders_of(k, n) == self.m.binders_of(call, n);
        let most = k.depth.min(call.depth);
        (0..=most).rev().find(shares).filter(|&n| n < most)
    }

    /// Over all its context, or over what that has beyond `call`. `around`: it, and the blanks whose types lead to it.
    fn closed(&mut self, id: BlankId, call: Option<Cx>, around: &[On]) -> Closed {
        let k = self.m.row(id).cx;
        let home = call.map_or_else(|| self.m.outer(k, 0), |it| it.k);
        let from = self.parts_from(k, home).unwrap_or(home.depth);
        let assumed = |cx| (self.ambient(cx).assumed, self.ambient(cx).unfolded);
        let as_there = call.map(assumed) == Some(assumed(self.origin(id).cx));
        let (cx, ty) = (self.origin(id).cx, self.m.row(id).ty);
        let (binders, unread) = self.telescope(cx, k, from, around);
        let args = (from..).zip(&binders).filter(|it| it.1.2.is_none());
        let bound = |l| matches!(self.m.entry_at(k, l), Entry::Var | Entry::Dim | Entry::Cof);
        let lets = !(from..k.depth).any(bound);
        let in_a_case = (from..cx.depth()).any(|l| self.m.entry_at(cx.k, l) == Entry::Dead);
        let lets = lets && !(in_a_case && self.m.is_pretype(k.depth, ty));
        let at = call.filter(|_| k.depth < from).map_or(k, |it| it.k);
        let mut open = Vec::new();
        if self.role(id) == Role::Instance {
            let mut bare = at;
            bare.lets = Val::NONE;
            let ty = self.m.quote(bare, ty);
            self.all_open(ty, &mut open);
        }
        let ty = self.m.quote(at, ty);
        let (tm, cx) = (
            self.over_binders(&binders, ty, false),
            self.m.outer(at, from),
        );
        let ty = self.m.weaken(At { tm, cx }, home);
        Closed {
            open_type: !open.is_empty(),
            id,
            at,
            from,
            home,
            plain: lets && as_there,
            args: args.map(|it| it.0).collect(),
            ty,
            binders,
            unread,
        }
    }

    /// Its solution is whole, and names a variable for which it was handed no argument.
    pub(super) fn names_what_it_lacks(&mut self, c: &Closed) -> bool {
        let (it, depth) = (self.m.blank(c.id, c.at.env), c.at.depth);
        c.unread.iter().any(|&l| {
            if let Entry::Proof | Entry::Fixed | Entry::Dead = self.m.entry_at(c.at, l) {
                return false;
            }
            let t = self.m.quote(c.at, it);
            let t = self.m.zonk(c.at, t);
            !self.m.terms.hole(t) && self.m.terms.mentions(t, depth - 1 - l, depth - l)
        })
    }

    /// The blank, or its solution, as the function of the arguments with which it was handed.
    pub(super) fn as_a_function(&mut self, c: &Closed) -> Tm {
        let f = self.at_a_place(c, Vec::new(), (None, c.home.depth));
        let both = |m: &mut Machine| {
            let applied = m.eval_in(c.home.env, f);
            let args = Vec::from_iter(c.args.iter().map(|&l| m.value_at(c.at, l)));
            [m.apps(applied, args), m.blank(c.id, c.at.env)]
        };
        if c.unread.is_empty() {
            let depth = c.at.depth.max(c.home.depth);
            (self.m).audit("a blank as a function", depth, Val::NONE, both, &[f]);
        }
        f
    }

    /// That function at these arguments, in a context of this depth, which may extend the call's.
    fn at_a_place(
        &mut self,
        c: &Closed,
        mut args: Vec<Tm>,
        (call, depth): (Option<values::Cx>, u32),
    ) -> Tm {
        let lacks = c.args.get(args.len()..).unwrap_or_default();
        let depth = depth + lacks.len() as u32;
        args.iter_mut()
            .for_each(|a| *a = self.m.shift(*a, lacks.len() as u32));
        args.extend((0..lacks.len() as u32).rev().map(|x| self.m.out().var(x)));
        let (mut given, mut with) = (args.into_iter(), Vec::new());
        let there = |el: &mut Self, with: &[Tm], l: u32, v: Val| {
            let t = el.m.quote(el.m.outer(c.at, l), v);
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            (el.m.moved_by(t, [l, depth, c.from], &put))
                .expect("a variable of the term was given no value")
        };
        for l in c.from..c.at.depth {
            let known = !c.unread.contains(&l) || self.m.entry_at(c.at, l) == Entry::Fixed;
            let it = match c.args.contains(&l) {
                true => given.next().expect("an argument for each place"),
                false if self.stands_as_it_was(c, call, &with, depth) => {
                    self.m.out().var(depth - 1 - l)
                }
                false if known => {
                    let v = self.m.value_at(c.at, l);
                    there(self, &with, l, v)
                }
                false => self.mk(Node::Star),
            };
            with.push(it);
        }
        // (a text that waited is handed as it is written)
        let waited = call.is_none() && self.role(c.id) == Role::StandIn && !self.is_open(c.id);
        let written = (waited && c.unread.is_empty()).then(|| {
            let node = self.m.blank_node_under(c.id, c.at, 0);
            let t = self.m.zonk(c.at, node);
            let put = |_: &mut Machine, l: u32| Some(with[(l - c.from) as usize]);
            let t = Some(t).filter(|&t| !self.m.terms.hole(t))?;
            self.m.moved_by(t, [c.at.depth, depth, c.from], &put)
        });
        let it = self.m.blank(c.id, c.at.env);
        let t = (written.flatten()).unwrap_or_else(|| there(self, &with, c.at.depth, it));
        let t = self.m.out().app(t, given.as_slice());
        let t = self.m.reduced(t);
        lacks.iter().rev().fold(t, |t, &l| {
            let (x, a, _) = c.binders[(l - c.from) as usize];
            let binder = self.binder_for(a);
            self.m.out().lam(x, binder, t)
        })
    }

    /// The next entry is one of the call's context, and all before it are given as themselves.
    fn stands_as_it_was(
        &mut self,
        c: &Closed,
        call: Option<values::Cx>,
        with: &[Tm],
        depth: u32,
    ) -> bool {
        let l = with.len() as u32;
        let itself = |(at, &it): (u32, &Tm)| self.m.terms.var(it) == Some(depth - 1 - at);
        call.is_some_and(|k| {
            c.from == 0
                && l < k.depth
                && (0..).zip(with).all(itself)
                && self.m.binders_of(k, l + 1) == self.m.binders_of(c.at, l + 1)
        })
    }

    /// The value of a blank that is the function `f`, a term under the first entries of `cx`.
    pub(super) fn at_its_arguments(&mut self, cx: Cx, c: &Closed, f: Tm) -> Val {
        let mut f = self.m.eval_in(self.m.outer(cx.k, c.home.depth).env, f);
        if !c.plain && c.home.depth > 0 {
            let cx = self.with_values(cx, self.m.outer(cx.k, c.from));
            let there = self.with_values(cx, c.at);
            let faces = self.faces_since(cx, there);
            f = self.m.subst(f, faces);
        }
        let args = Vec::from_iter(c.args.iter().map(|&l| self.m.value_at(c.at, l)));
        self.m.apps(f, args)
    }

    fn own_in(
        &mut self,
        met: &Met,
        it: &Reading,
        named: &NamedOutside,
        t: Tm,
        own: &mut Own,
        seen: &mut Set<On>,
    ) {
        self.m.meter.probe();
        let mut found = Vec::new();
        self.all_open(t, &mut found);
        for on in found {
            own.ring = own.ring.or(own.around.contains(&on).then_some(on));
            if !seen.insert(on) || self.comes_from_outside(it, named, on).is_some() {
                continue;
            }
            match on {
                On::Level(p) => own.levels.push(p),
                On::Blank(b) if !self.made_in(it.entry, b) => {}
                On::Blank(b) => {
                    own.around.push(on);
                    let c = self.closed(b, Some(met.cx), &own.around);
                    for t in self.call_behind(b).into_iter().chain([c.ty]) {
                        self.own_in(met, it, named, t, own, seen);
                    }
                    own.around.pop();
                    let mut names = Vec::new();
                    if self.hangs_on_a_hole(on) {
                        self.all_open(c.ty, &mut names);
                        names.retain(|&on| own.has(on));
                    }
                    if !(self.hangs_on_a_hole(on) && names.is_empty()) {
                        own.blanks.push(c);
                    }
                }
            }
        }
    }

    /// The `let`s that would hide what is open, each with its value as a term of the context.
    fn open_lets(&mut self, cx: Cx) -> Rc<[(u32, Tm)]> {
        let (k, mut all) = (cx.k, Vec::new());
        if self.nothing_open() {
            return Rc::default();
        }
        let key = Some((k, self.m.moves()));
        if self.tasks.open_lets.0 == key && !self.sketch {
            return self.tasks.open_lets.1.clone();
        }
        let (kinds, values) = (
            self.m.entries_at(k, 0..k.depth),
            self.m.entries_from(k.env.list, 0),
        );
        for (l, (kind, value)) in (0..).zip(kinds.into_iter().zip(values)) {
            if kind == Entry::Let && self.m.open_in(value) != Open::Nothing {
                let mut open = Vec::new();
                self.open_in_value(value, &mut open);
                if !self.is_unknown(value) && open.into_iter().any(|on| !self.hangs_on_a_hole(on)) {
                    let it = self.showing_all(&all, self.m.outer(k, l), k, value);
                    all.push((l, it));
                }
            }
        }
        self.tasks.open_lets = (key, all.into());
        self.tasks.open_lets.1.clone()
    }

    /// The levels that a term of this depth names; of the blanks for which `but` holds, not those that they share with the context.
    fn each_level(&mut self, t: Tm, depth: u32, but: &dyn Fn(BlankId) -> bool) -> Vec<u32> {
        let (mut work, mut seen, mut all) = (vec![(t, 0)], Set::default(), Vec::new());
        while let Some((t, under)) = work.pop() {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            self.m.meter.walk(1);
            match self.m.node(t) {
                Node::Var(x) => all.push(depth + under - 1 - x),
                Node::Blank(id) => {
                    let place = self.m.place(t);
                    all.extend((0..place.shared.min(depth)).filter(|_| !but(id)));
                    work.extend(place.terms().map(|x| (x.1, under)));
                }
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
            }
        }
        all
    }

    /// A value of the context `cx` as a term of `to`, which extends it, with the values of these `let`s for their variables.
    fn showing_all(&mut self, lets: &[(u32, Tm)], cx: values::Cx, to: values::Cx, v: Val) -> Tm {
        let t = self.read_before(cx, to, v);
        self.with_these_lets(lets, to, t)
    }

    fn with_these_lets(&mut self, lets: &[(u32, Tm)], k: values::Cx, t: Tm) -> Tm {
        let n = k.depth;
        let at = |l: u32| lets.binary_search_by_key(&l, |it| it.0);
        let put = |m: &mut Machine, l: u32| match at(l) {
            Ok(k) => Some(lets[k].1),
            Err(_) => Some(m.out().var(n - 1 - l)),
        };
        // (a blank is handed without the `let`s around it)
        let names =
            |el: &mut Self| (el.each_level(t, n, &|_| true).into_iter()).any(|l| at(l).is_ok());
        match lets.first().filter(|_| names(self)) {
            Some(first) => (self.m.moved_by(t, [n, n, first.0], &put))
                .expect("a variable of the term was given no value"),
            None => t,
        }
    }

    /// A term of the call's context with the values, as they are now, of the `let`s that the task knows as open.
    pub(super) fn as_now_known(&mut self, h: &Handed, cx: Cx, t: Tm) -> Tm {
        let (k, mut lets) = (cx.k, Vec::new());
        for &l in &h.lets {
            let value = self.m.value_at(k, l);
            let it = self.showing_all(&lets, self.m.outer(k, l), k, value);
            lets.push((l, it));
        }
        self.with_these_lets(&lets, k, t)
    }

    /// The last entry is a `let` of this term, which is handed as it is: to read its value may be to compute it.
    pub fn note_written_let(&mut self, cx: Cx, value: At) {
        if self.tree.calls() > 0 {
            (self.tasks.lets).insert(self.m.binders_of(cx.k, cx.depth()), value);
        }
    }

    /// As the texts of the definitions show, with nothing computed.
    fn is_a_path_type(&mut self, k: values::Cx, ty: Val) -> bool {
        let ty = self.m.open(ty);
        let mut d = match self.m.view(ty) {
            View::Call(d, ..) => d,
            it => return matches!(it, View::Ext(..)),
        };
        loop {
            let body = self.m.body_text(d, k.held());
            let head = body.map(|t| self.m.terms.head_of(self.m.terms.lams(t).1));
            match head.map(|t| self.m.node(t)) {
                Some(Node::Def(next, _)) => d = next,
                it => return matches!(it, Some(Node::Ext(..))),
            }
        }
    }

    fn holds_a_hole(&mut self, v: Val) -> bool {
        let mut open = Vec::new();
        if self.holes_met() > 0 {
            self.open_in_value(v, &mut open);
        }
        (open.into_iter()).any(|on| matches!(on, On::Blank(b) if self.role(b) == Role::Hole))
    }

    /// The `let`s whose values are holes where they stand, by level.
    fn lets_of_holes(&mut self, k: values::Cx) -> Vec<(u32, BlankId)> {
        let depth = if self.sketch { k.depth } else { 0 };
        let its = |l| {
            let (mut before, v) = (self.m.outer(k, l), self.m.value_at(k, l));
            before.lets = Val::NONE;
            (self.m.entry_at(k, l) == Entry::Let && self.role_of(v)? == Role::Hole).then_some(())?;
            let t = self.m.read(&values::Ren::own(before), v).ok()?;
            Some((l, where_it_stands(self.m, t, l)?))
        };
        (0..depth).filter_map(its).collect()
    }

    /// Such a hole is written by its `let`, also where a solution has brought it.
    fn by_their_lets(&mut self, lets: &[(u32, BlankId)], k: values::Cx, t: Tm) -> Tm {
        let mut open = Vec::new();
        if !lets.is_empty() {
            self.all_open(t, &mut open);
        }
        if !lets.iter().any(|it| open.contains(&On::Blank(it.1))) {
            return t;
        }
        self.m.rewrite(t, &mut |m, t, under| {
            let Some(b) = where_it_stands(m, t, k.depth + under) else {
                return (!m.terms.hole(t)).then_some(t);
            };
            let its = lets.iter().rfind(|it| it.1 == b)?.0;
            Some(m.out().var(k.depth + under - 1 - its))
        })
    }

    /// Nothing is known of the value but its type: its `let` is handed as a variable.
    fn is_unknown(&mut self, v: Val) -> bool {
        v.meta() && matches!(self.role_of(v), Some(Role::Hole | Role::StandIn))
    }

    pub(super) fn seen(&mut self, met: &Met, it: &Reading, named: &NamedOutside) -> Seen {
        let lets = match it.subject || met.tactic(self).matches {
            true => self.open_lets(met.cx),
            false => Rc::default(),
        };
        let (k, tm) = (met.cx.k, self.computed_ahead(met.cx, it.tm));
        let tm = self.m.zonk(k, tm);
        let ty = self.showing_all(&lets, k, k, it.ty);
        let (mut own, both) = (Own::default(), self.mk(Node::The(tm, ty)));
        if !it.subject {
            self.own_in(met, it, named, both, &mut own, &mut Set::default());
        }
        Seen { own, tm, ty }
    }

    /// What is asked of the call's text before its task is made.
    pub(super) fn entries_end(&mut self, met: &Met, when: When) -> Res {
        if when == When::Last {
            self.last_words_inside(met)?;
        }
        for arg in &met.args {
            if let Arg::Subject(it) = arg
                && it.may_be_open()
            {
                let marks = [it.from, it.to, self.mark()];
                self.horizon_between(marks, Ends::AnEntry(Ending::Text))?;
            }
        }
        let matches = met.tactic(self).matches;
        let why = match (matches, met.tactic(self).asks_for_its_goal) {
            (true, true) => Ending::Matching,
            (true, false) => Ending::Joining,
            _ => Ending::Bound,
        };
        for it in met.listed().flat_map(|it| it.is.readings()) {
            if it.may_be_open() && !it.subject {
                let marks = [it.from, it.to, self.mark()];
                self.horizon_between(marks, Ends::AnEntry(why))?;
            }
            if !(matches || self.is_gone_past(met) || self.goes_into_no_term(met))
                && let Some((open, own)) = self.hinders_binding(met, it, false)
            {
                let recursion = own.then(|| self.left_to_the_tactic(met)).flatten();
                return Err(recursion.unwrap_or_else(|| self.is_not_determined(it.text, open)));
            }
        }
        Ok(())
    }

    pub(super) fn is_not_determined(&self, text: TmId, open: On) -> Finding {
        self.mentions_what_is_open(ForTheKernel::Entry, text, open)
    }

    pub(crate) fn mentions_what_is_open(
        &self,
        what: ForTheKernel,
        text: TmId,
        open: On,
    ) -> Finding {
        let waits = |&on: &On| match on {
            On::Blank(b) if self.role(b) == Role::StandIn => self.waits_for(b)?.first().copied(),
            _ => None,
        };
        let mut seen = Set::default();
        let chain = std::iter::successors(Some(open), waits).take_while(|&on| seen.insert(on));
        let last = chain.last().expect("the first");
        let through = match open {
            On::Blank(b) if last != open => Some(blank(b)),
            _ => None,
        };
        let open = meta(last);
        let no = CannotInfer::TermForTheKernelMentionsSomethingOpen {
            what,
            open,
            through,
        };
        no.at(self.tree.at(text)).about(open)
    }

    /// What is open in the entry's term beside arguments of its own, and levels of its own that a type shows; and whether it is the
    /// entry's own.
    /// `dropped`: it goes into no term, so a call in it need give none.
    pub(super) fn hinders_binding(
        &mut self,
        met: &Met,
        it: &Reading,
        dropped: bool,
    ) -> Option<(On, bool)> {
        if self.nothing_open() {
            return None;
        }
        if it.subject {
            let ty = self.read_anew(met.cx, it.ty);
            let open = self.first_open(ty)?;
            return Some((open, !self.is_older(it.from, open)));
        }
        let named = self.named_outside(met);
        let seen = self.seen(met, it, &named);
        let (mut all, mut typed) = (Vec::new(), Vec::new());
        (seen.own.blanks.iter()).for_each(|c| self.all_open(c.ty, &mut all));
        typed.extend(&all);
        self.all_open(seen.ty, &mut typed);
        self.all_open(seen.tm, &mut all);
        // (a hole in what goes into no term holds nothing up, nor does what is left to it)
        let mut owed = Vec::new();
        self.open_in_what_is_owed(met, it, &mut owed);
        owed.retain(|&on| !(self.sketch && self.is_left_to_a_hole(on)));
        all.extend(owed);
        // (an entry is no function of its blanks if it holds a form or a binder's type that goes, or has met something open outside)
        let declared = self.ambient(met.cx).declared_type;
        let apart = |t| match self.tree[t] {
            Text::Lam(all, _) => {
                declared && (self.tree[all].iter()).any(|it| matches!(it, LamBinder::Typed(..)))
            }
            it => matches!(it, Text::Unfold(..)),
        };
        if let Some(c) = seen.own.blanks.first()
            && (it.met_open.get()
                || self.find_text(it.text, apart).is_some()
                || self.a_blank_under_a_binder_names(met, it, &seen.own))
        {
            return Some((On::Blank(c.id), true));
        }
        let function = met.tactic(self).reads == Reads::OfTheRest;
        // (a tactic that rewrites takes a `where` function by its name)
        let rewrites = self.sketch && met.tactic(self).asks_for_its_goal;
        if let (true, Text::Where(_)) = (rewrites, self.tree[it.text]) {
            all.retain(|&on| !(self.is_older(met.begun, on) && self.is_left_to_a_hole(on)));
        }
        // (a level of which an equation waits cannot be any level)
        let waiting = self.still_waiting(it.from).into_iter();
        let tied = Vec::from_iter(waiting.filter(|it| it.0.is_err()).flat_map(|it| it.3));
        let sees = |el: &Self, cx| el.ambient(cx).instances;
        let apart = |el: &Self, b| sees(el, el.origin(b).cx) != sees(el, met.cx);
        let more = |&on: &On| match on {
            On::Level(_) if tied.contains(&on) => true,
            On::Blank(b) if self.hangs_on_a_hole(on) => {
                seen.own.has(on) || function && self.made_in(it.entry, b)
            }
            On::Blank(b) if self.role(b) == Role::StandIn => {
                !(dropped && self.tasks.in_vain.contains_key(&b))
            }
            // (the task looks up where the call stands)
            On::Blank(b) if self.role(b) == Role::Instance && apart(self, b) => true,
            On::Blank(b) => (seen.own.blanks.iter()).all(|c| c.id != b || !c.plain),
            On::Level(p) => !(seen.own.has(on) && typed.contains(&on)) || self.is_written_above(p),
        };
        let open = all.into_iter().find(more)?;
        Some((open, seen.own.has(open)))
    }

    /// A `_` in the type of a binder, under another of the entry, has been solved by way of these blanks.
    fn a_blank_under_a_binder_names(&mut self, met: &Met, it: &Reading, own: &Own) -> bool {
        let (tree, mut types, mut seen) = (self.tree, Vec::new(), Set::default());
        tree.walk(it.text, |t| {
            if let Text::Lam(all, _) = tree[t] {
                types.extend(tree[all].iter().filter_map(|it| match *it {
                    LamBinder::Typed(_, ty) | LamBinder::Pattern(_, Some(ty)) => Some(ty),
                    _ => None,
                }));
            }
            seen.insert(t)
        });
        let mut in_types = Set::default();
        (types.into_iter()).for_each(|ty| tree.walk(ty, |t| in_types.insert(t)));
        let all = (it.from.blanks..self.mark().blanks).filter(|_| !in_types.is_empty());
        all.map(BlankId).any(|b| {
            let (origin, mut open) = (self.origin(b), Vec::new());
            let k = origin.cx.k;
            if origin.what == BlankOrigin::Written
                && origin.text.is_some_and(|t| in_types.contains(&t))
                && self.made_in(it.entry, b)
                && (met.cx.depth()..k.depth).any(|l| self.m.entry_at(k, l) == Entry::Var)
                && let Some(v) = self.m.solution(b)
            {
                self.open_in_value(v, &mut open);
            }
            open.into_iter().any(|on| own.has(on))
        })
    }

    /// What is open in the term and is not among `own` is handed as open.
    fn open_from(&mut self, h: &mut Handed, own: &Own, t: Tm, seen: &mut Set<On>) {
        self.m.meter.probe();
        let mut found = Vec::new();
        self.all_open(t, &mut found);
        for on in found.into_iter().rev() {
            h.ring = h.ring.or(h.around.contains(&on).then_some(on));
            match on {
                _ if own.has(on) || !seen.insert(on) => {}
                On::Level(p) => h.levels.push(p),
                On::Blank(b) => {
                    h.around.push(on);
                    let c = self.closed(b, None, &h.around);
                    self.open_from(h, &Own::default(), c.ty, seen);
                    h.around.pop();
                    h.open.push(c);
                }
            }
        }
    }

    pub(super) fn level_by(&mut self, l: Level, f: impl Fn(u32) -> Option<u32>) -> Level {
        let l = self.with_bounds(l);
        let pairs = self.m.terms.level_pairs(l);
        let pairs = Vec::from_iter(pairs.filter_map(|(p, k)| Some((f(p)?, k))));
        self.m.level(self.m.terms.level_constant(l), pairs)
    }

    /// A universe or a reference with `f` of each level parameter; where it gives none, 0.
    fn with_levels(&mut self, t: Tm, f: impl Fn(u32) -> Option<u32>) -> Option<Tm> {
        if let Node::Type(l) = self.m.node(t) {
            let l = self.level_by(l, f);
            return Some(self.mk(Node::Type(l)));
        }
        let ls = self.m.terms.levels(self.m.terms.levels_at(t)?);
        let ls = Vec::from_iter(ls.iter().map(|&l| self.level_by(l, &f)));
        let ls = self.m.levels(&ls);
        Some(self.m.at_levels(t, ls))
    }

    /// The levels over which these terms are bound follow the `declared` ones. Returns how many they are.
    pub fn over_their_levels(&mut self, terms: &mut [Tm], declared: u32) -> u32 {
        let mut all = Vec::new();
        let mut level = |m: &mut Machine, l: Level| {
            let place = |(p, k): (u32, u64)| match all.iter().position(|&it| it == p) {
                _ if !ASKED.contains(&p) => (p, k),
                Some(at) => (declared + at as u32, k),
                None => {
                    all.push(p);
                    (declared + all.len() as u32 - 1, k)
                }
            };
            let pairs = Vec::from_iter(m.terms.level_pairs(l).map(place));
            m.level(m.terms.level_constant(l), pairs)
        };
        for t in terms.iter_mut().filter(|_| self.tree.calls() > 0) {
            *t = self.m.rewrite(*t, &mut |m, t, _| match m.node(t) {
                _ if m.terms.flags(t) & values::LEVEL == 0 => Some(t),
                Node::Type(l) => {
                    let l = level(m, l);
                    Some(m.out().mk(Node::Type(l)))
                }
                _ => {
                    let ls = m.terms.levels(m.terms.levels_at(t)?);
                    let ls = Vec::from_iter(ls.iter().map(|&l| level(m, l)));
                    let ls = m.levels(&ls);
                    Some(m.at_levels(t, ls))
                }
            });
        }
