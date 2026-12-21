























































                false => names,
                r = rows[r as usize].outer;
                self.of_var[x.ix()] = r;
                self.of_var[x.ix()] = row.hides;
                true => (self.names).push(names, None, it.named, it.hint, (it.depth, it.binds)),
            "the values do not extend the context that is named"
            (a, b) = (named(rows[a as usize].outer), named(rows[b as usize].outer));
            .collect()
            .filter_map(|r| self.names.rows[r as usize].var)
            .last()
            .map_or(cx.names, |&r| self.names.rows[r as usize].outer);
            .names
            .push(cx.names, Some(x), named, hint, (cx.depth(), false));
            _ => inner,
            _ => None,
            assert!(depth <= cx.depth() && fits(tm) && fits(ty));
            binds,
            binds: false,
            binds: false,
            Called::Hint(_) => None,
            Called::Hint(name) => name,
            Called::Var(x) => self.name(self.tree[x].name),
            Called::Var(x) => Some(x),
            Cx { names, ..cx }
            depth,
            depth: 0,
            depth: cx.depth(),
            hides,
            hides: 0,
            hides: 0,
            hint,
            hint: Name(0),
            hint: Name(0),
            if let Some(x) = row.var {
            if let Some(x) = self.rows[r as usize].var {
            last = self.names.rows[last as usize].outer;
            let fits = |t| self.m.terms.fits(t, depth);
            let it = self.names.rows[r as usize];
            let names = self.names.tells(cx, Telling::NoEntry(x));
            let row = self.rows[self.laid.pop().expect("a row") as usize];
            match it.binds || it.var.is_none() {
            named,
            named,
            named: Named::Level(0),
            Named::Level(l) => Some(l),
            Named::Term { tm, depth, .. } => terms.var(tm).map(|x| depth - 1 - x),
            names = self.names.rows[names as usize].outer;
            outer,
            outer: 0,
            outer: cx.names,
            place,
            place: 0,
            place: self.rows[cx.names as usize].place + 1,
            r
            r = self.rows[r as usize].hides;
            return cx;
            return None;
            self.hover(inner, || crate::hover::Noted::Bound(x));
            self.laid.push(r);
            self.lay_anew(at);
            self.m.extends(k, shared),
            self.m.under(cx.k, s),
            self.names.tells(cx, Telling::Face(s)),
            Some(x) if self.tree[x].instance => self.a_candidate(inner, cx.depth()),
            var,
            var: None,
            var: None,
            Vec::from_iter(std::iter::successors(Some(at), up).take_while(|&r| !self.is_laid(r)));
            while r != 0 && rows[r as usize].var.is_none() {
            }
            }
            }
            }
        &mut self,
        &mut self,
        &self.tellings[number as usize]
        ([self.names, self.ambient], self.k.env.list)
        (depth, binds): (u32, bool),
        (r != 0).then(|| self.rows[r as usize].named)
        (r.outer, r.var, r.named, r.hint)
        (self.entered(cx, k, called), x)
        (self.entered(cx, k, called), x)
        );
        );
        // (a type that is read back from here shows its value, without the `let`s of its text)
        a == b
        ambient: 0,
        assert!(
        assert!(self.names.depth_at(cx.names) <= cx.depth());
        assert!(within, "a term is moved out of its binders");
        at
        bound
        change(&mut it);
        computed.unwrap_or_else(|| self.m.quote_at(cx.k, v, ty))
        Cx { ambient, ..cx }
        Cx { k, names, ..cx }
        Cx { k, names, ..cx }
        Cx { names, ..cx }
        Cx { names, ..cx }
        Cx { names, ..cx }
        Cx { names, ..cx }
        cx: Cx,
        Cx::EMPTY
        for r in new.into_iter().rev() {
        found?
        here.in_a_form || here.in_where || self.lifts.for_a_twin
        hint: Name,
        if !self.is_laid(at) {
        if !self.tree.marks(e).has(Marks::GUEST) || self.ambient(cx).guest {
        if let (true, Some(x)) = (self.mode.hovers, var) {
        if let Named::Term { tm, ty, depth } = named {
        it.depth - u32::from(it.binds)
        k: antt_values::Cx,
        k: values::Cx::empty(values::Lenv::NONE),
        let (hint, level) = (self.binder_name(called), Named::Level(cx.depth()));
        let (k, names) = (
        let (k, x) = self.m.assume(cx.k, ty);
        let (k, x) = self.m.assume_so(cx.k, ty, true);
        let (mut a, mut b) = (named(a.names), named(b.names));
        let (mut r, place) = (self.of_var[x.ix()], self.rows[at as usize].place);
        let [inner, outer] = [to.names, last].map(|r| self.names.rows[r as usize].place);
        let again = |names, &r: &u32| {
        let ambient = self.names.ambients.len() as u32 - 1;
        let at = self.rows.len() as u32;
        let bound = self.bind(cx, called, ty);
        let computed = self.computed_for_a_form(cx, cx.k, v, ty);
        let cx = m.outer(here, depth);
        let cx = self.mark_cx(cx, Mark::Guest(e));
        let first = (cx.names != 0).then(|| rows[cx.names as usize]);
        let found = self.infers_by_value(cx).then(|| self.computed(k, v, ty));
        let here = &self.names.ambients[cx.ambient as usize];
        let hides = var.map_or(0, |x| std::mem::replace(&mut self.of_var[x.ix()], at));
        let hint = self.name(self.tree[x].name);
        let inner = Cx { k, names, ..cx };
        let it = self.rows[at as usize];
        let k = self.m.define(cx.k, ty, value);
        let mut it = self.ambient(cx);
        let mut last = from.names;
        let mut names = cx.names;
        let named = Named::Told(self.tellings.len() as u32);
        let named = |mut r: u32| {
        let Named::Term { tm, ty, depth } = self else {
        let names = rows.iter().rev().fold(outer, again);
        let names = self
        let names = self.names.push(cx.names, var, level, hint, (k.depth, true));
        let names = self.names.tells(cx, Telling::Mark(mark));
        let names = self.names.tells(cx, Telling::OfALeaf(mark, at));
        let new =
        let none = Row {
        let outer = rows
        let place = self.rows[outer as usize].place + 1;
        let r = self.rows[at as usize];
        let rows = &self.names.rows;
        let rows = &self.names.rows;
        let rows = Vec::from_iter(std::iter::successors(Some(cx.names), up).take_while(since));
        let shared = self.m.outer(cx.k, cx.depth().min(k.depth));
        let since = std::iter::successors(Some(cx.names), up).take_while(|&r| r != outer.names);
        let since = |&r: &u32| self.names.rows[r as usize].depth > depth;
        let these = these.iter().filter(|_| self.tells());
        let ty = self.m.open(ty);
        let ty = self.m.open(ty);
        let up = |&r: &u32| Some(self.names.rows[r as usize].outer);
        let up = |&r: &u32| Some(self.names.rows[r as usize].outer);
        let up = |&r: &u32| Some(self.rows[r as usize].outer);
        let up = |r: &Row| (r.outer != 0).then(|| rows[r.outer as usize]);
        let var = match called {
        let within = outer <= inner && self.names.is_laid(last);
        match called {
        match self {
        match var {
        named: Named,
        names: 0,
        outer: u32,
        self.ambients.clear();
        self.ambients.push(root);
        self.cut(place as usize);
        self.cut(self.rows[at as usize].place as usize + 1 - new.len());
        self.entered(cx, k, called)
        self.k.depth
        self.k.depth - 1 - level
        self.laid.clear();
        self.laid.get(self.rows[at as usize].place as usize) == Some(&at)
        self.laid.push(0);
        self.laid.push(at);
        self.lay(at);
        self.lay(outer);
        self.lifts.for_a_form = false;
        self.lifts.for_a_form = self.ambient(cx).in_a_form;
        self.m.eval_in(cx.k.env, t)
        self.m.later_in(cx.k.env, t)
        self.m.weaken(values::At { tm, cx: from.k }, to.k)
        self.names
        self.names.ambients.push(it);
        self.names.ambients[cx.ambient as usize]
        self.names.find(cx.names, x)
        self.names.lay(to.names);
        self.names.rows[bound.0.names as usize].hint = hint;
        self.of_var.clear();
        self.of_var.resize(vars, 0);
        self.quote_at(cx, v, Val::NONE)
        self.rows.clear();
        self.rows.len() as u32 - 1
        self.rows.push(none);
        self.rows.push(Row {
        self.rows.push(Row {
        self.rows[at as usize].depth
        self.tellings.clear();
        self.tellings.push((cx.k, it));
        self.with_ambient(cx, |it| it.guest = true)
        since
        Some([tm, ty].map(|tm| values::At { tm, cx }))
        std::iter::successors(first, up).map(|r| (r.var, r.named, r.hint))
        ty: Val,
        v: Val,
        var: Option<Var>,
        Vec::from_iter(these).into_iter().fold(cx, |cx, &x| {
        while a != b && a != 0 && b != 0 && rows[a as usize].var == rows[b as usize].var {
        while last != 0 && !self.names.rows[last as usize].binds {
        while self.laid.len() > len {
        while self.names.rows[names as usize].depth > k.depth {
        while self.rows[r as usize].place > place {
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
        })
        });
        });
        };
        };
        };
        };
        };
    #[inline]
    #[inline]
    ) -> Option<Tm> {
    ) -> u32 {
    /// `bind`, of a binder that may be written `_`: it is shown by `hint`.
    /// A `let`. The value's check has held.
    /// a name of a clause that is copied stands for a value with parts
    /// a signature, a shared parameter's type, a `data` or `record` declaration (s4 §4.4)
    /// A term and its type over the first `depth` entries, with no binder of its own: a pattern's variable that a match has solved.
    /// A term of the context `from` in one that extends it.
    /// a written name that hides others and has no entry
    /// how many cases hid their subject's name before the recursive call in whose arguments the text stands
    /// how many entries there are after it
    /// How many entries there are before it.
    /// how the members of the group and the `where` functions in scope are read (decl.rs, lift.rs)
    /// in a term that was read for a host
    /// in the text of an `unfold … in` that is lifted
    /// in the value of a `let` or of a `where` function; in a `where` block
    /// it makes the last of them
    /// its place in the chain, from 1
    /// no name: what is told of the context here, by its number
    /// None: nothing has bound it on the way here.
    /// of the leaf of that number, whose terms are worked out when it is told
    /// one more than the innermost copy of a local case around (levels.rs)
    /// one more than the list of hypotheses that no text names here (hole.rs)
    /// one more than the list of variables around the value whose fields are to be strict (seal.rs)
    /// one more than the local form in whose case the text stands
    /// one more than the number of the block whose parameters are read; else 0
    /// One more variable of this type, or of 𝕀, 𝔽 or a proof sort.
    /// out of the text's reach: the subject's name in a case of an `elim` with no motive, by the case's number (matches/)
    /// The arguments of a form's constant do not go by the spelling of what is inferred.
    /// the clause in whose statement's context it is read then; 0: where the leaf read it
    /// The context for the text `e`.
    /// The context in which goals and refusals tell that these variables have no entry.
    /// The context in which the names that were bound from this depth on are out of the text's reach.
    /// The context under one clause of a cofibration, or under more symbols.
    /// The context with a mark for goals and refusals.
    /// the entry of this level
    /// the faces that were assumed (face.rs)
    /// The index here of the entry of this level.
    /// the innermost candidate variable for look-ups (look.rs)
    /// The kernel's name of a binder.
    /// the leaf of a match whose body the text is; whether it is read the second time, for the check of clauses
    /// The level of the entry, if the name stands for one.
    /// the match whose recursive calls are served here (matches/)
    /// the name that an `open` line opens, which each use reads again
    /// The names of `cx`, as far as they reach, over other values for its entries, for fewer or for more.
    /// The names, the innermost first.
    /// the one in which the innermost `where` function stands
    /// the row further out that names the same variable
    /// The row of this number: the one before it, and what it says.
    /// The same variable as when this context last got one of this type so.
    /// the symbols that are assumed (seal.rs)
    /// The term and the type for which the name stands. Its row lies in the chain of `here`, so the first `depth` entries are those under
    /// the terms of a `use` line: a look-up takes no private or generated instance
    /// the text is read once more, for a later name that shares it (seal.rs); 0: it is not
    /// The two have bound the same written variables since they parted.
    /// The value, or a cell for it.
    /// The variable stands for this from here on; no entry is made.
    /// The written variables that `cx` names beyond `outer`, which it extends.
    /// Two contexts with one key are one.
    /// What is inferred here may decide the arguments of a form's constant, which do not go by its spelling.
    /// what tactics' calls go by (task/)
    /// which cases the catch-alls around cover here (seal.rs)
    /// which it was bound.
    /// which reading of the innermost `where` function this is: copies of a clause and branches of a face read it again
    /// whose level parameters are in scope
    ambient: u32,
    ambients: Vec<Ambient>,
    binds: bool,
    depth: u32,
    Face(Subst),
    fn cut(&mut self, len: usize) {
    fn entered(&mut self, cx: Cx, k: values::Cx, called: Called) -> Cx {
    fn find(&mut self, at: u32, x: Var) -> Option<Named> {
    fn is_laid(&self, at: u32) -> bool {
    fn lay(&mut self, at: u32) {
    fn lay_anew(&mut self, at: u32) {
    fn push(
    fn tells(&mut self, cx: Cx, it: Telling) -> u32 {
    hides: u32,
    Hint(Name),
    hint: Name,
    laid: Vec<u32>,
    Level(u32),
    Mark(Mark<Tm>),
    named: Named,
    names: u32,
    NoEntry(Var),
    of_var: Vec<u32>,
    OfALeaf(Mark<Tm>, u32),
    outer: u32,
    place: u32,
    pub again: u32,
    pub assumed: u32,
    pub calls: u32,
    pub case: u32,
    pub case_outside: u32,
    pub compared: u32,
    pub const EMPTY: Cx = Cx {
    pub copied: u32,
    pub copy: u32,
    pub decl: DeclId,
    pub declared_type: bool,
    pub fn ambient(&self, cx: Cx) -> Ambient {
    pub fn arrived(&mut self, cx: Cx, e: TmId) -> Cx {
    pub fn begin(&mut self, vars: usize, root: Ambient) {
    pub fn bind(&mut self, cx: Cx, called: Called, ty: Val) -> (Cx, Val) {
    pub fn bind_again(&mut self, cx: Cx, called: Called, ty: Val) -> (Cx, Val) {
    pub fn bind_shown(&mut self, cx: Cx, called: Called, hint: Name, ty: Val) -> (Cx, Val) {
    pub fn binder_name(&mut self, called: Called) -> Name {
    pub fn blind_from(&mut self, cx: Cx, depth: u32) -> Cx {
    pub fn computed_for_a_form(
    pub fn define(&mut self, cx: Cx, called: Called, ty: Val, value: Val) -> Cx {
    pub fn depth(self) -> u32 {
    pub fn depth_at(&self, at: u32) -> u32 {
    pub fn depth_before(&self, at: u32) -> u32 {
    pub fn empty_cx(&mut self) -> Cx {
    pub fn entry(self, terms: &values::term::Terms) -> Option<u32> {
    pub fn eval(&mut self, cx: Cx, t: Tm) -> Val {
    pub fn face(&mut self, cx: Cx, s: Subst) -> Cx {
    pub fn index(self, level: u32) -> u32 {
    pub fn infers_by_value(&self, cx: Cx) -> bool {
    pub fn key(self) -> ([u32; 2], Val) {
    pub fn last_row(self) -> u32 {
    pub fn later(&mut self, cx: Cx, t: Tm) -> Val {
    pub fn mark_a_leaf(&mut self, cx: Cx, mark: Mark<Tm>, at: u32) -> Cx {
    pub fn mark_cx(&mut self, cx: Cx, mark: Mark<Tm>) -> Cx {
    pub fn named(&mut self, cx: Cx, x: Var) -> Option<Named> {
    pub fn named_alike(&self, a: Cx, b: Cx) -> bool {
    pub fn named_since(&self, cx: Cx, outer: Cx) -> Vec<Var> {
    pub fn names_of(&self, cx: Cx) -> impl Iterator<Item = (Option<Var>, Named, Name)> {
    pub fn quote(&mut self, cx: Cx, v: Val) -> Tm {
    pub fn quote_at(&mut self, cx: Cx, v: Val, ty: Val) -> Tm {
    pub fn rename(&mut self, cx: Cx, x: Var, named: Named) -> Cx {
    pub fn row(&self, at: u32) -> (u32, Option<Var>, Named, Name) {
    pub fn telling(&self, number: u32) -> &(values::Cx, Telling) {
    pub fn weaken(&mut self, tm: Tm, from: Cx, to: Cx) -> Tm {
    pub fn with_ambient(&mut self, cx: Cx, change: impl FnOnce(&mut Ambient)) -> Cx {
    pub fn with_no_entry(&mut self, cx: Cx, these: &[Var]) -> Cx {
    pub fn with_values(&mut self, cx: Cx, k: values::Cx) -> Cx {
    pub fn written(self, m: &mut values::Machine, here: values::Cx) -> Option<[values::At; 2]> {
    pub form: u32,
    pub guest: bool,
    pub header: u32,
    pub in_a_form: bool,
    pub in_a_value: bool,
    pub in_where: bool,
    pub instances: u32,
    pub k: values::Cx,
    pub leaf: u32,
    pub listing: bool,
    pub members: u32,
    pub opens_a_name: bool,
    pub parameters: u32,
    pub reading: u32,
    pub second: bool,
    pub serving: u32,
    pub split: bool,
    pub there: u32,
    pub unfolded: u32,
    pub unnamed: u32,
    rows: Vec<Row>,
    Subject(u32),
    tellings: Vec<(values::Cx, Telling)>,
    Term { tm: Tm, ty: Tm, depth: u32 },
    Told(u32),
    Var(Var),
    var: Option<Var>,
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
    }
    }
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Contexts: the values' own, with what the text's names stand for and what holds for the text that is read.
/// A context. It is persistent: a problem that waits keeps its own. A variable's place is its level.
/// For goals and refusals alone, with the values' context before it.
/// The chains of names. One chain is laid out, so that a walk down a text finds each name at once.
/// What a binder is called: by the text, or by a name that no text can use.
/// What a written variable stands for.
/// What holds for a stretch of text. A rule that changes it gives the text beneath a context with the new one.
impl Cx {
impl Cx {
impl El<'_, '_> {
impl Named {
impl Names {
pub enum Called {
pub enum Named {
pub enum Telling {
pub struct Ambient {
pub struct Cx {
pub struct Names {
struct Row {
use antt_tree::finding::Mark;
use antt_tree::syntax::{DeclId, Marks, TmId, Var};
use antt_values as values;
use antt_values::{Name, Subst, Tm, Val};
use crate::El;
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
