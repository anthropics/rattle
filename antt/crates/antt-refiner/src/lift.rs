// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is closed over its context: `where` functions, shared parts, questions about dropped text (s4 §4.12, §4.16).

use crate::items::{Body, Question};
use crate::wait::{Ends, Mark as Since, On, Role as Blanks, Speaks, Until};
use crate::{Cx, El, Named, Out, Res, told};
use antt_tree::finding::parts::ReadAgain;
use antt_tree::finding::{
    Aside, CannotInfer, DependsOnUnadmitted, LevelOrigin, Meta, NotYetSupported, Thing,
};
use antt_tree::made::{About, Ask, Opened, Role};
use antt_tree::names::{Made, where_bound};
use antt_tree::syntax::{DeclId, DeclKind, List, Origin, Tm as Text};
use antt_tree::{Finding, Place, looks};
use antt_values::At;
use antt_values::level::FIRST_BLANK;
use antt_values::term::FUZZY;
use antt_values::{self as values, BlankId, DefId, Entry, Name, Node, SymId, Tm, Val};
use std::collections::BinaryHeap;

/// A field's label, its row, and the fixity of the nearest line through which it was found.
pub type Projected = (
    Name,
    Option<antt_tree::Item>,
    Option<antt_tree::rows::Fixity>,
);

#[derive(Default)]
pub struct State {
    /// what stands for a form that cannot be lifted yet, with the form's type and term
    pub forms_that_wait: Vec<(BlankId, [Tm; 2])>,
    /// what stands for a call in a type that is not yet made, and whose text is names alone; if names share it, where their type began
    pub calls_that_wait: Vec<(BlankId, antt_tree::syntax::TmId, Option<Since>)>,
    /// what stands for a term that waits no longer than the type around it is read
    pub end_with_their_type: Vec<(BlankId, antt_tree::syntax::TmId, crate::seal::AtTheEnd)>,
    /// the calls and forms that were read, each with the text at whose end it would stop waiting
    pub read_in_a_type: Vec<(antt_tree::syntax::TmId, u32)>,
    /// what constructors and sections in types have not said, where, and why their text is read again
    pub unsaid: Vec<(On, Thing, Place, Option<ReadAgain>)>,
    /// where a constructor last stated its type
    pub stating_in: Option<Cx>,
    /// how many texts with such an end were begun, and the numbers of those that are being read
    pub begun: u32,
    pub unended: Vec<u32>,
    /// the name under which `where` functions are lifted
    pub path: String,
    /// what the last `open` line names
    pub opened: Option<Vec<Opened>>,
    /// while one is read, the projections
    pub steps: Option<Vec<Projected>>,
    /// that is what the run was made for
    pub answered: bool,
    /// the fields that each line has named
    pub lines: Vec<(DeclId, Vec<Option<antt_tree::Item>>)>,
    /// in a sketch, where the body of each `where` function began and ended
    bodies: Vec<[Since; 2]>,
    /// what was open in a term that a compiled match has left out
    left_out: Option<On>,
    /// how often a `where` function was read
    readings: u32,
    helpers: Vec<(u32, Helper)>,
    /// for each of them the first of the run in which each follows the one before; their places by declaration
    runs: Vec<u32>,
    places_of: values::Map<DeclId, Vec<u32>>,
    /// the heads of all that was lifted, in order
    pub heads: Vec<Tm>,
    /// the places in `heads` of `where` functions
    wheres: values::Map<DefId, usize>,
    /// the same of calls' terms and shared parts, in a group that holds a form
    called: values::Map<DefId, usize>,
    /// the places in `heads` of `where` functions that solutions hold written out, by the term
    written_out: values::Map<Tm, usize>,
    /// the places in `heads` of shared parts, by type and term
    parts: values::Map<[Tm; 2], usize>,
    /// the names of `where` functions, and of each the numbers of its repetitions
    names: Vec<String>,
    repetitions: values::Map<String, Vec<u32>>,
    /// how many shared parts, and terms of calls, have names
    shared: [u32; 2],
    /// the blanks that are written as calls, with their terms
    solutions: Vec<(BlankId, At)>,
    /// the terms that have waited in the text of a form, as they were built
    pub waited: values::Map<BlankId, At>,
    stamps: values::Map<[u64; 5], u32>,
    /// what is computed now is for a form, which names no `where` function
    pub for_a_form: bool,
    /// the text in hand is that of a twin or `use` line that a form may name
    pub for_a_twin: bool,
    /// the text in hand is a statement, whose body may rule the twin out
    pub states: bool,
    pub forms: crate::seal::Forms,
    owed: Vec<Owed>,
}

/// A `where` function, at the variables of its clause: a term and its type in the context of its block.
#[derive(Clone, Copy)]
pub struct Helper {
    pub decl: DeclId,
    pub tm: Tm,
    pub ty: Tm,
    pub cx: Cx,
    pub skeleton: u32,
}

/// The term with what `done` has for its closed parts. No variable moves.
fn with_closed(m: &mut values::Machine, t: Tm, done: &mut values::Map<Tm, Tm>) -> Tm {
    if let Some(&known) = done.get(&t) {
        return known;
    }
    m.deeper();
    let kids = m.terms.children(t);
    let new = Vec::from_iter(kids.iter().map(|&it| with_closed(m, it, done)));
    let new = if new == kids {
        t
    } else {
        m.out().remake(t, &new)
    };
    done.insert(t, new);
    new
}

/// Text that is in no term: a type, or a term with its type.
pub struct Owed {
    cx: Cx,
    tm: Tm,
    ty: Option<Tm>,
    at: Place,
    /// something was open where it was read
    kept: bool,
}

impl Owed {
    pub fn parts(&self) -> (Cx, Tm, Option<Tm>, Place) {
        (self.cx, self.tm, self.ty, self.at)
    }
}

#[derive(Clone, Copy)]
pub struct Mark {
    put: looks::Mark,
    /// of names, heads, lines and solutions
    lists: [usize; 4],
    shared: [u32; 2],
    forms: crate::seal::FormsMark,
    owed: usize,
    read: usize,
    mentioned: usize,
    own: usize,
    made: usize,
}

/// What keeps a term from being closed.
#[derive(Clone, Copy)]
pub enum Unclosed {
    Open(On),
    /// it names the entry of this level, which a match has left behind
    Dead(u32),
}

/// The entries of a context that some terms need, as a telescope of their own.
pub struct Closing {
    /// name and type, and the value of a `let`
    binders: Vec<(Name, Tm, Option<Tm>)>,
    /// what the closed term is applied to, in the context
    pub args: Vec<Tm>,
    /// the new level of each entry
    to: values::Map<u32, u32>,
    depth: u32,
    env: values::Scope,
    /// no variable was given a value
    as_it_is: bool,
    /// those of which the first binders are proofs
    symbols: Vec<SymId>,
    /// the terms, solutions put in, in the context
    pub terms: Vec<Tm>,
}

impl Closing {
    /// The terms that follow stand where more symbols hold.
    pub fn stands_in(&mut self, inner: Cx) {
        self.env = inner.k.env;
    }

    pub fn levels(&self) -> Vec<u32> {
        self.to.sorted().into_iter().map(|it| *it.0).collect()
    }

    pub fn keeps(&self, level: u32) -> bool {
        self.to.contains_key(&level)
    }
}

impl El<'_, '_> {
    pub fn lifts_mark(&mut self) -> Mark {
        Mark {
            put: self.looks.mark(),
            mentioned: self.items.mentioned,
            own: self.items.own.len(),
            lists: [
                self.lifts.names.len(),
                self.lifts.heads.len(),
                self.lifts.lines.len(),
                self.lifts.solutions.len(),
            ],
            shared: self.lifts.shared,
            forms: self.lifts.forms.mark(),
            owed: self.lifts.owed.len(),
            read: self.lifts.read_in_a_type.len(),
            made: self.told.made.len(),
        }
    }

    /// What was put, named and owed since the mark is withdrawn.
    pub fn lifts_back_to(&mut self, mark: Mark) {
        self.looks.back_to(mark.put);
        self.items.mentioned = mark.mentioned;
        self.items.writer.mentions.truncate(mark.mentioned);
        for k in mark.made..self.told.made.len() {
            self.m.stays_open(self.told.made[k].0);
        }
        (self.items.withdrawn).extend(self.items.own.drain(mark.own..));
        // (what an inner mark withdrew may name these)
        (self.told.withdrawn).splice(..0, self.told.made.drain(mark.made..));
        for name in self.lifts.names.drain(mark.lists[0]..) {
            (self.lifts.repetitions.get_mut(&name)).map(Vec::pop);
        }
        self.lifts.heads.truncate(mark.lists[1]);
        self.lifts.stamps.clear();
        self.lifts.wheres.retain(|_, k| *k < mark.lists[1]);
        self.lifts.called.retain(|_, k| *k < mark.lists[1]);
        self.lifts.written_out.retain(|_, k| *k < mark.lists[1]);
        self.lifts.parts.retain(|_, k| *k < mark.lists[1]);
        self.lifts.lines.truncate(mark.lists[2]);
        let respelled = self.lifts.solutions.split_off(mark.lists[3]);
        for &(b, term) in respelled.iter().rev() {
            self.m.respell(b, term);
        }
        if !respelled.is_empty() {
            self.m.forget_spellings();
        }
        self.lifts.shared = mark.shared;
        self.lifts.forms.back_to(mark.forms);
        self.lifts.owed.truncate(mark.owed);
        self.lifts.read_in_a_type.truncate(mark.read);
    }

    /// The same; but what was put stays if the type that is to stand names some of it.
    pub fn lifts_back_to_but_for(&mut self, ty: Tm, mark: Mark) {
        let made = &self.items.own[mark.own..];
        let is_new = |it: Node| matches!(it, Node::Def(d, _) if made.iter().any(|it| it.0 == d));
        match values::data::any_node(self.m.terms, ty, &mut Default::default(), is_new) {
            true => self.lifts.owed.truncate(mark.owed),
            false => self.lifts_back_to(mark),
        }
    }

    pub fn lifted_so_far(&self) -> usize {
        self.lifts.heads.len()
    }

    pub fn has_lifted_nothing(&self) -> bool {
        self.lifts.heads.is_empty() && self.no_form_is_read()
    }

    /// The free variables of a term that holds no blank.
    pub fn free_in(&self, t: Tm) -> Vec<u32> {
        let terms = self.m.terms;
        if terms.flags(t) & FUZZY != 0 {
            return terms.all_free(t);
        }
        let (mask, near) = (terms.mask(t), 0..terms.loose(t).min(63));
        let far = if mask >> 63 == 1 {
            terms.far(t).expect("listed")
        } else {
            &[]
        };
        near.filter(|x| mask >> x & 1 == 1)
            .chain(far.iter().copied())
            .collect()
    }

    fn left_open(&mut self, t: Tm) -> Option<On> {
        (self.m.first_in_term(t)).map(|it| it.map_or_else(On::Level, On::Blank))
    }

    /// A blank that was given up, in a term in which nothing is open.
    fn given_up_in(&self, mut t: Tm) -> Option<BlankId> {
        while self.m.terms.hole(t) {
            if let Node::Blank(b) = self.m.node(t) {
                return Some(b);
            }
            t = (self.m.terms.kids(t).map(|it| it.0)).find(|&it| self.m.terms.hole(it))?;
        }
        None
    }

    /// `bare`: it names no `let`.
    fn closed_reading(&mut self, mut k: values::Cx, v: Val, bare: bool) -> Result<Tm, Unclosed> {
        if bare {
            k.lets = Val::NONE;
        }
        let t = self.m.quote(k, v);
        self.left_open(t)
            .map_or(Ok(t), |on| Err(Unclosed::Open(on)))
    }

    /// The value with the values of `let`s, and all computed but calls (of what is not a name for a tactic's term or a shared part nor, for a form, a `where` function), and coercions and compositions that stand by themselves in what is no data type.
    /// None: it holds a hole, computing has left a part without its type, or it is a closed part of a twin's statement and takes long.
    pub fn computed(&mut self, mut k: values::Cx, v: Val, ty: Val) -> Option<Tm> {
        const FOR_A_TWIN: u64 = 1 << 16;
        k.lets = Val::NONE;
        if self.sketch && self.m.open_in(v) == values::Open::Terms {
            let mut open = Vec::new();
            self.open_in_value(v, &mut open);
            let hole = |&on: &On| matches!(on, On::Blank(b) if self.role(b) == Blanks::Hole);
            (!open.iter().any(hole)).then_some(())?;
        }
        // (what names no variable decides no twin's parameters)
        let closed = |el: &mut Self| {
            let t = el.m.quote_at(k, v, ty);
            !el.m.terms.hole(t) && el.m.terms.loose(t) == 0
        };
        match self.lifts.states && !self.lifts.for_a_form && closed(self) {
            true => {
                values::view::within(self, |el| el.m, FOR_A_TWIN, |el| el.all_computed(k, v, ty))?
            }
            false => self.all_computed(k, v, ty),
        }
    }

    fn all_computed(&mut self, k: values::Cx, v: Val, ty: Val) -> Option<Tm> {
        let (way, stamp) = (values::Way::Normal, self.stamp_of_the_computed(k));
        // (what a form takes turns on shares of the steps)
        let anywhere = match self.group_holds_a_form() {
            true => 0,
            false => self.stamp_of_the_computed(self.m.outer(k, 0)),
        };
        let wheres = self.lifts.for_a_form.then(|| self.lifts.wheres.sorted());
        let through = wheres.into_iter().flatten();
        let through = through.chain(self.lifts.called.sorted());
        let through = through.map(|it| *it.0).collect();
        let mut by = values::Ren {
            way,
            stamp,
            anywhere,
            through,
            at_data: true,
            ..values::Ren::own(k)
        };
        let t = self.m.read_at(&by, v, ty, k.depth).ok()?;
        let mut t = self.m.as_computed(t);
        if self.lifts.for_a_form {
            return Some(t);
        }
        let twin = self.lifts.for_a_twin;
        if twin && self.m.terms.weight(t) < u8::MAX && !self.is_short(t) {
            (by.closed_too, by.stamp, by.anywhere) = (true, self.m.stamp(), 0);
            let all = self.m.read_at(&by, v, ty, k.depth).ok();
            t = all.map_or(t, |it| self.m.as_computed(it));
        }
        // (elsewhere only what it names counts, and whether a twin may hold it)
        let plain = self.m.read_at(&values::Ren::own(k), v, ty, k.depth).ok();
        let plain = plain.map(|it| self.m.zonk(k, it));
        let plain = plain.map(|it| self.m.as_computed(it));
        let plain = plain.filter(|&it| self.free_in(it) == self.free_in(t));
        let alike = |&it: &Tm| it == t || !twin || self.is_short(it) || !self.is_short(t);
        Some(plain.filter(alike).unwrap_or(t))
    }

    /// Readings in one context share what they have read.
    fn stamp_of_the_computed(&mut self, k: values::Cx) -> u32 {
        let through = if self.lifts.for_a_form {
            1 + self.lifts.heads.len()
        } else {
            0
        };
        let (list, binders) = (k.env.list.0, self.m.binders_of(k, k.depth).0);
        let key = [
            list,
            binders,
            k.held().0.into(),
            k.depth.into(),
            (self.lifts.called.len() as u64) << 32 | through as u64,
        ];
        *(self.lifts.stamps.entry(key)).or_insert_with(|| self.m.stamp())
    }

    /// The `computed` term, or else the value as it is written.
    pub fn computed_reading(&mut self, mut k: values::Cx, v: Val, ty: Val) -> Result<Tm, Unclosed> {
        k.lets = Val::NONE;
        let t = (self.computed(k, v, ty)).unwrap_or_else(|| self.m.quote_at(k, v, ty));
        self.left_open(t)
            .map_or(Ok(t), |on| Err(Unclosed::Open(on)))
    }

    /// The term with its solutions put in, each read in that way; `named`: also those that have names.
    pub fn with_computed_solutions(&mut self, cx: Cx, t: Tm, named: bool) -> Tm {
        let t = self.computed_in(t, named, &mut Default::default());
        self.m.zonk(cx.k, t)
    }

    /// The same for a part that is finished before the form, helper or twin around it; nothing else is put in.
    pub fn computed_ahead(&mut self, cx: Cx, t: Tm) -> Tm {
        let twin = self.lifts.for_a_twin;
        if !(twin || self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD)) {
            return t;
        }
        let form = self.ambient(cx).in_a_form;
        let outer = std::mem::replace(&mut self.lifts.for_a_form, form);
        let t = self.computed_in(t, false, &mut Default::default());
        self.lifts.for_a_form = outer;
        t
    }

    /// A term that has waited is text, with solutions of its own.
    fn computed_in(&mut self, t: Tm, named: bool, read: &mut values::Map<BlankId, At>) -> Tm {
        fn in_place(m: &mut values::Machine, t: Tm) -> Tm {
            m.meter.probe();
            m.rewrite(t, &mut |m, t, _| match m.node(t) {
                _ if !m.terms.hole(t) => Some(t),
                Node::Moved(inner, with) => {
                    let here = m.instantiate(inner, with);
                    Some(in_place(m, here))
                }
                _ => None,
            })
        }
        self.m.meter.probe();
        let (t, mut all) = (in_place(self.m, t), Vec::new());
        values::data::any_node(self.m.terms, t, &mut Default::default(), |n| {
            all.extend(if let Node::Blank(b) = n {
                Some(b)
            } else {
                None
            });
            false
        });
        all.retain(|&b| named || !self.lifts.solutions.iter().any(|it| it.0 == b));
        for b in all {
            let row = self.m.row(b);
            let (cx, ty, guard, value) = (row.cx, row.ty, row.guard, self.m.solution(b));
            let it = match (value, self.lifts.waited.get(&b)) {
                _ if read.contains_key(&b) => None,
                (Some(_), Some(&At { tm, cx })) => Some((self.computed_in(tm, named, read), cx)),
                (Some(v), None) if !guard => {
                    let found = self.computed_reading(cx, v, ty).ok();
                    if found.is_none() {
                        self.m.stays_a_name(b);
                    }
                    found.map(|t| (t, cx))
                }
                _ => None,
            };
            read.extend(it.map(|(tm, cx)| (b, At { tm, cx })));
        }
        self.m.rewrite(t, &mut |m, t, _| match m.node(t) {
            Node::Blank(b) if let Some(&it) = read.get(&b) => Some(m.in_place_of(t, it)),
            _ => (!m.terms.hole(t)).then_some(t),
        })
    }

    /// The support of the terms in `cx`, behind a proof of each of `symbols`. `in_order`: `let`s keep their places; else they come last,
    /// and no binder's type names one.
    pub fn closing(
        &mut self,
        cx: Cx,
        symbols: &[SymId],
        terms: &[Tm],
        in_order: bool,
    ) -> Result<Closing, Unclosed> {
        self.closing_with(cx, symbols, terms, (in_order, false), &|_| false, &[])
    }

    /// `closing`, with the `let`s at `variables` taken as variables.
    /// `computed`: the entries are read so, and their spelling decides nothing. `given`: variables that become `let`s of these terms, in their places.
    pub fn closing_with(
        &mut self,
        cx: Cx,
        symbols: &[SymId],
        terms: &[Tm],
        (in_order, computed): (bool, bool),
        variables: &dyn Fn(u32) -> bool,
        given: &[(u32, Tm)],
    ) -> Result<Closing, Unclosed> {
        let (depth, mut wanted) = (cx.depth(), BinaryHeap::new());
        if let Some(on) = terms.iter().find_map(|&t| self.left_open(t)) {
            return Err(Unclosed::Open(on));
        }
        self.m.given_up_met = None;
        let terms = Vec::from_iter(terms.iter().map(|&t| self.m.zonk(cx.k, t)));
        let gone = self.m.given_up_met.take();
        if let Some(gone) = gone.or_else(|| terms.iter().find_map(|&t| self.given_up_in(t))) {
            return Err(Unclosed::Open(On::Blank(gone)));
        }
        for &t in &terms {
            wanted.extend(self.free_in(t).into_iter().map(|x| depth - 1 - x));
        }
        if computed || self.ambient(cx).assumed != 0 {
            let assumed =
                |&l: &u32| matches!(self.m.entry_at(cx.k, l), Entry::Proof | Entry::Fixed);
            wanted.extend(self.m.cube_levels(cx.k).filter(assumed));
        }
        let (mut found, mut levels) = (Vec::new(), Vec::new());
        while let Some(l) = wanted.pop() {
            if levels.last() == Some(&l) {
                continue;
            }
            levels.push(l);
            let (mut kind, outer) = (self.m.entry_at(cx.k, l), self.m.outer(cx.k, l));
            if kind == Entry::Let && variables(l) {
                kind = Entry::Var;
            }
            let (of, value) = (self.m.type_at(cx.k, l), self.m.value_at(cx.k, l));
            let ty = match kind {
                Entry::Dead => return Err(Unclosed::Dead(l)),
                _ if computed => self.computed_reading(outer, of, Val::NONE)?,
                Entry::Var | Entry::Proof if !in_order => self.closed_reading(outer, of, true)?,
                _ => self.closed_reading(outer, of, false)?,
            };
            let value = match kind {
                _ if let Some(it) = given.iter().find(|it| it.0 == l) => {
                    kind = Entry::Let;
                    Some(it.1)
                }
                Entry::Let if computed => Some(self.computed_reading(outer, value, of)?),
                Entry::Let | Entry::Fixed => Some(self.closed_reading(outer, value, false)?),
                _ => None,
            };
            for t in [ty].into_iter().chain(value) {
                wanted.extend(self.free_in(t).into_iter().map(|x| l - 1 - x));
            }
            found.push((l, kind, ty, value));
        }
        let named = self.names_at(cx, &levels);
        let mut it = Closing {
            binders: Vec::new(),
            args: Vec::new(),
            to: Default::default(),
            depth,
            env: cx.k.env,
            as_it_is: given.is_empty(),
            symbols: symbols.to_vec(),
            terms,
        };
        let (star, psi) = (self.mk(Node::Star), self.m.name("ψ"));
        for &p in symbols {
            let phi = self.mk(Node::Sym(p));
            (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
            it.args.push(star);
        }
        let mut all = Vec::from_iter(found.into_iter().zip(named).rev());
        if !in_order {
            // (a `let` that a binder's type still names keeps its place)
            let (mut early, late) = (Vec::new(), |l, kind| kind == Entry::Let || variables(l));
            for &((l, kind, ty, value), _) in all.iter().rev() {
                if !late(l, kind) || early.contains(&l) {
                    let named = [ty].into_iter().chain(value).flat_map(|t| self.free_in(t));
                    early.extend(named.map(|x| l - 1 - x));
                }
            }
            let last = |l, kind| (kind == Entry::Let, variables(l));
            all.sort_by_key(|it| match early.contains(&it.0.0) {
                true => Default::default(),
                false => last(it.0.0, it.0.1),
            });
        }
        for ((l, kind, ty, value), name) in all {
            let ty = self.moved(&it, ty, l, it.binders.len());
            let value = value.map(|t| {
                self.moved(
                    &it,
                    t,
                    l,
                    it.binders.len() + usize::from(kind == Entry::Fixed),
                )
            });
            it.to.insert(l, it.binders.len() as u32);
            it.binders
                .push((name, ty, value.filter(|_| kind == Entry::Let)));
            match kind {
                Entry::Let => {}
                Entry::Proof => it.args.push(star),
                _ => it.args.push(self.m.out().var(depth - 1 - l)),
            }
            if kind == Entry::Fixed {
                let (x, value) = (self.m.out().var(0), value.expect("its value"));
                let phi = match self.m.node(value) {
                    Node::Top => x,
                    _ => self.mk(Node::Eq(x, value)),
                };
                (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
                it.args.push(star);
            }
        }
        Ok(it)
    }

    /// The names of the entries of these levels, which descend.
    pub fn names_at(&self, cx: Cx, levels: &[u32]) -> Vec<Name> {
        let (mut names, mut left) = (vec![None; levels.len()], levels.len());
        for (_, named, name) in self.names_of(cx) {
            if let Named::Level(l) = named
                && let Ok(k) = levels.binary_search_by(|it| l.cmp(it))
                && names[k].is_none()
            {
                (names[k], left) = (Some(name), left - 1);
            }
            if left == 0 {
                break;
            }
        }
        names.into_iter().map(Option::unwrap_or_default).collect()
    }

    /// A term under the first `from` entries of the context, under the first `to` binders.
    fn moved(&mut self, c: &Closing, t: Tm, from: u32, to: usize) -> Tm {
        assert!(!self.m.terms.hole(t), "nothing is open in what is closed");
        let stays = |x: u32| {
            c.to.get(&(from - 1 - x))
                .is_some_and(|&l| to as u32 - 1 - l == x)
        };
        match self.free_in(t).into_iter().all(stays) {
            true => t,
            false => (self
                .m
                .renamed(t, [from, to as u32], &|l| c.to.get(&l).copied()))
            .expect("it is closed over all that it names"),
        }
    }

    /// Under the binders; unlike `pi_over` and `lam_over`, it owes `antt_values::hold` nothing.
    pub(crate) fn over(&mut self, c: &Closing, t: Tm, lam: bool) -> Tm {
        let lets = c
            .binders
            .iter()
            .rev()
            .take_while(|it| it.2.is_some())
            .count();
        let bound = c.binders.len() - lets;
        let named = self
            .free_in(t)
            .into_iter()
            .any(|x| c.to[&(c.depth - 1 - x)] as usize >= bound);
        let all = &c.binders[..if named || lam { c.binders.len() } else { bound }];
        let t = self.moved(c, t, c.depth, all.len());
        all.iter().rev().fold(t, |t, &(x, a, value)| match value {
            Some(value) => self.m.out().let_in(x, a, value, t),
            None if lam => {
                let binder = self.binder_for(a);
                self.m.out().lam(x, binder, t)
            }
            None => self.m.out().pi(x, a, t),
        })
    }

    /// A type of the context, closed.
    pub fn pi_over(&mut self, c: &Closing, t: Tm) -> Tm {
        let closed = self.over(c, t, false);
        self.hold_closed(c, closed, t, Tm(0));
        closed
    }

    fn hold_closed(&mut self, c: &Closing, closed: Tm, t: Tm, ty: Tm) {
        if c.as_it_is {
            (self.m).hold_closed((c.env, c.depth), [closed, t, ty], &c.args);
        }
    }

    /// A term of the context, closed.
    pub fn lam_over(&mut self, c: &Closing, t: Tm) -> Tm {
        let closed = self.over(c, t, true);
        let typed = c.terms.get(1) == Some(&t);
        self.hold_closed(c, closed, t, if typed { c.terms[0] } else { Tm(0) });
        closed
    }

    pub fn not_closed(
        &mut self,
        cx: Cx,
        why: Unclosed,
        at: Place,
        open: impl FnOnce(Meta) -> Finding,
    ) -> Finding {
        match why {
            Unclosed::Open(on) => open(told::meta(on)),
            Unclosed::Dead(level) => {
                let argument = Thing::Bare(told::sym(self.names_at(cx, &[level])[0]));
                NotYetSupported::MentionsAnArgumentNotShared { argument }.at(at)
            }
        }
    }

    /// A term with its type becomes a definition over what they need; returns its call.
    pub fn lift(
        &mut self,
        cx: Cx,
        role: Role,
        whole: &str,
        [mut ty, mut tm]: [Tm; 2],
        at: Place,
    ) -> Res<Result<Tm, Unclosed>> {
        self.m.meter.probe();
        let named = self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD);
        // (a shared part that names no variable takes no face)
        let open = [ty, tm].iter().any(|&t| self.m.terms.loose(t) > 0);
        let computed = role == Role::Where || role == Role::Shared && named && open;
        let symbols = self.symbols(cx);
        if computed && [ty, tm].iter().all(|&t| self.left_open(t).is_none()) {
            [ty, tm] = [ty, tm].map(|t| self.with_computed_solutions(cx, t, false));
        }
        let c = match self.closing_with(cx, &symbols, &[ty, tm], (false, computed), &|_| false, &[])
        {
            Ok(c) => c,
            Err(why) => return Ok(Err(why)),
        };
        // (beside a hole no one waits for it)
        if let Some(on) = self.lifts.left_out.filter(|_| self.holes_met() > 0) {
            let star = self.mk(Node::Star);
            let gap = |it: Node| matches!(it, Node::The(a, b) if [a, b] == [star; 2]);
            if values::data::any_node(self.m.terms, c.terms[1], &mut Default::default(), gap) {
                return Ok(Err(Unclosed::Open(on)));
            }
        }
        self.put_closed(&c, role, whole, at).map(Ok)
    }

    /// What stands for a term that a compiled match cannot hold. It is as open as the term.
    pub fn a_gap_for(&mut self, tm: Tm) -> Tm {
        let open = self.m.first_in_term(tm);
        let open = open.map(|it| it.map_or_else(On::Level, On::Blank));
        self.lifts.left_out = self.lifts.left_out.or(open);
        let star = self.mk(Node::Star);
        self.mk(Node::The(star, star))
    }

    /// The definition of the second term at the first; returns its call.
    pub fn put_closed(&mut self, c: &Closing, role: Role, whole: &str, at: Place) -> Res<Tm> {
        let (ty, tm) = (self.pi_over(c, c.terms[0]), self.over(c, c.terms[1], true));
        let both = |m: &mut values::Machine| {
            let called = m.out().app(tm, &c.args);
            [called, c.terms[1]].map(|t| m.eval_in(c.env, t))
        };
        (self.m).audit("a lifted term", c.depth, Val::NONE, both, &[tm, c.terms[1]]);
        let both = |m: &mut values::Machine| {
            let args = Vec::from_iter(c.args.iter().map(|&t| m.eval_in(c.env, t)));
            let (whole, args) = (m.eval_in(c.env, ty), m.run_of(&args));
            [m.along(whole, args, false), m.eval_in(c.env, c.terms[0])]
        };
        (self.m).audit("a lifted type", c.depth, Val::NONE, both, &[ty, c.terms[0]]);
        // (equal parts are admitted once)
        let known = self
            .lifts
            .parts
            .get(&[ty, tm])
            .filter(|_| role == Role::Shared);
        if let Some(&head) = known.and_then(|&k| self.lifts.heads.get(k)) {
            return Ok(self.m.out().app(head, &c.args));
        }
        let tm = match role {
            Role::Where => self.with_types_named(&c.symbols, tm, at)?,
            _ => tm,
        };
        self.hold_closed(c, tm, c.terms[1], c.terms[0]);
        let head = self.put_own(role, whole, ty, Body::Defined(tm), at)?.1;
