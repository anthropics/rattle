// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's arguments, in the terms of its task.

use crate::no::Part;
use crate::tc::Tc;
use antt_tree::call::{For, NAMED_LEVELS};
use antt_tree::ids::Sort;
use antt_tree::rows::{Kernel, Kind, Row};
use antt_tree::syntax::{self, TmId};
use antt_tree::{Item, Place};
use antt_values::{Binder, BlankId, ConId, DefId, FIRST_BLANK, Level, Name, Node, Tm, Val, View};

#[derive(Default)]
pub struct Given {
    /// the call's list; `None`: it has none
    pub list: Option<Vec<Entry>>,
    /// its place
    pub list_at: Place,
    pub list_text: Option<TmId>,
    /// the lists after it
    pub more: Vec<Vec<Entry>>,
    /// which of the tactic's shapes the call has
    pub shape: u32,
    /// the members of the tactic's own set
    pub own: Vec<Entry>,
    pub subjects: Vec<Read>,
    pub rests: Vec<TmId>,
}

pub struct Entry {
    /// what stands after the mark `←`, and the entry with its mark
    pub text: TmId,
    pub whole: TmId,
    /// of `text`; of a set's member, the set's name's
    pub at: Place,
    pub back: bool,
    /// the name of the set that brought it
    pub by: Option<TmId>,
    pub is: Is,
}

pub enum Is {
    /// one item, or the constructors of a name
    Name(Vec<Head>),
    /// the function with no argument of its own, and the entry as a term
    Where(Read, Option<Read>),
    Term(Read),
}

/// An item with what its name is given here.
#[derive(Clone, PartialEq)]
pub struct Head {
    pub item: Item,
    pub levels: Vec<Level>,
    pub args: Vec<Tm>,
}

/// A term over what its reading left open: each type under the blanks before it, `term` and `ty` under all.
/// Its own levels are the first pattern levels.
#[derive(Clone)]
pub struct Read {
    pub text: TmId,
    /// how many blanks the task and its earlier readings have
    pub(crate) first: u32,
    /// and how many levels
    pub(crate) first_level: u32,
    pub blanks: Vec<(Tm, Place, For)>,
    pub levels: u32,
    pub term: Tm,
    pub ty: Tm,
    pub in_brackets: Vec<bool>,
}

/// A closed function of what an instance is to find: a term of the call's context.
#[derive(Clone)]
pub struct Function {
    pub term: Tm,
    pub ty: Val,
    /// the pattern levels at which it stands
    pub levels: Vec<u32>,
    /// of each argument, whether `⦃ ⦄` binds it; of those past the end, no
    pub in_brackets: Vec<bool>,
}

/// An entry at blanks of the task, which a match is to solve.
#[derive(Clone)]
pub struct Opened {
    pub text: TmId,
    pub term: Tm,
    pub ty: Val,
    pub blanks: Vec<(BlankId, For)>,
    pub levels: Vec<Level>,
    pub in_brackets: Vec<bool>,
}

impl<'a> Tc<'a, '_> {
    pub fn row(&self, head: &Head) -> &'a Row {
        self.looks.row(head.item)
    }

    /// The definition that it names, and whether that is sealed.
    pub fn definition(&mut self, head: &Head) -> Option<(DefId, bool)> {
        match self.row(head).kernel {
            Kernel::Def(d) | Kernel::Field(d) => Some((self.m.def_id(d), false)),
            Kernel::Sealed(d) => Some((self.m.def_id(d), true)),
            _ => None,
        }
    }

    pub fn constructor(&mut self, head: &Head) -> Option<ConId> {
        match self.row(head).kernel {
            Kernel::Con(c) => Some(self.m.con_id(c.data, c.con)),
            _ => None,
        }
    }

    /// The row that has its levels: of a constructor, its sort's.
    fn levels_row(&self, head: &Head) -> &'a Row {
        match self.row(head).kind {
            Kind::Con { sort } => self.looks.row(sort),
            _ => self.row(head),
        }
    }

    /// How many levels an instance is to find.
    pub fn own_levels(&self, head: &Head) -> u32 {
        (self.levels_row(head).level_names.len() - head.levels.len()) as u32
    }

    fn least(&mut self, bound: &antt_tree::ids::Level, all: &[Level]) -> Level {
        let mut least = self.m.level(bound.n, Vec::new());
        for &(q, k) in &bound.params {
            let it = self.m.out().level_raised(all[q as usize], k, 0);
            least = self.m.level_max(least, it);
        }
        least
    }

    /// All its levels, given its own; each is joined with the bound of its parameter.
    pub fn levels_of(&mut self, head: &Head, own: &[Level]) -> Vec<Level> {
        let mut all = [&head.levels, own].concat();
        for (p, bound) in &self.levels_row(head).level_bounds {
            let least = self.least(bound, &all);
            all[*p as usize] = self.m.level_max(all[*p as usize], least);
        }
        all
    }

    /// The bound of a parameter, which names earlier ones alone.
    fn bound_at(&mut self, head: &Head, all: &[Level], at: usize) -> Option<Level> {
        let mut bounds = self.levels_row(head).level_bounds.iter();
        let bound = bounds.find(|it| it.0 as usize == at)?;
        Some(self.least(&bound.1, all))
    }

    /// A pattern level for each level of its own; one that has a bound has a number by which the bound is known.
    pub fn pattern_levels(&mut self, head: &Head) -> Vec<u32> {
        const WITH_A_BOUND: u32 = 1 << 12;
        if self.own_levels(head) > WITH_A_BOUND {
            antt_values::limit::limit(antt_values::Limit::Ids)
        }
        let (zero, mut all) = (self.m.level_nat(0), Vec::new());
        let mut joined = self.levels_of(head, &vec![zero; self.own_levels(head) as usize]);
        for j in 0..self.own_levels(head) {
            let at = head.levels.len() + j as usize;
            let least = self.bound_at(head, &joined, at).unwrap_or(zero);
            let next = self.pattern_level(WITH_A_BOUND + self.pattern_bounds.len() as u32);
            let known = |it: &&(u32, Level)| {
                it.1 == least && it.0 < antt_values::FIRST_BLANK && !all.contains(&it.0)
            };
            all.push(match self.pattern_bounds.iter().find(known) {
                _ if least == zero => self.pattern_level(j),
                Some(it) => it.0,
                None => {
                    self.pattern_bounds.push((next, least));
                    next
                }
            });
            let own = self.m.level_param(all[j as usize]);
            joined[at] = self.m.level_max(own, least);
        }
        all
    }

    /// A definition at these levels of its own, as a term of the call's context.
    pub fn def_at(&mut self, head: &Head, d: DefId, own: &[Level]) -> Tm {
        let levels = self.levels_of(head, own);
        let f = self.def(d, &levels);
        self.app(f, &head.args)
    }

    /// A definition's name as a function, at pattern levels.
    pub fn named_function(&mut self, head: &Head) -> Option<Function> {
        let d = self.definition(head)?.0;
        let levels = self.pattern_levels(head);
        let own = Vec::from_iter(levels.iter().map(|&p| self.m.level_param(p)));
        let term = self.def_at(head, d, &own);
        let ty = self.infer(self.cx, term).ok().or_else(|| {
            // (its bounds may join to a level that no term can name)
            let it = self.m.eval_in(self.cx.env, term);
            self.own_type(it)
        })?;
        let marks = self.row(head).telescope.iter().skip(head.args.len());
        let in_brackets = marks
            .map(|it| it.as_ref().is_some_and(|it| it.instance))
            .collect();
        Some(Function {
            term,
            ty,
            levels,
            in_brackets,
        })
    }

    /// The term as a function of its blanks: `l a _ h` is `λ x. l a x h`.
    pub fn function(&mut self, it: &Read) -> Function {
        let (mut term, mut ty, x) = (it.term, it.ty, self.m.name("x"));
        for blank in it.blanks.iter().rev() {
            term = self.m.out().lam(x, Binder::Term, term);
            ty = self.m.out().pi(x, blank.0, ty);
        }
        if !it.blanks.is_empty() || !self.m.infers(term) {
            term = self.mk(Node::The(ty, term));
        }
        let marks = it.blanks.iter().map(|it| it.2 == For::Instance);
        Function {
            term,
            ty: self.m.eval_in(self.cx.env, ty),
            levels: (0..it.levels).map(|j| self.pattern_level(j)).collect(),
            in_brackets: marks.chain(it.in_brackets.iter().copied()).collect(),
        }
    }

    /// The term with these levels for the pattern levels from the first on.
    pub fn at_levels(&mut self, t: Tm, own: &[Level]) -> Tm {
        if own.is_empty() {
            return t;
        }
        let mut all = Vec::from_iter((0..self.first_pattern).map(|p| self.m.level_param(p)));
        all.extend(own);
        let all = self.m.levels(&all);
        self.m.rewrite(t, &mut |m, t, _| {
            if m.terms.flags(t) & antt_values::LEVEL == 0 {
                return Some(t);
            }
            if let Node::Type(l) = m.node(t) {
                let l = m.inst_level(l, all);
                return Some(m.out().mk(Node::Type(l)));
            }
            let ls = m.terms.levels_at(t)?;
            let ls = m.inst_levels(ls, all);
            Some(m.at_levels(t, ls))
        })
    }

    /// Notes the bound of each of these levels that stands, joined with it, for a parameter of a definition or a type.
    /// A level that stands nowhere without the rest of one join has that rest for its bound, since only the join counts.
    fn note_bounds(&mut self, term: Tm, own: &[Level]) {
        let (mut named, mut all, m) = (Vec::new(), Vec::new(), &*self.m);
        antt_values::data::any_node(m.terms, term, &mut Default::default(), |it| {
            let id = |item| m.outer_id(item).1;
            match it {
                Node::Type(l) => all.push(l),
                Node::Def(_, ls)
                | Node::Record(_, ls)
                | Node::PathCon(_, ls)
                | Node::Data(_, _, ls)
                | Node::Elim(_, _, ls, ..) => all.extend(m.terms.levels(ls)),
                _ => {}
            }
            named.extend(match it {
                Node::Def(d, ls) => Some((Kernel::Def(id(d.0)), ls)),
                Node::Record(r, ls) => Some((Kernel::Record(id(r.0)), ls)),
                Node::Data(d, sort, ls) => Some((
                    Kernel::Sort(Sort {
