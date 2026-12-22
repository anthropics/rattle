





























                            For::Argument
                            For::Instance
                        &mut self.origins.last_mut().expect("just made").1,
                        ("binder", Part::Name(binder)),
                        ("head", Part::Item(head.item)),
                        ("instance", Part::Flag(mark.instance)),
                        b,
                        data: id(d.0),
                        if mark.instance {
                        self.m.name(&mark.name),
                        sort,
                        } else {
                        },
                    (t, v)
                    ));
                    );
                    .and_then(|&l| self.m.terms.atom(l))
                    .find(|&&l| self.m.level_max(l, least) == ls[*p as usize]);
                    .iter()
                    .map(|it| (it.0, least));
                    ]);
                    blanks.push((
                    Kernel::Sort(Sort {
                    let (b, t, v) = self.blank(dom, at);
                    let (origin, binder) = (
                    ls,
                    next
                    origin.extend([
                    self.pattern_bounds.push((next, least));
                    }),
                && (naming.into_iter()).all(|&l| self.level_with(l, &[(p, join)]) == l);
                )),
                .copied()
                .filter_map(|&l| Some(self.m.terms.atom(l)?.0))
                .iter()
                .iter()
                .levels(at)
                .meter
                .push((it.text, blanks.clone(), levels.clone()));
                .take(levels as usize),
                .terms
                .tick((all.len() + self.pattern_bounds.len()) as u64);
                .zip(it.first_level..),
                _ => None,
                _ => {}
                _ if least == zero => self.pattern_level(j),
                antt_values::limit::limit(antt_values::Limit::Ids)
                continue;
                For::Argument | For::Inner | For::Beneath | For::Instance
                given + self.tree[args].iter().filter(explicit).count(),
                head,
                it.1 == least && it.0 < antt_values::FIRST_BLANK && !all.contains(&it.0)
                let joined = own
                let l = m.inst_level(l, all);
                let least = self.least(bound, ls);
                let least = self.m.level(terms.level_constant(join), rest);
                let new = joined
                Node::Data(d, sort, ls) => Some((
                Node::Def(_, ls)
                Node::Def(d, ls) => Some((Kernel::Def(id(d.0)), ls)),
                Node::Record(r, ls) => Some((Kernel::Record(id(r.0)), ls)),
                Node::Type(l) => all.push(l),
                None => {
                None => {
                return Some(m.out().mk(Node::Type(l)));
                return Some(t);
                self.pattern_bounds.extend(new);
                self.pattern_bounds.push((p, least));
                Some(it) => it.0,
                Some(v) => (self.m.quote(self.cx, v), v),
                stands,
                | Node::Data(_, _, ls)
                | Node::Elim(_, _, ls, ..) => all.extend(m.terms.levels(ls)),
                | Node::PathCon(_, ls)
                | Node::Record(_, ls)
                |it: &(u32, u64)| it.0 != p && (it.0 < FIRST_BLANK || !self.m.level_is_open(it.0));
                }
                }
            &self.row(head).telescope[head.args.len().min(self.row(head).telescope.len())..];
            (!wanted || self.around.is_a_term(text)).then_some(())?;
            (0..self.own_levels(head)).map(|_| self.solver.level(self.m, self.looks, at)),
            (marks[leading..].iter()).map(|it| it.as_ref().is_some_and(|it| it.instance));
            (self.pattern_bounds).extend(self.m.terms.atom(l).map(|it| it.0).zip(least));
            (term, ty) = (self.app(term, &[t]), self.m.pi_cod(pi, v));
            (text, given) = (
            );
            );
            .collect();
            .enumerate()
            .extend(blanks.iter().map(|it| it.0).zip(it.first..));
            .filter(|&(j, &l)| all[head.levels.len() + j] != l)
            .find(|it| matches!(it.kernel, Kernel::Con(k) if self.m.con_id(k.data, k.con) == c))?;
            .iter()
            .map(|it| it.as_ref().is_some_and(|it| it.instance))
            .then(|| (text, sort, explicit - given.min(explicit)))
            // (its bounds may join to a level that no term can name)
            _ => None,
            _ => None,
            _ => self.row(head),
            _ => Vec::new(),
            all.push(match self.pattern_bounds.iter().find(known) {
            all[*p as usize] = self.m.level_max(all[*p as usize], least);
            antt_values::limit::limit(antt_values::Limit::Ids)
            args: Vec::new(),
            blanks,
            blanks,
            blanks.push((b, stands));
            false
            for (p, bound) in row.map_or(&[][..], |it| &self.looks.row(it).level_bounds) {
            if alone && self.pattern_bounds.iter().all(|it| it.0 != p) {
            if let Node::Type(l) = m.node(t) {
            if m.terms.flags(t) & antt_values::LEVEL == 0 {
            if NAMED_LEVELS + self.level_origins.len() as u32 > antt_values::FIRST_BLANK {
            in_brackets,
            in_brackets: in_brackets.collect(),
            in_brackets: it.in_brackets.clone(),
            in_brackets: marks.chain(it.in_brackets.iter().copied()).collect(),
            item,
            joined[at] = self.m.level_max(own, least);
            Kernel::Con(c) => Some(self.m.con_id(c.data, c.con)),
            Kernel::Def(d) | Kernel::Field(d) => Some((self.m.def_id(d), false)),
            Kernel::Sealed(d) => Some((self.m.def_id(d), true)),
            Kind::Con { sort } => self.looks.row(sort),
            least = self.m.level_max(least, it);
            let (arg, pi) = (self.m.later_in(self.cx.env, arg), self.m.force(ty));
            let (b, t, _) = (self.solver).blank(self.m, self.looks, (self.cx, ty), at, solvable);
            let (ls, row) = (self.m.terms.levels(ls), self.looks.row_of(it));
            let (t, v) = match found {
            let alone = rest.iter().all(known)
            let at = head.levels.len() + j as usize;
            let dom = self.m.pi_dom(pi);
            let explicit = |it: &&syntax::Arg| matches!(it.kind, syntax::ArgKind::Explicit(_));
            let first = naming.clone().find(itself);
            let found = mark.instance.then(|| self.look_up(self.cx, dom)).flatten();
            let id = |item| m.outer_id(item).1;
            let it = self.m.eval_in(self.cx.env, term);
            let it = self.m.out().level_raised(all[q as usize], k, 0);
            let itself = |&&l: &&Level| terms.level_pairs(l).any(|it| it == (p, 0));
            let known =
            let known = |it: &&(u32, Level)| {
            let least = self.bound_at(head, &all, head.levels.len() + j);
            let least = self.bound_at(head, &joined, at).unwrap_or(zero);
            let least = self.least(bound, &all);
            let ls = m.inst_levels(ls, all);
            let ls = m.terms.levels_at(t)?;
            let naming = (all.iter()).filter(|&&l| terms.level_pairs(l).any(|it| it.0 == p));
            let next = self.pattern_level(WITH_A_BOUND + self.pattern_bounds.len() as u32);
            let own = self.m.level_param(all[j as usize]);
            let p = self.m.terms.atom(l).expect("a new level").0;
            let pi = self.m.force(ty);
            let rest = Vec::from_iter(terms.level_pairs(join).filter(|&it| it != (p, 0)));
            let solvable = matches!(
            let Some(&join) = first.filter(|&&l| terms.atom(l).is_none()) else {
            let t = tc.at_levels(t, &levels);
            let terms = self.m.terms;
            let ty = put(self, ty, &terms);
            let ty = self.m.eval_in(self.cx.env, ty);
            let wanted = mark.instance && found.is_none() && self.m.first_open(dom).is_none();
            levels
            levels,
            levels,
            levels,
            levels: (0..it.levels).map(|j| self.pattern_level(j)).collect(),
            levels: Vec::new(),
            marks.iter().take_while(|it| it.is_some()).count(),
            match it {
            named.extend(match it {
            return known.1.clone();
            return None;
            return None;
            return t;
            return true;
            return true;
            self.level_origins.push((p, (head.item, at, k)));
            self.m
            self.m
            self.mk(Node::The(ty, term))
            self.note_bounds(term, &levels);
            self.opened.push((key, new.clone()));
            self.own_type(it)
            self.read_as.push((text, leading as u32, term, ty));
            self.unsettled
            Some(m.at_levels(t, ls))
            syntax::Tm::Con(all) => self.tree[*all].iter().map(plain).collect(),
            syntax::Tm::Global(item, _) | syntax::Tm::FromOutside(item) => vec![plain(item)],
            tc.m.put_for(t, tc.cx.depth, terms)
            term
            term = it;
            term = self.m.out().lam(x, Binder::Term, term);
            term = self.mk(Node::The(ty, term));
            term,
            term,
            term,
            term,
            terms.push(t);
            text = body;
            text,
            text: it.text,
            ty = self.m.out().pi(x, blank.0, ty);
            ty = self.m.pi_cod(pi, arg);
            ty,
            ty,
            ty: self.m.eval_in(self.cx.env, ty),
            ty: self.m.eval_in(self.cx.env, ty),
            Vec::from_iter((0..it.levels).map(|_| self.solver.level(self.m, self.looks, at)));
            Vec::new(),
            |&k: &u32| (args.iter()).any(|&x| matches!(self.m.view(x), View::Var(l) if l == k));
            || fields.iter().flatten().any(|it| it.instance);
            }
            }
            }
            }
            }
            }
            });
            });
            };
            };
            };
        (given >= explicit || given == 0 && !a_function)
        (self.level_numbers).extend(
        (self.levels_row(head).level_names.len() - head.levels.len()) as u32
        );
        );
        );
        );
        all
        all
        all.extend(own);
        antt_values::data::any_node(m.terms, term, &mut Default::default(), |it| {
        const WITH_A_BOUND: u32 = 1 << 12;
        for &(q, k) in &bound.params {
        for &(ty, at, stands) in &it.blanks {
        for &arg in &head.args {
        for (&l, k) in levels.iter().zip(head.levels.len() as u32..) {
        for (it, ls) in named.into_iter().filter(|it| self.m.terms.hole(Tm(it.1.0))) {
        for (j, &l) in levels
        for (p, _) in own.iter().filter_map(|&l| self.m.terms.atom(l)) {
        for (p, bound) in &self.levels_row(head).level_bounds {
        for blank in it.blanks.iter().rev() {
        for j in 0..self.own_levels(head) {
        for mark in marks[..leading].iter().flatten() {
        Function {
        if !(new.blanks.is_empty() && new.levels.is_empty()) {
        if !blanks.is_empty() || !levels.is_empty() {
        if !it.blanks.is_empty() || !self.m.infers(term) {
        if !levels.is_empty() {
        if let Some(known) = self.opened.iter().find(|known| known.0 == key) {
        if own.is_empty() {
        if self.around.hovers() {
        if self.own_levels(head) > WITH_A_BOUND {
        least
        let (d, at) = (self.definition(head)?.0, self.tree.at(text));
        let (Kind::Con { sort }, fields) = (row.kind, &row.telescope) else {
        let (leading, mut blanks) = (
        let (levels, params) = shared.filter(|_| whole).unwrap_or_default();
        let (mut blanks, mut terms) = (Vec::new(), Vec::new());
        let (mut named, mut all, m) = (Vec::new(), Vec::new(), &*self.m);
        let (mut term, mut ty, x) = (it.term, it.ty, self.m.name("x"));
        let (syntax::Tm::Con(all), Node::Con(c, _)) = (self.tree[text], end) else {
        let (under, end) = self.under_its_arguments(self.cx, f.ty, &[]);
        let (zero, mut all) = (self.m.level_nat(0), Vec::new());
        let [term, ty] = [it.term, it.ty].map(|t| put(self, t, &terms));
        let a_function = (fields.iter().skip_while(|it| it.is_some())).any(Option::is_some)
        let all = self.levels_of(head, &levels);
        let all = self.m.levels(&all);
        let args = Vec::from_iter(args.iter().take(params as usize).map(|x| self.m.force(x)));
        let at = self.m.levels_at(end);
        let at = self.tree.at(it.text);
        let at = Vec::from_iter(
        let bound = bounds.find(|it| it.0 as usize == at)?;
        let d = self.definition(head)?.0;
        let end = self.m.force(end);
        let end = self.m.node(self.m.terms.lams(term).1);
        let explicit = fields.iter().filter(|it| it.is_none()).count();
        let f = self.def(d, &levels);
        let in_brackets =
        let in_brackets = marks
        let key = (it.text, it.first, it.first_level);
        let levels =
        let levels = self.levels_of(head, own);
        let levels = self.pattern_levels(head);
        let levels = Vec::from_iter(
        let lv = antt_values::Lenv::new(self.m.levels(&all), self.cx.held());
        let marks =
        let marks = it.blanks.iter().map(|it| it.2 == For::Instance);
        let marks = self.row(head).telescope.iter().skip(head.args.len());
        let mut all = [&head.levels, own].concat();
        let mut all = Vec::from_iter((0..self.first_pattern).map(|p| self.m.level_param(p)));
        let mut bounds = self.levels_row(head).level_bounds.iter();
        let mut given = 0;
        let mut joined = self.levels_of(head, &vec![zero; self.own_levels(head) as usize]);
        let mut least = self.m.level(bound.n, Vec::new());
        let mut rows = self.tree[all].iter().map(|&it| self.looks.row(it));
        let mut term = self.def_at(head, d, &levels);
        let mut ty = self.m.def_type(d, lv);
        let new = self.at_new_blanks(it);
        let own = Vec::from_iter(levels.iter().map(|&p| self.m.level_param(p)));
        let passed =
        let plain = |&item: &Item| Head {
        let put = |tc: &mut Self, t: Tm, terms: &[Tm]| {
        let row = rows
        let shared = (self.looks.row(sort)).shared_with(&self.looks.around().blocks);
        let Some((name, sort, lacks)) = self.a_plain_point(it.text, it.term) else {
        let takes = (self.cx.depth..under.depth).filter(|k| !passed(k)).count();
        let term = if self.m.infers(term) {
        let term = self.def_at(head, d, &own);
        let ty = self.infer(self.cx, term).ok().or_else(|| {
        let View::Data(.., args) = self.m.view(end) else {
        let whole = lacks > 0 && self.tree.marks(name).has(syntax::Marks::WHOLE_PATH);
        match &self.tree[text] {
        match self.row(head).kernel {
        match self.row(head).kernel {
        match self.row(head).kind {
        new
        Opened {
        self.app(f, &head.args)
        self.looks.row(head.item)
        self.m.rewrite(t, &mut |m, t, _| {
        self.names.get(level as usize).copied().unwrap_or(Name(0))
        self.numbers
        Some(Function {
        Some(Opened {
        Some(self.least(&bound.1, all))
        takes > lacks || (f.levels.iter()).any(|&p| !at.contains(&self.m.level_param(p)))
        while let Node::Let(.., it) | Node::The(_, it) | Node::App(it, _) = self.m.node(term) {
        while let syntax::Tm::App(head, args) = self.tree[text] {
        while let syntax::Tm::Let { body, .. } = self.tree[text] {
        {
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
        } else {
        })
        })
        })
        });
        })?;
        };
        };
        };
        };
        };
        };
        };
    /// A definition at these levels of its own, as a term of the call's context.
    /// A definition's name as a function, at pattern levels.
    /// A definition's name read as a term: at blanks for its levels and for its leading implicit arguments.
    /// A level that stands nowhere without the rest of one join has that rest for its bound, since only the join counts.
    /// A pattern level for each level of its own; one that has a bound has a number by which the bound is known.
    /// All its levels, given its own; each is joined with the bound of its parameter.
    /// An instance whose type is known is looked up.
    /// and how many levels
    /// explicit fields it lacks. It is so read if it is given all its explicit fields, or none, with no implicit field after an explicit
    /// how many blanks the task and its earlier readings have
    /// How many levels an instance is to find.
    /// If the entry is a point constructor, be it under lets, that is read with no type of its own: its name, its data type, and how many
    /// its place
    /// lacks fields, what the blocks around pass to its bare name does not count as that.
    /// None: it names no definition, or the core refuses it.
    /// Notes the bound of each of these levels that stands, joined with it, for a parameter of a definition or a type.
    /// of `text`; of a set's member, the set's name's
    /// of each argument, whether `⦃ ⦄` binds it; of those past the end, no
    /// one and none in `⦃ ⦄`.
    /// one item, or the constructors of a name
    /// The bound of a parameter, which names earlier ones alone.
    /// the call's list; `None`: it has none
    /// The definition that it names, and whether that is sealed.
    /// the function with no argument of its own, and the entry as a term
    /// The heads of a bare name that is given nothing here.
    /// the lists after it
    /// the members of the tactic's own set
    /// The name of an entry of the context, or `_`.
    /// the name of the set that brought it
    /// the pattern levels at which it stands
    /// The row that has its levels: of a constructor, its sort's.
    /// The term as a function of its blanks: `l a _ h` is `λ x. l a x h`.
    /// The term at blanks of the task, which are made once.
    /// The term with these levels for the pattern levels from the first on.
    /// what stands after the mark `←`, and the entry with its mark
    /// Whether the entry is applied as a rule. One of [`Tc::a_plain_point`] is only if it leaves an argument or a level to find; if it
    /// which of the tactic's shapes the call has
    fn at_new_blanks(&mut self, it: &Read) -> Opened {
    fn bound_at(&mut self, head: &Head, all: &[Level], at: usize) -> Option<Level> {
    fn least(&mut self, bound: &antt_tree::ids::Level, all: &[Level]) -> Level {
    fn levels_row(&self, head: &Head) -> &'a Row {
    fn note_bounds(&mut self, term: Tm, own: &[Level]) {
    Name(Vec<Head>),
    pub args: Vec<Tm>,
    pub at: Place,
    pub back: bool,
    pub blanks: Vec<(BlankId, For)>,
    pub blanks: Vec<(Tm, Place, For)>,
    pub by: Option<TmId>,
    pub fn a_plain_point(&mut self, mut text: TmId, mut term: Tm) -> Option<(TmId, Item, usize)> {
    pub fn at_levels(&mut self, t: Tm, own: &[Level]) -> Tm {
    pub fn constructor(&mut self, head: &Head) -> Option<ConId> {
    pub fn def_at(&mut self, head: &Head, d: DefId, own: &[Level]) -> Tm {
    pub fn definition(&mut self, head: &Head) -> Option<(DefId, bool)> {
    pub fn function(&mut self, it: &Read) -> Function {
    pub fn is_a_rule(&mut self, it: &Read, f: &Function) -> bool {
    pub fn levels_of(&mut self, head: &Head, own: &[Level]) -> Vec<Level> {
    pub fn name_at(&self, level: u32) -> Name {
    pub fn named_function(&mut self, head: &Head) -> Option<Function> {
    pub fn named_opened(&mut self, text: TmId, head: &Head) -> Option<Opened> {
    pub fn opened(&mut self, it: &Read) -> Opened {
    pub fn own_levels(&self, head: &Head) -> u32 {
    pub fn pattern_levels(&mut self, head: &Head) -> Vec<u32> {
    pub fn row(&self, head: &Head) -> &'a Row {
    pub in_brackets: Vec<bool>,
    pub in_brackets: Vec<bool>,
    pub in_brackets: Vec<bool>,
    pub is: Is,
    pub item: Item,
    pub levels: u32,
    pub levels: Vec<Level>,
    pub levels: Vec<Level>,
    pub levels: Vec<u32>,
    pub list: Option<Vec<Entry>>,
    pub list_at: Place,
    pub list_text: Option<TmId>,
    pub more: Vec<Vec<Entry>>,
    pub own: Vec<Entry>,
    pub rests: Vec<TmId>,
    pub shape: u32,
    pub subjects: Vec<Read>,
    pub term: Tm,
    pub term: Tm,
    pub term: Tm,
    pub text: TmId,
    pub text: TmId,
    pub text: TmId,
    pub ty: Tm,
    pub ty: Val,
    pub ty: Val,
    pub whole: TmId,
    pub(crate) first: u32,
    pub(crate) first_level: u32,
    pub(crate) fn plain_heads(&self, text: TmId) -> Vec<Head> {
    Term(Read),
    Where(Read, Option<Read>),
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A call's arguments, in the terms of its task.
/// A closed function of what an instance is to find: a term of the call's context.
/// A term over what its reading left open: each type under the blanks before it, `term` and `ty` under all.
/// An entry at blanks of the task, which a match is to solve.
/// An item with what its name is given here.
/// Its own levels are the first pattern levels.
impl<'a> Tc<'a, '_> {
pub enum Is {
pub struct Entry {
pub struct Function {
pub struct Given {
pub struct Head {
pub struct Opened {
pub struct Read {
use antt_tree::call::{For, NAMED_LEVELS};
use antt_tree::ids::Sort;
use antt_tree::rows::{Kernel, Kind, Row};
use antt_tree::syntax::{self, TmId};
use antt_tree::{Item, Place};
use antt_values::{Binder, BlankId, ConId, DefId, FIRST_BLANK, Level, Name, Node, Tm, Val, View};
use crate::no::Part;
use crate::tc::Tc;
}
}
}
}
}
}
}
}
