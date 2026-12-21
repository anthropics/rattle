// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call's list as equations, givens, facts and definitions to open (s4 §4.13), and the state that rewriting and the search for side
//! conditions share. `simp`, `search`, `hlevel`, `assumption` and `rw` read their lists here.

mod copies;
mod entries;
mod equations;

pub use equations::{Equation, Equations, Gives, Round};

use crate::lemma::{Arg, Lemma, open_of};
use crate::list::{Entry, Function, Head};
use crate::matcher::{Binds, Heads, HeldBack, Var, Vars};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use antt_tree::finding::Kind;
use antt_tree::rows::Kernel;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{Cx, DefId, Level, Name, Subst, Val, View};
use std::cell::{Cell, OnceCell};
use std::rc::Rc;

/// How many lemmas deep the search for one side condition goes, and how many fits it makes.
pub const HEIGHT: u32 = 3;
pub const FITS: u32 = 200;
/// How far a match or a walk that is under way may run past [`Rules::give_up_at`], in steps.
pub const PAST_THE_COUNT: u64 = 250_000;

/// An entry of the list, in which sets have given way to their members. The fields named `entry` count among these.
#[derive(Clone)]
pub struct Listed {
    /// the text, `←` included
    pub whole: TmId,
    /// the set that brought it, as the list writes that; none if the list writes the entry itself
    pub by: Option<TmId>,
    /// what it names, if it is a bare name
    item: Option<Item>,
}

impl Listed {
    pub fn written(&self) -> Part {
        quoted(self.whole)
    }

    /// As a finding's `Entry`.
    pub fn part(&self) -> Part {
        Part::Row(vec![
            ("written", self.written()),
            ("item", self.item.map_or(Part::Absent, Part::Item)),
            ("brought_by", self.by.map_or(Part::Absent, quoted)),
        ])
    }
}

/// What a message shows of a text of the list: 60 bytes at most.
pub fn quoted(text: TmId) -> Part {
    Part::Clipped(Part::Text(text).into(), 60)
}

/// A lemma as it is listed, before givens have settled any argument.
#[derive(Clone)]
pub struct Unopened {
    pub lemma: Lemma,
    pub entry: usize,
    /// marked `←`
    pub back: bool,
    pub ty: Val,
    /// these two are those of [`Function`]
    pub levels: Rc<[u32]>,
    pub in_brackets: Rc<[bool]>,
    pub taken: Taken,
}

/// What a lemma is taken for. `given`: where it stands among the givens, if it is one as well.
#[derive(Clone, Copy, PartialEq)]
pub enum Taken {
    /// `proves`: a round of ↔ steps may put `Unit` for its statement
    Fact { given: Option<usize>, proves: bool },
    /// by a path or by `↔`
    Equation { given: Option<usize> },
}

impl Unopened {
    pub fn new(lemma: Lemma, it: &Function, entry: usize, back: bool, taken: Taken) -> Unopened {
        Unopened {
            lemma,
            entry,
            back,
            ty: it.ty,
            levels: it.levels[..].into(),
            in_brackets: it.in_brackets[..].into(),
            taken,
        }
    }
}

/// A lemma at one choice of givens for its arguments at declared record types, the other arguments open.
#[derive(Clone)]
pub struct Copied {
    pub lemma: Lemma,
    pub entry: usize,
    /// the lemma's type
    pub whole: Val,
    pub in_brackets: Rc<[bool]>,
    pub levels: Rc<[u32]>,
    pub args: Vec<Arg>,
    /// those of `args` that are open
    pub open: Vec<Var>,
    /// What the givens tell of each argument: a value that has its type, or one that can be held to its type only at an instance.
    pub settled: Vec<Option<Val>>,
    pub proposed: Vec<Option<Val>>,
    pub settled_levels: Vec<(u32, Level)>,
    /// the givens that were chosen; of a fact that is a given, also itself
    pub settled_by: Vec<usize>,
    premise: Rc<Premise>,
}

/// Which arguments are premises. It is asked of the type outside all faces, since under one the type may take more arguments.
struct Premise {
    ty: Val,
    settled: Vec<Option<Val>>,
    known: OnceCell<Vec<bool>>,
}

impl Copied {
    /// What a match is to find.
    pub fn vars(&self, peels: bool) -> Vars<'_> {
        Vars::new(&self.open, &self.levels, peels)
    }

    /// For each argument, whether it is a premise. It is worked out once, for all clones.
    pub fn premise(&self, tc: &mut Tc) -> &[bool] {
        let it = &*self.premise;
        (it.known).get_or_init(|| tc.premises_of(&self.lemma, it.ty, &it.settled))
    }

    /// No given has told an argument.
    pub fn is_plain(&self) -> bool {
        (self.settled.iter().chain(&self.proposed)).all(Option::is_none)
    }

    /// What a part of the lemma's type shows of the arguments and levels, as it is written.
    pub fn shown_in(&self, tc: &mut Tc, part: Val) -> Binds {
        let (mut vars, mut shown) = (self.vars(false), Binds::default());
        vars.sides = true;
        tc.instance(tc.cx, vars, (part, part), &mut shown);
        shown
    }

    /// The lemma's levels in their order, if the match and the givens tell them all.
    pub fn levels_by(&self, tc: &mut Tc, cx: Cx, noted: &Binds) -> Option<Vec<Level>> {
        let found = noted.levels_at_last(tc, cx, self.whole, &self.levels, &self.settled_levels);
        let one = |p: &u32| found.iter().find(|it| it.0 == *p).map(|it| it.1);
        self.levels.iter().map(one).collect()
    }

    /// Whether it, or one of these values over its arguments, is another under the face.
    fn moves(&self, tc: &mut Tc, face: Subst, over: &[Val]) -> bool {
        let arg = |it: &Arg| match *it {
            Arg::Open(var) => var.ty,
            Arg::Settled(v) => v,
        };
        let told = self.proposed.iter().flatten().chain(over).copied();
        let mut all = (self.args.iter().map(arg)).chain(told).chain([self.whole]);
        all.any(|v| tc.m.subst(v, face) != v)
    }

    fn under(&self, tc: &mut Tc, face: Subst) -> Copied {
        let (mut it, m) = (self.clone(), &mut *tc.m);
        it.whole = m.subst(it.whole, face);
        for arg in &mut it.args {
            match arg {
                Arg::Open(var) => var.ty = m.subst(var.ty, face),
                Arg::Settled(v) => *v = m.subst(*v, face),
            }
        }
        for v in it.settled.iter_mut().chain(&mut it.proposed).flatten() {
            *v = m.subst(*v, face);
        }
        it.open = open_of(&it.args);
        it
    }
}

/// The value, or the λ to which it folds, so that no redex is written around that.
pub fn bare_lambda(tc: &mut Tc, v: Val) -> Val {
    let folded = tc.fold(v);
    match tc.m.view(folded) {
        View::Lam(..) => folded,
        _ => v,
    }
}

/// A lemma for the search.
#[derive(Clone)]
pub struct Fact {
    pub of: Copied,
    /// what the type ends in, over `of.open`
    pub proves: Val,
    /// it has been fitted to some goal
    pub fitted: Rc<Cell<bool>>,
    heads: Rc<OnceCell<Option<Heads>>>,
}

impl Fact {
    /// Those of `proves`, kept once they are known.
    pub fn heads(&self, tc: &mut Tc) -> Option<&Heads> {
        let within = || tc.heads_within(Some(&self.of.open), self.proves);
        self.heads.get_or_init(within).as_ref()
    }
}

/// A value of the call's context that may fill an argument of its type.
#[derive(Clone)]
pub struct Given {
    pub val: Val,
    pub ty: Val,
    /// none if a tactic has added it to those that are listed
    pub entry: Option<usize>,
    /// it is used by a round or a proof that stands
    pub filled: Rc<Cell<bool>>,
    /// of a variable, its level
    pub variable: Option<u32>,
}

impl Given {
    pub fn new(val: Val, ty: Val, entry: Option<usize>) -> Given {
        Given {
            val,
            ty,
            entry,
            filled: Rc::default(),
            variable: None,
        }
    }
}

#[derive(Clone, Default)]
pub struct Lists {
    pub equations: Rc<Equations>,
    pub givens: Vec<Given>,
    pub facts: Rc<[Fact]>,
}

impl Lists {
    /// The lists under a face. All keep their numbers, and share `fitted` and `filled` with these.
    pub fn under(&self, tc: &mut Tc, face: Subst) -> Lists {
        let given = |it: &Given| Given {
            val: tc.m.subst(it.val, face),
            ty: tc.m.subst(it.ty, face),
            ..it.clone()
        };
        let mut lists = Lists {
            equations: self.equations.clone(),
            givens: self.givens.iter().map(given).collect(),
            facts: self.facts.clone(),
        };
        let moves = |it: &Equation| it.of.moves(tc, face, &[it.from, it.to, it.ty]);
        if self.equations.iter().any(moves) {
            let equations = Vec::from_iter(self.equations.iter().map(|it| it.under(tc, face)));
            lists.equations = Rc::new(Equations::new(tc, equations));
        }
        if !(self.facts.iter()).any(|it| it.of.moves(tc, face, &[it.proves])) {
            return lists;
