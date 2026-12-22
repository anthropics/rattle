


















































                .with("@abstract", Part::Ref(d.0)),
                .with("definition", row.map_or(Part::Ref(d.0), Part::Item))
                .with("in_a_signature", Part::Flag(self.stands.signature))
                Arg::Open(var) => var.ty = m.subst(var.ty, face),
                Arg::Settled(v) => *v = m.subst(*v, face),
                fitted: it.fitted.clone(),
                heads: heads.unwrap_or_default(),
                of: it.of.under(tc, face),
                proves,
            ("brought_by", self.by.map_or(Part::Absent, quoted)),
            ("item", self.item.map_or(Part::Absent, Part::Item)),
            ("written", self.written()),
            (it, laid)
            *v = m.subst(*v, face);
            ..it.clone()
            applied: vec![false; has.equations.len()],
            Arg::Open(var) => var.ty,
            Arg::Settled(v) => v,
            at_what_fired: Rc::default(),
            back,
            barred: Vec::new(),
            by_eta: Default::default(),
            cut: Vec::new(),
            cut_at_the_count: false,
            entry,
            entry,
            equations: self.equations.clone(),
            Fact {
            facts: self.facts.clone(),
            false => No::new(kind, class, "axiom-to-open", at).with("axiom", Part::Ref(d.0)),
            filled: Rc::default(),
            gave_up: false,
            give_up_at: u64::MAX,
            givens: self.givens.iter().map(given).collect(),
            has,
            in_brackets: it.in_brackets[..].into(),
            kept: Default::default(),
            late: None,
            left: (HEIGHT, FITS),
            lemma,
            let equations = Vec::from_iter(self.equations.iter().map(|it| it.under(tc, face)));
            let heads = (proves == it.proves).then(|| it.heads.clone());
            let laid = self.open_some(it.ty, &[], usize::MAX);
            let proves = tc.m.subst(it.proves, face);
            levels: it.levels[..].into(),
            listed,
            lists.equations = Rc::new(Equations::new(tc, equations));
            match arg {
            most_rounds: usize::MAX,
            opened,
            return lists;
            return Ok(self.holder(d).unwrap_or(d));
            rewrites: false,
            rounds: Default::default(),
            search: Default::default(),
            spent: false,
            taken,
            told: Default::default(),
            tried: Vec::new(),
            true => No::new(kind, class, "definition-to-open-does-not-unfold-here", at)
            ty,
            ty: it.ty,
            ty: tc.m.subst(it.ty, face),
            under_a_face: false,
            val,
            val: tc.m.subst(it.val, face),
            variable: None,
            }
            }
        !self.spent
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.listed[self.has.equations[equation].of.entry]
        (it.known).get_or_init(|| tc.premises_of(&self.lemma, it.ty, &it.settled))
        (self.applied.clone(), filled.collect())
        (self.gave_up, self.spent) = (true, true);
        (self.has.givens.iter().zip(filled)).for_each(|(it, was)| it.filled.set(was));
        (self.settled.iter().chain(&self.proposed)).all(Option::is_none)
        ])
        _ => v,
        all.any(|v| tc.m.subst(v, face) != v)
        at: Place,
        at: Place,
        at_need: bool,
        at_need: bool,
        at_need: bool,
        at_need: bool,
        entries::read(self, items, at, at_need, kept)
        equations::for_a_search(self, kept, rules)
        equations::opened(self, heads, givens, at_need)
        Err(no)
        for arg in &mut it.args {
        for v in it.settled.iter_mut().chain(&mut it.proposed).flatten() {
        Given {
        givens: &[Given],
        givens: &[Given],
        heads: Vec<Unopened>,
        heads: Vec<Unopened>,
        if !(self.facts.iter()).any(|it| it.of.moves(tc, face, &[it.proves])) {
        if self.equations.iter().any(moves) {
        if self.unfolds_here(d) {
        it
        it.open = open_of(&it.args);
        it.whole = m.subst(it.whole, face);
        items: &[&Entry],
        items: &[&Entry],
        kept: Option<&mut Vec<Unopened>>,
        kept: Option<&mut Vec<Unopened>>,
        kept: Vec<Unopened>,
        kept: Vec<Unopened>,
        let (kind, class) = (Kind::RewriteNoOccurrence, Class::EntryUnusable);
        let (mut it, m) = (self.clone(), &mut *tc.m);
        let (mut vars, mut shown) = (self.vars(false), Binds::default());
        let (term, ty) = self.at_level_0(self.cx, (f.term, f.ty), &f.levels);
        let arg = |it: &Arg| match *it {
        let fact = |it: &Fact| {
        let filled = self.has.givens.iter().map(|it| it.filled.get());
        let found = noted.levels_at_last(tc, cx, self.whole, &self.levels, &self.settled_levels);
        let given = |it: &Given| Given {
        let heads = heads.into_iter().map(laid).collect();
        let it = &*self.premise;
        let laid = |it: Unopened| {
        let moves = |it: &Equation| it.of.moves(tc, face, &[it.from, it.to, it.ty]);
        let mut all = (self.args.iter().map(arg)).chain(told).chain([self.whole]);
        let mut lists = Lists {
        let mut no = match self.is_sealed(d) {
        let one = |p: &u32| found.iter().find(|it| it.0 == *p).map(|it| it.1);
        let row = self.looks.row_of(Kernel::Sealed(self.m.outer_id(d.0).1));
        let told = self.proposed.iter().flatten().chain(over).copied();
        let within = || tc.heads_within(Some(&self.of.open), self.proves);
        lists
        lists.facts = self.facts.iter().map(fact).collect();
        no.says_little = Some(antt_tree::call::No::STANDS);
        Part::Row(vec![
        quoted(self.whole)
        Rules {
        rules: &Rules,
        rules: &Rules,
        self.applied = applied;
        self.applied = vec![false; equations.len()];
        self.dropped(text, term, ty);
        self.give_up_at.saturating_add(PAST_THE_COUNT)
        self.has.equations = Rc::new(Equations::new(tc, equations));
        self.heads.get_or_init(within).as_ref()
        self.kept.forget_the_equations();
        self.late.as_ref().is_none_or(|it| it.asked())
        self.left.1 = self.left.1.saturating_sub(n);
        self.levels.iter().map(one).collect()
        self.listed_as(equation).part()
        self.spent |= self.left.1 < n;
        shown
        tc.instance(tc.cx, vars, (part, part), &mut shown);
        Unopened {
        vars.sides = true;
        Vars::new(&self.open, &self.levels, peels)
        View::Lam(..) => folded,
        }
        }
        }
        }
        }
        }
        }
        }
        };
        };
        };
        };
        };
        };
    ) -> (Vec<Equation>, Vec<(NoEquation, bool)>) {
    ) -> (Vec<Equation>, Vec<(NoEquation, bool)>);
    ) -> Res<Entries> {
    ) -> Res<Entries>;
    ) -> Result<Opened, NoEquation> {
    ) -> Result<Opened, NoEquation>;
    /// `at_need`: a premise at a declared record type stays open, if the conclusion shows all that its type shows.
    /// `proves`: a round of ↔ steps may put `Unit` for its statement
    /// a count of steps past which rounds return what they have, and whether it was passed
    /// a stack of the givens that the proof or instance under way uses
    /// An argument that matching the side leaves unknown; `true` if the reading under binders would find it.
    /// As a finding's `Entry`.
    /// At a place under a face that assumes something of the call's context, these are the lists under that face.
    /// by a path or by `↔`
    /// For each argument, whether it is a premise. It is worked out once, for all clones.
    /// for each equation, whether it is used by a round that stands
    /// Hands the entry to the kernel by itself, since it may not stand in the answer.
    /// it has been fitted to some goal
    /// it is used by a round or a proof that stands
    /// it names a definition that cannot be opened here: the refusal of [`ReadsRules::to_open`]
    /// it names a definition, or a `where` function, that is opened
    /// marked `←`
    /// No given has told an argument.
    /// none if a tactic has added it to those that are listed
    /// of a bare name: what it names
    /// of a variable, its level
    /// one for each of `listed`
    /// one for each side condition left unproved at a limit: `true` for the fits, `false` for the height, with the equation that asked
    /// Pays `n` fits, or all that are left and sets `spent`. Whether the search may go on.
    /// Puts these in the place of the equations, and forgets what was known of those.
    /// Reads a list: for `simp`, or, with `kept`, for a search, which has no equation until it hands `kept` to `equations_of`.
    /// the bare name of a `where` function that ends in `A ↔ B`
    /// The copies of each lemma over the givens, in the order of `heads`.
    /// The count of steps at which a match or a walk stops in its course.
    /// The definition whose calls are opened for the name `d`; refused if `d` does not unfold here.
    /// the definitions whose calls a round opens
    /// the earlier entry that is the same and stands for this one, or this one
    /// The equation's entry, for a finding.
    /// The equations by which `search` rewrites; and, with their marks, the entries that end in a path, cannot serve, and are owed to no set.
    /// the givens that were chosen; of a fact that is a given, also itself
    /// the height and the fits that the side condition under way has left, and whether the fits have run out
    /// The lemma's levels in their order, if the match and the givens tell them all.
    /// the lemma's type
    /// the list itself writes it, here or further on
    /// The lists under a face. All keep their numbers, and share `fitted` and `filled` with these.
    /// the path type does not show both ends
    /// the place in hand lies under a face
    /// the places at fault in a line were not sorted out, for want of steps before `give_up_at`
    /// The rounds are those of `search`, which bounds their number and bars equations.
    /// the set that brought it, as the list writes that; none if the list writes the entry itself
    /// The side to find is a bare argument. With a finding's `EntryIs`.
    /// the text, `←` included
    /// the type along the path is not constant
    /// these two are those of [`Function`]
    /// these two as `fired` and `late` of `LooksUp`
    /// these two for `simp` alone, which has at least one equation
    /// those of `args` that are open
    /// Those of `proves`, kept once they are known.
    /// What a match is to find.
    /// What a part of the lemma's type shows of the arguments and levels, as it is written.
    /// what it names, if it is a bare name
    /// What the givens tell of each argument: a value that has its type, or one that can be held to its type only at an instance.
    /// what the type ends in, over `of.open`
    /// Whether it, or one of these values over its arguments, is another under the face.
    /// Whether late fits count. To ask marks them as wanted.
    Bare(&'static str),
    Equation { given: Option<usize> },
    Fact { given: Option<usize>, proves: bool },
    fn entries(
    fn entries(
    fn equations_of(
    fn equations_of(
    fn goes_to_the_kernel(&mut self, text: TmId, f: &Function) {
    fn goes_to_the_kernel(&mut self, text: TmId, f: &Function);
    fn moves(&self, tc: &mut Tc, face: Subst, over: &[Val]) -> bool {
    fn opened_all(
    fn opened_all(
    fn to_open(&mut self, d: DefId, at: Place) -> Res<DefId> {
    fn to_open(&mut self, d: DefId, at: Place) -> Res<DefId>;
    fn under(&self, tc: &mut Tc, face: Subst) -> Copied {
    heads: Rc<OnceCell<Option<Heads>>>,
    item: Option<Item>,
    known: OnceCell<Vec<bool>>,
    let folded = tc.fold(v);
    LineVaries,
    match tc.m.view(folded) {
    NoEnds,
    Part::Clipped(Part::Text(text).into(), 60)
    premise: Rc<Premise>,
    pub a_where_pair: bool,
    pub applied: Vec<bool>,
    pub args: Vec<Arg>,
    pub at_what_fired: Rc<HeldBack>,
    pub back: bool,
    pub barred: Vec<usize>,
    pub by: Option<TmId>,
    pub by_eta: crate::simp::ByEta,
    pub cut: Vec<(bool, Option<usize>)>,
    pub cut_at_the_count: bool,
    pub entry: Option<usize>,
    pub entry: usize,
    pub entry: usize,
    pub entry: usize,
    pub equations: Rc<Equations>,
    pub equations: Vec<Equation>,
    pub facts: Rc<[Fact]>,
    pub facts: Vec<Fact>,
    pub filled: Rc<Cell<bool>>,
    pub first: usize,
    pub fitted: Rc<Cell<bool>>,
    pub fn breaks_off_at(&self) -> u64 {
    pub fn counts(&mut self, n: u32) -> bool {
    pub fn entry(&self, equation: usize) -> Part {
    pub fn gives_up(&mut self) {
    pub fn heads(&self, tc: &mut Tc) -> Option<&Heads> {
    pub fn is_plain(&self) -> bool {
    pub fn levels_by(&self, tc: &mut Tc, cx: Cx, noted: &Binds) -> Option<Vec<Level>> {
    pub fn listed_as(&self, equation: usize) -> &Listed {
    pub fn marks(&self) -> Marks {
    pub fn new(lemma: Lemma, it: &Function, entry: usize, back: bool, taken: Taken) -> Unopened {
    pub fn new(val: Val, ty: Val, entry: Option<usize>) -> Given {
    pub fn of(has: Lists, opened: Rc<[DefId]>, listed: Rc<[Listed]>) -> Rules {
    pub fn part(&self) -> Part {
    pub fn premise(&self, tc: &mut Tc) -> &[bool] {
    pub fn put_marks(&mut self, (applied, filled): Marks) {
    pub fn reads_late(&self) -> bool {
    pub fn rewrite_by(&mut self, tc: &mut Tc, equations: Vec<Equation>) {
    pub fn shown_in(&self, tc: &mut Tc, part: Val) -> Binds {
    pub fn under(&self, tc: &mut Tc, face: Subst) -> Lists {
    pub fn vars(&self, peels: bool) -> Vars<'_> {
    pub fn written(&self) -> Part {
    pub gave_up: bool,
    pub give_up_at: u64,
    pub givens: Vec<Given>,
    pub givens: Vec<Given>,
    pub has: Lists,
    pub heads: Vec<Head>,
    pub in_brackets: Rc<[bool]>,
    pub in_brackets: Rc<[bool]>,
    pub kept: crate::simp::Kept,
    pub late: Option<Rc<HeldBack>>,
    pub left: (u32, u32),
    pub lemma: Lemma,
    pub lemma: Lemma,
    pub levels: Rc<[u32]>,
    pub levels: Rc<[u32]>,
    pub listed: Rc<[Listed]>,
    pub listed: Vec<Listed>,
    pub most_rounds: usize,
    pub of: Copied,
    pub open: Vec<Var>,
    pub opened: Rc<[DefId]>,
    pub opened: Vec<DefId>,
    pub opens: Option<DefId>,
    pub proposed: Vec<Option<Val>>,
    pub proves: Val,
    pub rewrites: bool,
    pub roles: Vec<Role>,
    pub rounds: crate::simp::Rounds,
    pub search: crate::search::State,
    pub settled: Vec<Option<Val>>,
    pub settled_by: Vec<usize>,
    pub settled_levels: Vec<(u32, Level)>,
    pub shut: Option<Box<No>>,
    pub spent: bool,
    pub taken: Taken,
    pub told: crate::simp::Told,
    pub tried: Vec<usize>,
    pub ty: Val,
    pub ty: Val,
    pub under_a_face: bool,
    pub val: Val,
    pub variable: Option<u32>,
    pub whole: TmId,
    pub whole: Val,
    pub why: Unfit,
    pub written: bool,
    settled: Vec<Option<Val>>,
    ty: Val,
    Unshown(Name, bool),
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A call's list as equations, givens, facts and definitions to open (s4 §4.13), and the state that rewriting and the search for side
//! conditions share. `simp`, `search`, `hlevel`, `assumption` and `rw` read their lists here.
/// A lemma as it is listed, before givens have settled any argument.
/// A lemma at one choice of givens for its arguments at declared record types, the other arguments open.
/// A lemma for the search.
/// A value of the call's context that may fill an argument of its type.
/// An entry of the list, in which sets have given way to their members. The fields named `entry` count among these.
/// An entry whose type ends as an equation's does, and by which nothing can be rewritten.
/// Equations, facts, and the first equation that was passed over for its bare side.
/// How far a match or a walk that is under way may run past [`Rules::give_up_at`], in steps.
/// How many lemmas deep the search for one side condition goes, and how many fits it makes.
/// The lists, with what rounds and searches that call one another have to share.
/// The value, or the λ to which it folds, so that no redex is written around that.
/// What a lemma is taken for. `given`: where it stands among the givens, if it is one as well.
/// What a message shows of a text of the list: 60 bytes at most.
/// What has served: for each equation whether it was applied, for each given whether it was used.
/// What notes, refusals and the hover have to know of an entry.
/// Which arguments are premises. It is asked of the type outside all faces, since under one the type may take more arguments.
impl Copied {
impl Fact {
impl Given {
impl Listed {
impl Lists {
impl ReadsRules for Tc<'_, '_> {
impl Rules {
impl Unopened {
mod copies;
mod entries;
mod equations;
pub const FITS: u32 = 200;
pub const HEIGHT: u32 = 3;
pub const PAST_THE_COUNT: u64 = 250_000;
pub enum Taken {
pub enum Unfit {
pub fn bare_lambda(tc: &mut Tc, v: Val) -> Val {
pub fn quoted(text: TmId) -> Part {
pub struct Copied {
pub struct Entries {
pub struct Fact {
pub struct Given {
pub struct Listed {
pub struct Lists {
pub struct NoEquation {
pub struct Role {
pub struct Rules {
pub struct Unopened {
pub trait ReadsRules {
pub type Marks = (Vec<bool>, Vec<bool>);
pub use equations::{Equation, Equations, Gives, Round};
struct Premise {
type Opened = (Vec<Equation>, Vec<Fact>, Option<NoEquation>);
use antt_tree::finding::Kind;
use antt_tree::rows::Kernel;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{Cx, DefId, Level, Name, Subst, Val, View};
use crate::lemma::{Arg, Lemma, open_of};
use crate::list::{Entry, Function, Head};
use crate::matcher::{Binds, Heads, HeldBack, Var, Vars};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use std::cell::{Cell, OnceCell};
use std::rc::Rc;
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
