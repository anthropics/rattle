// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a tactic works with: the machine of its task, the call's context, and what it may ask beside.
//! Values are asked of the machine itself: `tc.m.view`, `force`, `open`, `step`, `to_call`, `conv`, `type_of`, `quote`,
//! `eval_in`, `assume`, `define`, `under`.

use crate::no::{Class, Fields, No, Part, Res};
use crate::task::with_levels;
use antt_refiner::Solver;
use antt_tree::call::{Around, Follows, For, Stands, Terms};
use antt_tree::finding::Kind;
use antt_tree::ids;
use antt_tree::looks::Looks;
use antt_tree::rows::{Implicit, Kernel, Row};
use antt_tree::syntax::TmId;
use antt_tree::{Place, Tree};
use antt_values::{
    At, BlankId, ConId, Cx, DataId, DefId, FIRST_BLANK, Level, Machine, Name, Node, RecId, Sort,
    Tm, Val, View, Writer,
};

/// No context is so deep: variables from here on stand in none.
pub const RIGID: u32 = 1 << 30;
/// The units of the machine's meter in one step.
pub(crate) const UNITS: u64 = 5;
/// By how many steps a call may move its ceiling for work that it does a second time.
const MORE: u64 = 1_000_000;

pub struct Tc<'a, 'h> {
    pub m: &'a mut Machine<'h>,
    /// where the call stands
    pub cx: Cx,
    /// the same, also while one tactic works for another under binders
    pub(crate) of_the_call: Cx,
    /// the depth to which the call has gone under its goal's binders before it took its list
    pub entered: u32,
    /// `NONE` in a shape that states its type
    pub goal: Val,
    /// the whole call, and the tactic's name in it
    pub at: Place,
    pub name_at: Place,
    /// as given, or else by default
    pub options: Vec<u64>,
    pub stands: Stands,
    /// the call begins with `only`, and some variable stands around it
    pub by_its_list_alone: bool,
    /// the levels of the hypotheses, in their order; a tactic adds those of the goal's binders that it enters.
    /// To be read after [`Tc::needs_the_hypotheses`].
    pub reach: Vec<u32>,
    /// the same, were there no `only`
    pub written: Vec<u32>,
    /// the variables of the text, each with its level
    pub bound: &'a [(antt_tree::syntax::Var, Option<u32>)],
    /// of each entry
    pub names: Vec<Name>,
    pub entries: &'a [antt_tree::call::Entry],
    pub placed: &'a [(u32, u32)],
    /// the definitions of the declaration in hand: `where`-bound functions and what a block shares
    pub locals: Vec<DefId>,
    pub local_names: Vec<&'a str>,
    pub local_rows: &'a [antt_tree::call::Local],
    /// what is open outside the call: the first blanks
    pub open: &'a [antt_tree::call::Open],
    pub(crate) made: antt_values::Map<DefId, crate::calls::Made>,
    pub(crate) clauses: crate::clauses::Clauses,
    /// `rw` seeks the places of its last equation: no search follows that may need what this one passes by
    pub reads_texts: bool,
    pub(crate) ways: crate::calls::Ways,
    pub(crate) unchanged: antt_values::Map<(Tm, u32), Val>,
    pub tree: &'a Tree,
    pub looks: &'a dyn Looks,
    pub(crate) around: &'a mut dyn Around,
    pub(crate) solver: Solver,
    /// the first level parameter that is no parameter of the declaration, nor open outside
    pub first_pattern: u32,
    /// how many level parameters the declaration has, and how many levels are open outside the call
    pub outside: (u32, u32),
    pub(crate) pattern_bounds: Vec<(u32, Level)>,
    pub(crate) rigid: u32,
    pub(crate) look_ups: u64,
    pub(crate) looked_up: antt_values::Map<Tm, Option<Val>>,
    /// a look-up that has not been made yet finds nothing
    pub(crate) asks_nothing_new: bool,
    /// by a round of `simp` over its goal
    pub refused_a_line: bool,
    /// of definitions and records, which of their first arguments stand in `⦃ ⦄`
    pub(crate) brackets: antt_values::Map<u32, u64>,
    pub matcher: crate::matcher::State,
    pub(crate) normals: crate::written::Written,
    pub(crate) rests: Vec<(TmId, Option<Val>)>,
    pub(crate) dropped: Vec<(TmId, Tm, Val)>,
    pub(crate) replaced: Vec<(TmId, Tm, Tm)>,
    pub notes: Vec<(Place, &'static str, Fields)>,
    /// what is dropped unless it stands in what the tactic gives
    pub(crate) asked: Vec<(TmId, Tm, Val)>,
    /// a data type whose derived definitions were wanted, and were refused when it was declared
    pub underived: Option<(DataId, u32)>,
    /// this run seeks advice
    pub(crate) advice: bool,
    /// and an earlier run has given the refusal
    pub is_refused: bool,
    /// advice was wanted, and is left to another run
    pub(crate) unadvised: std::cell::Cell<bool>,
    /// a last try was left out, since the call is brief or has a second course to come
    pub(crate) left_out: std::cell::Cell<bool>,
    /// a step was broken off at a bound
    pub met_a_bound: bool,
    /// [`crate::Code::tries_again`]
    pub(crate) tries_again: bool,
    pub(crate) unchecked: bool,
    /// in [`Tc::by_spelling`]
    pub(crate) spells: bool,
    /// what [`Tc::allows_more`] has allowed
    pub(crate) allowed: u64,
    pub(crate) told_what_is_open: bool,
    pub(crate) hovered: Option<(&'static str, Fields)>,
    /// the entries at blanks, by their texts and first numbers
    pub(crate) opened: Vec<((TmId, u32, u32), crate::list::Opened)>,
    /// those that have not been settled for the last time
    pub(crate) unsettled: Vec<(TmId, Vec<(BlankId, For)>, Vec<Level>)>,
    /// for an editor: see `Around::was_read_as`
    pub(crate) read_as: Vec<(TmId, u32, Tm, Val)>,
    /// the number by which an answer names each of their blanks
    pub numbers: Vec<(BlankId, u32)>,
    pub(crate) level_numbers: Vec<(u32, u32)>,
    /// what the other blanks of the task stand for, for words
    pub(crate) origins: Vec<(BlankId, Fields)>,
    pub(crate) level_origins: Vec<(u32, (antt_tree::Item, Place, u32))>,
    /// the count of steps at which the nearest ceiling stands that is the call's, or that it has set
    pub(crate) ceiling: u64,
    /// In a second course: the steps that the call asks for, and the default. [`Tc::steps`] then counts fewer steps by that ratio, so each
    /// share of steps goes further.
    pub(crate) stretch: Option<[u64; 2]>,
    /// what it is deciding, as a form, for a call that breaks off
    pub doing: Part,
    pub(crate) refused: Option<Box<No>>,
    /// what is told if a rest is refused
    pub later: Vec<(antt_tree::call::Remark, (Place, &'static str, Fields))>,
}

/// [`Tc::within`], for whoever holds the `Tc`.
pub fn within<'a, 'h: 'a, S, T>(
    holder: &mut S,
    tc: impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    steps: u64,
    work: impl FnOnce(&mut S) -> T,
) -> Option<T> {
    let (doing, notes) = (tc(holder).doing.clone(), tc(holder).notes.len());
    let done = up_to(holder, &tc, (steps, false), work);
    tc(holder).doing = doing;
    if done.is_none() {
        tc(holder).notes.truncate(notes);
    }
    done
}

/// [`within`], but [`Tc::doing`] stays as the work left it; if it is the `whole` call's, so does its refusal.
pub fn up_to<'a, 'h: 'a, S, T>(
    holder: &mut S,
    tc: &impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    (steps, whole): (u64, bool),
    work: impl FnOnce(&mut S) -> T,
) -> Option<T> {
    let refused = tc(holder).refused.take();
    let (around, now) = (tc(holder).ceiling, tc(holder).charged());
    tc(holder).ceiling = around.min(now.saturating_add(steps));
    let units = tc(holder).more(steps).saturating_mul(UNITS);
    let (narrowed, roads) = (
        tc(holder).m.narrow(units),
        tc(holder).matcher.other_roads.on,
    );
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(holder)));
    tc(holder).matcher.other_roads.on &= roads || result.is_ok();
    if !whole {
        tc(holder).refused = refused;
    }
    let done = tc(holder).m.widen(narrowed, result);
    tc(holder).ceiling = around;
    tc(holder).met_a_bound |= done.is_none();
    done
}

/// What `work` gives, unless it nests deeper than a call may.
pub fn not_too_deep<'a, 'h: 'a, S, T>(
    holder: &mut S,
    tc: impl Fn(&mut S) -> &mut Tc<'a, 'h>,
    work: impl FnOnce(&mut S) -> T,
) -> Option<T> {
    let (around, narrowed) = (tc(holder).ceiling, tc(holder).m.narrow(u64::MAX));
    let roads = tc(holder).matcher.other_roads.on;
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(holder)));
    tc(holder).matcher.other_roads.on &= roads || result.is_ok();
    let too_deep = |it: &Box<dyn std::any::Any + Send>| {
        it.downcast_ref() == Some(&antt_values::Limit::Nesting)
    };
    let gives_up = result.as_ref().err().is_some_and(too_deep);
    tc(holder).ceiling = around;
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        tc(holder).m.widen(narrowed, result)
    }));
    done.unwrap_or_else(|it| {
        if gives_up {
            None
        } else {
            std::panic::resume_unwind(it)
        }
    })
}

impl<'a, 'h> Tc<'a, 'h> {
    // Terms and types.

    pub fn mk(&mut self, node: Node<'_>) -> Tm {
        self.m.out().mk(node)
    }

    /// Whether the entry of this level was handed over. If not, nothing names it, and its type has no term and equals no other.
    pub fn in_sight(&self, level: u32) -> bool {
        (self.entries.get(level as usize)).is_none_or(|it| it.ty.is_some())
    }

    /// The variable of this level, as a term of `cx`.
    pub fn var(&mut self, cx: Cx, level: u32) -> Tm {
        self.m.out().var(cx.depth - 1 - level)
    }

    pub fn app(&mut self, f: Tm, args: &[Tm]) -> Tm {
        if args.is_empty() {
            f
        } else {
            self.m.out().app(f, args)
        }
    }

    pub fn def(&mut self, d: DefId, levels: &[Level]) -> Tm {
        let levels = self.m.levels(levels);
        self.m.reference(Node::Def(d, levels))
    }

    /// The kernel's typing, in `cx`. `Err`: the kind of its refusal.
    pub fn check(&mut self, cx: Cx, t: Tm, ty: Val) -> Result<(), &'static str> {
        self.typing(cx, t, |m| m.check_in(cx, t, ty))
    }

    /// What `work` gives if [`Tc::check`], [`Tc::infer`] and [`Tc::sort`] compare terms as the task does, which tells two elements of an
    /// empty type apart by how they are written. To the kernel they are equal.
    pub fn by_spelling<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.spells, true);
        let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(self)));
        self.spells = outer;
        done.unwrap_or_else(|it| std::panic::resume_unwind(it))
    }

    fn typing<T>(
        &mut self,
        cx: Cx,
        t: Tm,
        ask: impl FnOnce(&mut Machine<'h>) -> Result<T, antt_values::limit::No>,
    ) -> Result<T, &'static str> {
        self.typed(cx, t)?;
        // (if `ask` unwinds, `Machine::stopped` puts the flag back)
        let outer = self.m.reads_empty_types;
        self.m.reads_empty_types &= self.spells;
        let it = ask(self.m);
        self.m.reads_empty_types = outer;
        it.map_err(|no| no.0)
    }

    /// Whether the term is a proof of the call's goal. The kernel itself is asked, if nothing is open: its check may be long,
    /// and is no work of the call's.
    pub fn check_the_proof(&mut self, t: Tm) -> Result<(), &'static str> {
        self.typed(self.cx, t)?;
        let closed = self.m.open_blanks() == [0; 2];
        let t = if closed { self.m.zonk(self.cx, t) } else { t };
        let asked = closed.then(|| self.written_down(&[Some(t)]));
        match asked.and_then(|it| self.around.holds(&it)) {
            Some(holds) => holds.then_some(()).ok_or("TypeMismatch"),
            None => self.check_what_is_made(self.cx, t, self.goal),
        }
    }

    /// The same as `check`, by the kernel's rule also in [`Tc::by_spelling`].
    pub fn check_what_is_made(&mut self, cx: Cx, t: Tm, ty: Val) -> Result<(), &'static str> {
        let outer = std::mem::take(&mut self.m.reads_empty_types);
        let it = self.check(cx, t, ty);
        self.m.reads_empty_types = outer;
        it
    }

    pub fn infer(&mut self, cx: Cx, t: Tm) -> Result<Val, &'static str> {
        self.typing(cx, t, |m| m.infer_in(cx, t))
    }

    /// It names no variable that was bound at no type (`NONE`).
    fn typed(&self, cx: Cx, t: Tm) -> Result<(), &'static str> {
        let untyped = |l| {
            self.m.type_at(cx, l) == Val::NONE
                && self.m.terms.mentions(t, cx.depth - 1 - l, cx.depth - l)
        };
        let first = cx.depth.saturating_sub(self.m.terms.loose(t));
        if (first.max(self.cx.depth)..cx.depth).any(untyped) {
            Err("TypeMismatch")
        } else {
            Ok(())
        }
    }

    /// Of a term that is to be a type.
    pub fn sort(&mut self, cx: Cx, t: Tm) -> Result<Sort, &'static str> {
        self.typing(cx, t, |m| m.sort_in(cx, t))
    }

    /// A variable that stands in no context: a pattern's, or what stands for a proof to be found.
    pub fn rigid(&mut self, ty: Val) -> (u32, Val) {
        self.rigid += 1;
        let level = RIGID + self.rigid - 1;
        (level, self.m.var(level as usize, ty))
    }

    /// The level of the next variable that `rigid` makes.
    pub fn next_rigid(&self) -> u32 {
        RIGID + self.rigid
    }

    /// Whether the blank stands in the context in hand, or in a front of it.
    pub fn is_of_the_call(&self, b: BlankId) -> bool {
        self.m.is_made_from(self.cx, self.m.row(b).cx)
    }

    /// Whether the constructor is of the declaration of this type, which is in head form.
    pub fn builds(&self, c: ConId, ty: Val) -> bool {
        matches!(self.m.view(ty), View::Data(d, ..) if d == self.m.con_ref(c).data)
    }

    /// Whether this parameter of a pattern has a least value.
    pub fn has_a_bound(&self, p: u32) -> bool {
        self.pattern_bounds.iter().any(|it| it.0 == p)
    }

    /// The parameter that stands for a lemma's level number `j` while it is matched.
    pub fn pattern_level(&self, j: u32) -> u32 {
        let p = self.first_pattern + j;
        if p >= antt_tree::call::NAMED_LEVELS {
            antt_values::limit::limit(antt_values::Limit::Ids)
        }
        p
    }

    /// Whether it assumes a symbol, or something of the call's own dimensions.
    pub fn assumes_of_the_call(&self, s: antt_values::Subst) -> bool {
        self.m.held_by(s) != antt_values::Held::NONE
            || self.m.entries(s).any(|it| it.0 < self.cx.depth)
    }

    // Items. Each look records its read.

    /// A definition of the prelude by its whole name.
    pub fn built_in(&mut self, whole: &str) -> Option<DefId> {
        Some(self.m.def_id(self.looks.built_in(whole)?))
    }

    pub fn sort_id(&mut self, s: ids::Sort) -> (DataId, u32) {
        (self.m.data_id(s.data), s.sort)
    }

    pub fn row_of_def(&self, d: DefId) -> Option<&'a Row> {
        let looks = self.looks;
        Some(looks.row(looks.row_of(Kernel::Def(self.m.outer_id(d.0).1))?))
    }

    /// Whether argument `k` of this head, one of the first 64, stands in `⦃ ⦄`.
    pub fn in_brackets(&mut self, head: Val, k: usize) -> bool {
        use antt_values::Kind::{Call, Op, Record, RecordPart, Rigid};
        let of = match self.m.kind_of(head) {
            Some(Rigid | Call | Op) => Kernel::Def,
            Some(Record | RecordPart) => Kernel::Record,
            _ => return false,
        };
        let (item, looks) = (self.m.aux(head), self.looks);
        let marks = *self.brackets.entry(item).or_insert_with(|| {
            let row = looks.row_of(of(self.m.outer_id(item).1));
            let marks = row.iter().flat_map(|&it| &looks.row(it).telescope);
            let marked = |it: &Option<Implicit>| it.as_ref().is_some_and(|it| it.instance);
            (marks.take(64).zip(0..)).fold(0, |all, (it, k)| all | u64::from(marked(it)) << k)
        });
        marks >> k & 1 == 1
    }

    /// The whole name of a definition, data type or record.
    pub fn name_of(&self, item: u32) -> &'a str {
        let (table, id) = self.m.outer_id(item);
        let table = [ids::Table::Def, ids::Table::Data, ids::Table::Record][usize::from(table)];
        self.looks.name_of(ids::Ref(table, id))
    }

    pub fn local_name(&self, d: DefId) -> Option<&'a str> {
        Some(self.local_names[self.locals.iter().position(|&it| it == d)?])
    }

    /// The call's author could not write this field.
    pub fn field_hidden(&self, r: RecId, k: u32) -> bool {
        self.looks.field_is_hidden(self.m.outer_id(r.0).1, k)
    }

    /// The record opens this field for the call's author.
    pub fn looks_through(&self, r: RecId, k: u32) -> bool {
        self.looks.looks_through(self.m.outer_id(r.0).1, k, None)
    }

    pub fn unfolds_here(&mut self, d: DefId) -> bool {
        match self.is_sealed(d) {
            true => self.m.unfolds(d, self.cx.held()),
            false => !self.looks.is_an_axiom(self.m.outer_id(d.0).1),
        }
    }

    pub fn is_sealed(&mut self, d: DefId) -> bool {
        self.m.is_sealed(d)
    }

    /// Of a sealed constant, the definition that holds its body.
    pub fn holder(&mut self, d: DefId) -> Option<DefId> {
        let ty = self.m.declared_type(d);
        let Node::Sub(_, _, u) = self.m.node(ty) else {
            return None;
        };
        let head = self.m.terms.head_of(u);
        (self.is_sealed(d).then(|| self.m.terms.def(head)).flatten()).map(|it| it.0)
    }

    // Steps.

    pub fn steps(&self) -> u64 {
        self.as_measured(self.m.meter.spent() / UNITS)
    }

    /// What a ceiling is held against: the steps, and what the meter charges to allowances alone.
    pub(crate) fn charged(&self) -> u64 {
        self.as_measured((self.m.meter.spent() + self.m.meter.tolls()) / UNITS)
    }

    /// The ceiling and the limit move out by these steps, which were taken in vain.
    pub fn gives_back(&mut self, steps: u64) {
        let (units, [left, aside, whole, done]) = (self.more(steps) * UNITS, self.m.meter.apart());
        self.m
            .meter
            .back([left + units, aside, whole, done.saturating_sub(units)]);
        self.ceiling = self.ceiling.saturating_add(steps);
    }

    /// The ceiling and the allowances that are running move out by these steps, up to [`MORE`] in a call; the limit stays. By how many.
    pub fn allows_more(&mut self, steps: u64) -> u64 {
        let steps = steps.min(MORE - self.allowed);
        self.allowed += steps;
        let (units, [left, aside, whole, done]) = (self.more(steps) * UNITS, self.m.meter.apart());
        (self.m.meter).back([left + units, aside, whole, done]);
        self.ceiling = self.ceiling.saturating_add(steps);
        steps
    }

    /// Counts work of the tactic's own.
    pub fn spend(&mut self, steps: u64) {
        self.m.meter.tick(steps * UNITS);
    }

    /// Adds so many to [`Tc::steps`].
    pub fn spend_as_measured(&mut self, steps: u64) {
        let units = self.more(steps).saturating_mul(UNITS);
        self.m.meter.tick(units);
    }

    /// What [`Tc::spend`] adds to [`Tc::steps`], rounded down.
    pub fn as_measured(&self, steps: u64) -> u64 {
        (self.stretch).map_or(steps, |[asked, usual]| steps.saturating_mul(usual) / asked)
    }

    /// A count, raised as far as the call asks; of a number of [`Tc::steps`], what the work really took.
    pub fn more(&self, count: u64) -> u64 {
        (self.stretch).map_or(count, |[asked, usual]| count.saturating_mul(asked) / usual)
    }

    /// What `work` gives within so many steps. It may be broken off anywhere, so it must solve nothing.
    pub fn within<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        within(self, |tc| tc, steps, work)
    }

    /// A step that the call can do without: it is broken off at [`Tc::for_a_step`], or where it nests too deep.
    pub fn a_later_step<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (steps, doing, notes) = (self.for_a_step(steps), self.doing.clone(), self.notes.len());
        let done = not_too_deep(self, |tc| tc, |tc| tc.within(steps, work));
        self.doing = doing;
        if done.is_none() {
            self.notes.truncate(notes);
            self.matcher.cut_short.set(true);
        }
        done?
    }

    /// [`Tc::within`], leaving `met_a_bound` as it was.
    pub fn a_look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let (cut, done) = (self.met_a_bound, self.within(steps, work));
        self.met_a_bound = cut;
        done
    }

    /// A look that chooses nothing: broken off, it bars no last attempt.
