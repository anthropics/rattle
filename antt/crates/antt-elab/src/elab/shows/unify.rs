

































                    antt_text::print::Names::suffixed(base, std::mem::replace(next, *next + 1))
                && met.insert(it)
                // (conversion's own binders too, so that the two sides give one name to each; one with no name takes what is left over)
                break name;
                false => {
                found |= it == m;
                None if *ts.name_str(self.binders_name(st, ts, l)) == *"_" => Variable::Nameless,
                None | Some(None) => Variable::Unwritable(self.binders_name(st, ts, l)),
                on: on.clone(),
                on_levels: on_levels.clone(),
                reason,
                Some(Some(name)) => Variable::Written(*name),
                todo.extend(mcx.entry(it).solution());
                true => base.into(),
                written[l as usize] = own;
                }
            .collect()
            .collect()
            .collect();
            .collect();
            .filter(|l| self.reach.is_an_unnamed_hypothesis(Lvl(*l)))
            .map(Option::is_none)
            .map(|l| match written.get(l as usize) {
            .map(|w| w.map(|(name, _)| name))
            _ => None,
            about,
            cx: cx.k.clone(),
            demanded: Vec::new(),
            guard: None,
            if !kept(&spelling, made && of_the_context.is_some()) && !anothers && taken.insert(name)
            if !written.contains(&own) {
            if let Tm::Meta(it) = node
            kind,
            let anothers = made && binders.contains(&name);
            let made = *spelling != *own;
            let name = ts.name(&spelling);
            let own = Some(self.binders_name(st, ts, l));
            let spelling = match !gives_way && std::mem::take(plain) {
            let ty = cx.lookup(st, n - 1 - l)?.ty;
            None => ts.name("_"),
            own: 0,
            posted: 0,
            problem,
            reach: cx.reach(),
            site,
            Some(b) => b.name,
            state: ConstraintState::Blocked {
            super::record_of_a_type_by_now(st, metas, terms, ty)
            Variable::Nameless => None,
            Variable::Unwritable(name) | Variable::AsItIs(name) => Some(name),
            Variable::Unwritable(own) => Some(fresh(&ts.name_str(own), Some(k))),
            Variable::Written(name) | Variable::AsItIs(name) => Some(name),
            written: cx.written_list(),
            {
            {
            }
            }
            }
            })
            },
            };
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.written
        (0..depth)
        (0..self.own).rev().map(|i| (i, a_dimension(i))).collect()
        (cx, site): (&Cx, Span),
        (kind, about): (ElabErrorKind, Option<About>),
        (on, on_levels): (Vec<MetaId>, Vec<LevelParam>),
        (self.written(st, ts, in_hand).iter())
        *name = Some(fresh("_", None));
        .chain(also_written.iter().copied())
        .collect()
        .collect();
        .collect();
        .collect();
        .filter_map(|v| match *v {
        .map(|(k, v)| match *v {
        .map(|l| {
        // (a tuple's component is bound under its number)
        // (conversion's own binders are no variables of the place)
        _ => AsTheyStand::Differ,
        _ => None,
        _ if met.any(|v| waits_for(st, v).is_some()) => AsTheyStand::Open,
        binder: Option<(Val, Name)>,
        family: bool,
        family: bool,
        for l in (0..depth - self.own).filter(|l| in_hand(*l)) {
        former: Former,
        found: NoUniverse,
        has: Level,
        hint: &'static str,
        in_hand: &dyn Fn(u32) -> bool,
        in_hand: &dyn Fn(u32) -> bool,
        in_hand: &dyn Fn(u32) -> bool,
        kept: &dyn Fn(&str, bool) -> bool,
        let (plain, next) = untried.entry(ts.name(base)).or_insert((true, 1));
        let a_dimension = |i| self.cx.lookup(st, i).is_some_and(|b| b.ty == Val::INTERVAL);
        let also_written = self.reach.bound_with_no_entry();
        let base = if no_name { "x" } else { own };
        let c = Constraint {
        let depth = self.cx.lvl().0;
        let depth = self.cx.lvl().0;
        let depth = self.cx.lvl().0;
        let gives_way = of_the_context.is_some_and(|k| gives_way(k, ts.name(base)));
        let gives_way = |l, name| l < written.len() && self.reach.gives_way(Lvl(l as u32), name);
        let mut written: Vec<Option<Name>> = (self.reach.writable_in(ts, depth).into_iter())
        let n = self.cx.lvl().0;
        let no_name = own == "_" || own.bytes().all(|b| b.is_ascii_digit());
        let v = cx.k.here(st, v);
        let variables: Vec<Variable> = (0..n)
        let written = self.written(st, ts, in_hand);
        loop {
        match self.cx.lookup(st, self.cx.lvl().0 - 1 - l) {
        matches!(self.state, ConstraintState::Blocked { .. })
        meta: MetaId,
        meta: MetaId,
        meta: MetaId,
        metas: &super::meta::MetaCxt,
        named_as_the_text_does(ts, &variables, &also_written, kept, &gives_way)
        None => AsTheyStand::Equal,
        on: Vec<MetaId>,
        on_levels: Vec<LevelParam>,
        problem: Problem,
        Problem::Sort { meta, level }
        r: Val,
        reason: BlockReason,
        reason: BlockReason,
        records_of(st, metas, terms, &self.cx)
        return AsTheyStand::Open;
        self.postpone(c, &on, &on_levels)
        self.reach.binders().eq(place.binders())
        self.reach.blank_that_binds(terms, lvl)
        self.reach.guest()
        self.reach.made_for(level)
        self.reach.parts(ts, unwritable)
        Some(last) if last.sides.iter().any(|&v| st.has_an_open_level(v)) => AsTheyStand::Open,
        st.solved(v)
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        st: &Reader<'_, '_>,
        super::unfold::HeldByLets::within(el, &self.reach, depth, self.cx.theory()).that_are_stuck()
        terms: &Terms,
        ts.for_each_reachable(&[t], |_, node| {
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        unwritable: &[bool],
        variable: (String, u32),
        Variable::Written(name) => Some(*name),
        wants: Level,
        written
        written.truncate((depth - self.own) as usize);
        }
        }
        }
        })
        })
        })
        });
        };
    (!w.v.waits()).then(|| st.blocker(w.v, &mut Default::default()))?
    (0..n)
    ) -> ConstraintId {
    ) -> Vec<(u32, antt_text::copy::PartOf)> {
    ) -> Vec<bool> {
    ) -> Vec<Name> {
    ) -> Vec<Option<antt_text::copy::TypeHead>> {
    ) -> Vec<Option<Name>> {
    // (for each name without a suffix, whether it has not been tried itself, and the first suffix that has not: so a thousand binders of one name ask a thousand times, not a million)
    // (last, so that none takes a name from a variable that is shown)
    ///
    /// (§5.9 ∆, the sort step)
    /// [`Constraint::written`].
    /// [`records_of`] `cx`, for printing the two sides. Built only when a message is printed, as [`Constraint::names`] is.
    /// [`super::Reach::guest`]
    /// [`super::Reach::parts`]
    /// `?m x̄ ≡ t` where `t` rigidly mentions `?m`
    /// `?m x̄ ≡ t` where `t` rigidly mentions a variable not among `x̄`: its binder's name, and its level in the comparison's context
    /// `hint`: what to write instead, where `line_hint` knows it
    /// `Γ ⊢ lhs ≡ rhs : ty` (`ty = None`: as types)
    /// `𝔽` itself
    /// `𝕀` itself, which is not a type; likewise the next two
    /// a `[φ]` itself
    /// a level equation with no solution (§5.5): the two levels as they stood when it failed.
    /// a pretype: a subtype, a partial type, a function from `𝕀` or `𝔽`, or a Π with such a side
    /// a proof, which no term shows by a name, or a binder of conversion's own that has none: it takes a name that is left over
    /// a term checked into a cubical subtype `A [φ ↦ u]`
    /// a tube of `former` against the cap, at `r`; `binder`: the tube's own dimension and its name, if the text names it
    /// a tube or face of `former` against an earlier one on `earlier`
    /// A variable that the text at `site` can write has the name that the text writes it by ([`Self::written`]). Every other variable
    /// a λ (or a path constructor's case) into an extension type: `what` names the term ("this
    /// already, or one that means something else there (`kept`: [`super::kept_from_an_unwritable_binder`]). So a binder that a match has
    /// any further applications it was solved through — its type's codomain after `depth` Π
    /// before it is recorded, or by the same obligation after.
    /// binders is `Type level`), must be `level`: owed when the solution was recorded while it
    /// binders it says nothing: a refusal tells of those otherwise, [`Self::conversions_own`].) `in_hand`: as for [`Self::written`].
    /// binders, which no limit saw.
    /// conversion answered "different" (the caller shows the two sides it asked about)
    /// Conversion's own binders, oldest first: each by its index in `cx`, and whether it is a dimension. No text binds any of them at `site`.
    /// different, and nothing open — an unsolved metavariable, a hole, an open level
    /// equal, whatever the open metavariables, holes and levels come to hold
    /// has its binder's name, or `x` if that is `_`, with a suffix where the name is one that the text writes, one given
    /// how a failure is reported
    /// how many of the innermost binders of `cx` conversion itself bound on its way here
    /// How the two sides write the constant of an `unfold … in`.
    /// levels as they stood then; printed when the message is written, as [`Self::LevelUnsolvable`]'s
    /// metavariable — was met on the way: no filling repairs it
    /// metavariables solved by then substituted, as a late failure's pair is —
    /// name, unless a variable of that name hides it.
    /// no former: a term at `[φ ∨ ψ] → A`, elaborated once in each branch
    /// no text there can write it; its binder's name
    /// not known equal, and the comparison met something open: it may yet become either
    /// nothing is known of it, and it keeps its binder's name
    /// obligation of a solution recorded unchecked, answered "no". The two
    /// of a boundary: what it waits for in what is demanded alone
    /// Of each variable of the elaborator's context beneath `cx`, oldest first: the name that the text at `site` can write it by, if any. `in_hand`:
    /// Of each variable of the elaborator's context beneath `cx`, oldest first: whether no text at `site` can write it. (Of conversion's own
    /// printed: a list kept in each constraint was n² time and memory for n constraints under n
    /// re-run, and it failed
    /// so that the two name one level metavariable alike
    /// still mentioned unsolved metavariables, so that its universe could not be inferred then
    /// Still waiting (not yet re-run).
    /// superseded gives way to the one that the match bound in its place.
    /// the check whose term waits for it
    /// The levels of the induction hypotheses in the elaborator's context beneath `cx` that no pattern has named.
    /// The name of the binder of the variable of `cx` at level `l`.
    /// The names of `cx`, oldest first, for printing the two sides. Built only when a message is
    /// the only candidate for `?m`, which is applied as a path, differs on a face from what `?m`'s type states there
    /// the text at the message's place can write it, by this name
    /// the type of the two sides. (A constraint that bears this may be a part of the comparison, at another type.)
    /// the universe `Type has`, where `?m`'s own type wants one in `Type wants`: the universe
    /// the universe of `meta`'s recorded solution, under `depth` binders (its own telescope, and
    /// the value found for the type metavariable `?m` (a family of types if `family`) is in no
    /// the value found for the type metavariable `?m` (a family of types if `family`) lives in
    /// the variables that the two sides stand beneath and that no text binds at the comparison's place, outermost first
    /// They are printed when the message is written (`Elab::because`), with the level
    /// two levels (§5.5)
    /// universe, whatever the level wanted: `found` says what it is. Refused by `in_no_universe`
    /// Waiting on `on` / `on_levels`: it stands in the waiting list of each.
    /// What the elaborator made the variable at `level` of its context for, as far as the place's display tells.
    /// Where the text at `site` binds the variable at `lvl` of the elaborator's context as `_` ([`super::Cx::blank_that_binds`]).
    /// Whether the text at `site` stands under the very binders of `place`, so that a name means the same at both.
    /// whether the variable at a level is a function that is being defined. No binder of the text stands for it, and the text writes it by its own
    /// λ's body", "the `loop` case")
    a: Val,
    also_written: &[Name],
    AsItIs(Name),
    b: Val,
    Blocked {
    Cofibrations,
    Com,
    cx: &Cx,
    cx: &KCxt,
    Differ,
    Equal,
    Ext { what: std::rc::Rc<str> },
    ExtType,
    Failed,
    fn binders_name(&self, st: &Reader<'_, '_>, ts: &Terms, l: u32) -> Name {
    fn written(
    for name in names.iter_mut().filter(|name| name.is_none()) {
    found
    gives_way: &dyn Fn(usize, Name) -> bool,
    Hcom,
    Interval,
    kept: &dyn Fn(&str, bool) -> bool,
    let (mut todo, mut met, mut found) = (vec![t], Set::<MetaId>::default(), false);
    let [ty, a, b] = [ty.unwrap_or(Val::NONE), a, b].map(|v| {
    let binders: Set<Name> = (variables.iter())
    let first = crate::values::refused::Pair::new(ty, [a, b]);
    let mut fresh = |own: &str, of_the_context: Option<usize>| {
    let mut met = way.iter().flat_map(|it| [it.ty, it.sides[0], it.sides[1]]);
    let mut names: Vec<Option<Name>> = (variables.iter().enumerate())
    let mut taken: Set<Name> = (variables.iter().filter_map(written))
    let mut untried: Map<Name, (bool, u64)> = Map::default();
    let n = cx.lvl().0;
    let Some(way) = st.in_a_share(|st| st.way_to_the_refusal(cx.k.lvl().0, first)) else {
    let w = st.through_solutions(v);
    let written = |v: &Variable| match v {
    Level { lhs: Level, rhs: Level },
    LevelUnsolvable { lhs: Level, rhs: Level },
    match way.last() {
    metas: &super::meta::MetaCxt,
    Mismatch,
    Nameless,
    names.into_iter().flatten().collect()
    Occurs { meta: MetaId },
    OffItsBoundary { meta: MetaId },
    Open,
    Overlap { earlier: Val, former: Former },
    Partial,
    Pretype,
    Proofs,
    pub about: Option<About>,
    pub cx: KCxt,
    pub demanded: Vec<MetaId>,
    pub face: Val,
    pub fn cannot_be_written(
    pub fn conversions_own(&self, st: &Reader<'_, '_>) -> Vec<(u32, bool)> {
    pub fn is_waiting(&self) -> bool {
    pub fn made_for(&self, level: Lvl) -> Option<super::MadeFor> {
    pub fn names(
    pub fn records(
    pub fn unnamed_hypotheses(&self) -> Vec<u32> {
    pub got: Val,
    pub guard: Option<Guard>,
    pub kind: AboutKind,
    pub kind: ElabErrorKind,
    pub own: u32,
    pub posted: u64,
    pub problem: Problem,
    pub site: Span,
    pub state: ConstraintState,
    pub ty: Val,
    pub unwritten: std::rc::Rc<[Val]>,
    pub want: Val,
    pub(crate) fn blank_that_binds(&self, terms: &Terms, lvl: Lvl) -> Option<Span> {
    pub(crate) fn forms(&self, el: &super::Elab<'_>) -> super::unfold::HeldByLets {
    pub(crate) fn guest(&self) -> Option<(u32, u32)> {
    pub(crate) fn has_the_binders_of(&self, place: &super::Reach) -> bool {
    pub(crate) fn parts(
    pub(crate) fn written_list(&self) -> &super::WrittenList {
    pub(super) fn post_as_told(
    pub(super) fn universe_of(meta: MetaId, level: Level) -> Self {
    reach: super::Reach,
    Scope {
    SolutionPretype {
    SolutionUniverse {
    Sort { meta: MetaId, level: Level },
    st: &mut Reader<'_, '_>,
    st: &Reader<'_, '_>,
    Sub,
    Subtype,
    System,
    terms: &Terms,
    ts: &Terms,
    TubeCap {
    ty: Option<Val>,
    Unwritable(Name),
    Value { ty: Option<Val>, lhs: Val, rhs: Val },
    variables: &[Variable],
    while let Some(t) = todo.pop() {
    Written(Name),
    written: super::WrittenList,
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
    });
    },
    },
    },
    },
    },
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
) -> AsTheyStand {
) -> Vec<Name> {
) -> Vec<Option<antt_text::copy::TypeHead>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The comparisons that still wait or have failed, as they are told.
/// [`super::kept_from_an_unwritable_binder`]). No suffix gives it another binder's name, and `kept` is told whether the name is such a made one. `gives_way`: [`super::Reach::gives_way`], by the variable's number. `also_written`: the names that the text writes there for what is not among `variables`, a `let` for one.
/// `a ≡ b : ty` (with no type: as types) as the two sides stand: an open metavariable is equal to itself alone.
/// A variable that a late message shows, for [`named_as_the_text_does`].
/// conversion found, or a solving step that can have no solution.
/// Of each variable of `cx`, oldest first: what stands at the head of its type, as far as that is known by now ([`super::record_of_a_type_by_now`]).
/// only when a metavariable it waited for is solved reads like the one a definite mismatch
/// prescribed one), and which obligation it was.
/// reports at once (rendered by the horizon): the face,
/// that is `_` or a number, with a suffix where the name is one that the text writes, one given already, or one that means something else there (`kept`:
/// The metavariable whose solution could make the head of `v` compute, or that heads it.
/// The names of `variables`, oldest first. One that the text can write has the name that the text writes it by. One that no text can write has its binder's name, or `x` if
/// the two sides as the maker had them (`got` the term's own value there, `want` the
/// What [`as_they_stand`] found.
/// What a postponed BOUNDARY comparison was about, in its maker's terms, so that a failure found
/// What a tube or a face was written under.
/// What stands in a type's place and is in no universe.
/// Whether the closed term `t` mentions `m`, directly or through solutions.
/// Why two values (or types, or levels) are not unifiable: a rigid mismatch the kernel's
fn records_of(
impl Constraint {
impl Constraint {
impl MetaCxt {
impl Problem {
pub enum AboutKind {
pub enum AsTheyStand {
pub enum ConstraintState {
pub enum Former {
pub enum NoUniverse {
pub enum Problem {
pub enum UnifyError {
pub fn as_they_stand(
pub fn waits_for(st: &mut Reader<'_, '_>, v: Val) -> Option<MetaId> {
pub struct About {
pub struct Constraint {
pub(crate) fn occurs_in(ts: &Terms, mcx: &MetaCxt, m: MetaId, t: TmId) -> bool {
pub(crate) use crate::elab::by_number::ByNumber;
pub(super) enum Variable {
pub(super) fn named_as_the_text_does(
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{MetaId, Name, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use crate::span::Span;
use super::Cx;
use super::error::ElabErrorKind;
use super::meta::{BlockReason, ConstraintId, Guard, MetaCxt};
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
