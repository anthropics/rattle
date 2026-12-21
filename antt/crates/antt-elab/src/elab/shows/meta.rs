// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The blanks and level blanks that the core has told of: what each stands for, its closed type, its solution, and what waits for it.

pub(crate) use crate::elab::meta::*;
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use crate::values::lets::Lets;
use antt_terms::level::{Level, LevelParam};
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{DefId, Ix, LevelArgs, MetaId, Terms, Tm, TmId};

/// A level in surface spelling over the declaration's level parameter names ("0", "ℓ",
/// "(ℓ ⊔ (ℓ' + 1))"), from the kernel's normal form.
fn level_text(l: &Level, names: &[String]) -> String {
    let (n, ps) = l.summands();
    let mut parts: Vec<String> = ps
        .iter()
        .map(|(a, k)| {
            let nm = names
                .get(a.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("ℓ{}", a.0));
            if *k == 0 { nm } else { format!("({nm} + {k})") }
        })
        .collect();
    let top = ps.iter().map(|(_, k)| *k).max();
    if parts.is_empty() || top.is_some_and(|t| n > t) {
        parts.push(n.to_string());
    }
    if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        format!("({})", parts.join(" ⊔ "))
    }
}

/// A set of term nodes already visited, for walks of a term's GRAPH (hashed by the kernel's fixed,
/// cheap hasher: the keys are its own ids).
type NodeSet = Set<TmId>;

/// A visited-node set borrowed from [`MetaCxt::node_set`]: an ordinary [`NodeSet`] to its user
/// (`insert`, `contains`, `extend` through `Deref`), handed out empty and, when dropped, emptied
/// — keeping its table — and put back for the next walk, unless it grew past
/// [`POOLED_SET_MAX_CAPACITY`].
pub(crate) struct PooledNodeSet<'a> {
    set: Option<NodeSet>,
    pool: &'a std::cell::RefCell<Vec<NodeSet>>,
}

impl std::ops::Deref for PooledNodeSet<'_> {
    type Target = NodeSet;
    fn deref(&self) -> &NodeSet {
        self.set.as_ref().expect("present until dropped")
    }
}

impl std::ops::DerefMut for PooledNodeSet<'_> {
    fn deref_mut(&mut self) -> &mut NodeSet {
        self.set.as_mut().expect("present until dropped")
    }
}

/// A set grown past this many slots is not kept: clearing a hash set costs its capacity, not
/// its contents, so one big walk's set would tax every small walk after it, and the saving is
/// all in the first doublings anyway.
const POOLED_SET_MAX_CAPACITY: usize = 4096;

fn recycle(pool: &std::cell::RefCell<Vec<NodeSet>>, mut set: NodeSet) {
    if set.capacity() <= POOLED_SET_MAX_CAPACITY {
        set.clear();
        pool.borrow_mut().push(set);
    }
}

impl Drop for PooledNodeSet<'_> {
    fn drop(&mut self) {
        if let Some(set) = self.set.take() {
            recycle(self.pool, set);
        }
    }
}

use super::Cx;
use super::determined::How;
use super::unify::{Constraint, ConstraintState};
use crate::span::Span;

/// Why a constraint waits (spec §5.3 "refused/blocked, each with the reason"); printed by the
/// report at the horizon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BlockReason {
    /// it meets a hole's placeholder, which is never solved: recorded for the goal's report and
    /// otherwise ignored (spec §5.2)
    Hole,
    /// the flexible side's spine is not distinct variables (after forcing)
    NotAPattern,
    /// a variable of the spine occurs twice; pruning is not attempted (step 5)
    NonLinear,
    /// a face of the metavariable's own cube does not determine its interior (principle 5)
    UnderFace(String),
    /// more is unfolded here than where the metavariable was made (inside an `unfold … in` that it was made outside of, spec
    /// §4.15): what holds here need not hold where it stands
    UnfoldedSince,
    /// the right-hand side mentions the metavariable being solved, under an elimination stuck on
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    Occurs,
    /// the right-hand side mentions a variable outside the spine, under an elimination stuck on
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    Scope,
    /// the right-hand side mentions a variable outside the spine, rigidly on the read-back term,
    /// but only beneath a position conversion does not read (a type there has one element up to η)
    /// or is not yet known to read (a type or a native call there waits on an unsolved metavariable),
    /// or in a cofibration whose truth does not depend on it: not a
    /// failure — a value may exist — and nothing to solve by (§5.3)
    ScopeUnread,
    /// likewise for an occurrence of the metavariable being solved
    OccursUnread,
    PruningTypeIllFormed,
    /// `⊔` over a level metavariable, an inequation, or an offset only a later solution can raise
    LevelNonUnitary,
    /// two flexible sides, neither solvable now
    FlexFlex,
    /// a side is, or the solution would reach through, a term that waits for its type
    /// ([`Origin::Guarded`]): re-run when that term is let through
    TermWaits,
    /// values compared at a type that is itself metavariable-headed (or cannot compute until a
    /// metavariable is solved), so no η rule applies yet
    TypeNotKnown,
    /// a side is an elimination or composition that cannot compute until a metavariable it is
    /// stuck on is solved — `out_s`/`vproj`/`cap`/`tcoe` of a metavariable-headed value, `coe`
    /// along a metavariable-headed line or of a metavariable-headed value at a data sort, a
    /// structural `hcom` at such a type or, at a data sort, with such a cap or tube — and the two
    /// sides are not equal as they stand (§5.9)
    StuckElimination,
    /// an elimination of the metavariable the unifier does not invert (an eliminator frame, unless
    /// `unify::invert` finds the solution forced; a proof application, a projection it could not η-split the metavariable for — one after an
    /// extension application, or at a type not yet a record), or a candidate whose boundary/type
    /// only the kernel could vouch for while it still mentions unsolved metavariables
    NotInvertible,
    /// it comes of a tactic's choice, which decides nothing outside the call
    Chosen,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MetaStatus {
    Unsolved {
        blocked: Vec<ConstraintId>,
    },
    Solved,
    /// made by a try of a check that was then dropped, and still open at that moment. No term, type,
    /// solution or constraint that is kept names it. Nothing solves it, and it does not count as open
    Dropped,
}

/// Where in its declaration's trees the elaborator stood when it made something ([`MetaCxt::now`]). A place does not say that of what a host built,
/// which stands wherever the host put it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MadeIn {
    /// the arena in hand, by its number ([`crate::ast::Ast::tree`])
    pub tree: u32,
    /// in the header of a `module _` round the declaration, whose telescope each declaration's task elaborates: as a context of its own,
    /// or, for a data or record declaration, as its leading parameters
    pub header: bool,
}

/// One metavariable (spec §5.1): it stands for a CLOSED term, abstracted over its
/// creation context (pruned for a definition or a hole), and occurs applied to those variables.
pub struct MetaEntry {
    ty_tm: TmId,
    /// the spine's length: Γ's bound (not `let`-defined) entries that were kept, plus one (the
    /// proof `*`) when created under a non-trivial branch
    pub arity: u32,
    /// how many of the spine's first entries are known to be Γ's first variables, each at its own level: past them
    /// an entry of Γ was left out, the entry is a proof `*`, or nothing was noted (a pruned metavariable: 0)
    pub leading: u32,
    /// what was assumed where it was made
    pub theory: Theory,
    pub origin: Origin,
    pub status: MetaStatus,
    /// the solution, closed ([`Self::solution`])
    solution: Option<TmId>,
    /// where in the source the comparison that solved it was made, when one was recorded
    /// ([`MetaCxt::note_solved_at`]): for a message that shows a placeholder's decided value
    pub solved_at: Option<Span>,
    /// where the elaborator stood when it was made; for one that was pruned or split off another, where that one was made
    pub made_in: MadeIn,
    /// of a blank's metavariable as [`MetaCxt::fresh`] makes it: [`MadeAt`]
    pub made_at: Option<Box<MadeAt>>,
}

impl MetaEntry {
    /// The closed type `Π Γ. A`, the source of truth for the telescope's binder sorts. It can be a small graph that unfolds to
    /// a huge tree: whatever walks it counts its steps or remembers the nodes that it has met.
    pub fn ty_tm(&self) -> TmId {
        self.ty_tm
    }

    /// The closed solution.
    pub fn solution(&self) -> Option<TmId> {
        self.solution
    }

    /// [`MetaEntry::leading`] and [`MadeAt::at`] once the telescope's entries `gone` are removed.
    pub(super) fn but_for(&self, gone: &[u32]) -> (u32, Vec<u32>) {
        let levels = (self.made_at.iter()).flat_map(|made| (0..).zip(made.at.iter().copied()));
        let levels = Vec::from_iter(levels.filter(|it| !gone.contains(&it.0)).map(|it| it.1));
        let leading = match gone.is_empty() {
            true => self.leading,
            false => (0..).zip(&levels).take_while(|(l, at)| l == *at).count() as u32,
        };
        (leading, levels)
    }
}

/// The type of what goes where a metavariable stands, as it is shown, and a sentence on the variables in it that the text there cannot write, if there are any
/// ([`MetaCxt::unsolved`]).
pub(super) type Slot = (crate::report::Shown, Option<String>);

/// The place at which a blank's metavariable was made: what the text there can write ([`Cx::reach`]), how many variables the context had, and which of them each entry of the
/// telescope is. If the blank stays unsolved, the lines that tell of it name the telescope's variables as the text at the blank does. A metavariable that
/// is pruned or split off such a one counts as made at the same place. For each entry that is kept here a closed type or the blank's term has a node in the term arena, so the arena's
/// limit bounds this list too.
pub struct MadeAt {
    pub(crate) reach: super::Reach,
    /// [`Cx::place_in_a_leaf`]
    pub(crate) written: Option<super::WrittenAt>,
    pub(crate) depth: u32,
    /// for each entry of the telescope: the level of the context's variable, or [`MadeAt::A_PROOF`]
    pub(crate) at: std::rc::Rc<[u32]>,
}

impl MadeAt {
    /// the entry is a proof `*`, which no term shows by a name
    pub(crate) const A_PROOF: u32 = u32::MAX;
}

/// Where an omitted level argument came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelOrigin {
    pub head: String,
    /// the item that `head` names, where it names one
    pub item: Option<HeadItem>,
    pub param: String,
    pub site: Span,
    /// for the universe level of a constituent of the type a type metavariable was refined to
    /// ([`Origin::Refined`]): that metavariable — the level is reported as a part of it, decided
    /// where it is (`head` then describes the constituent, `param` is unused)
    pub refined_from: Option<MetaId>,
    /// for a level of the type a CONSTRUCTOR stated for itself where no type was expected
    /// ([`Origin::ConType`]): that constructor — there is no level-argument list to write for it
    /// (a constructor takes none), so it is reported with the remedy of its other parts
    pub stated_by: Option<String>,
    /// for the level of the universe at which a hole stands for a type (spec §4.7): that hole. The level is decided where the hole is
    /// filled, and it is no obligation of its own (`head` and `param` are unused). Not for a level of a type that a hole was refined
    /// to: that is `refined_from`, which waits for a hole by the rule for every level
    pub of_the_hole: Option<MetaId>,
    /// the level is written as a blank, `_` (`head` is empty), or it is the universe level of a type that is written as a blank (`head` says
    /// so). There is no list of level arguments to write for it. `param` is unused
    pub written_as_a_blank: bool,
}

/// What [`MetaCxt::first_undetermined_in`] finds open in a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Undetermined {
    Meta(MetaId),
    Level(LevelParam),
}

/// A level metavariable for a legend ([`MetaCxt::level_meta_legend`]): its name as printed
/// (`?ℓN`), what it stands for ("the level argument {ℓ} of `f`"), and where it was introduced.
pub struct LevelLegend {
    pub name: String,
    pub whose: String,
    pub site: Span,
}

/// How a text printed as recorded names a level metavariable
/// ([`MetaCxt::level_names_as_solved`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LevelShown {
    /// its own `?ℓN`: it is unsolved, or solved to a compound level (`ℓ ⊔ ?ℓ2`, `?ℓ0 + 1`), whose
    /// text cannot be a name: the printer writes a name inside `name + n` and `a ⊔ name`
    Itself,
    /// the constant it was solved to
    Constant(u64),
    /// the one level parameter, or other level metavariable still open, it was solved to
    Other(LevelParam),
}

/// What belongs to a hole, each with the place of its hole: metavariables, and level metavariables by
/// their places in the list of those.
#[derive(Clone, Default)]
pub(super) struct OfHoles {
    pub(super) metas: Map<MetaId, Span>,
    pub(super) levels: Map<usize, Span>,
}

impl BlockReason {
    /// The report's name for it (spec §7.2 `stuck`).
    pub fn stuck(&self) -> crate::report::Stuck {
        use crate::report::Stuck;
        match self {
            BlockReason::Hole => Stuck::Hole,
            BlockReason::NotAPattern => Stuck::NonPatternSpine,
            BlockReason::NonLinear => Stuck::NonLinear,
            BlockReason::UnderFace(f) => Stuck::UnderFace(f.clone()),
            BlockReason::UnfoldedSince => Stuck::UnfoldedSince,
            BlockReason::Occurs => Stuck::Occurs,
            BlockReason::Scope => Stuck::Scope,
            BlockReason::ScopeUnread => Stuck::ScopeUnread,
            BlockReason::OccursUnread => Stuck::OccursUnread,
            BlockReason::PruningTypeIllFormed => Stuck::PruneIllTyped,
            BlockReason::LevelNonUnitary => Stuck::LevelNonUnitary,
            BlockReason::FlexFlex => Stuck::FlexFlex,
            BlockReason::TermWaits => Stuck::TermWaits,
            BlockReason::TypeNotKnown => Stuck::TypeNotKnown,
            BlockReason::StuckElimination => Stuck::StuckElimination,
            BlockReason::NotInvertible => Stuck::NotInvertible,
            BlockReason::Chosen => Stuck::Deferred,
        }
    }
}

/// One term that waits for its type, or did ([`Origin::Guarded`]), for the note that says what its
/// metavariable stands for ([`MetaCxt::stand_ins`]).
pub struct StandIn {
    pub id: MetaId,
    pub span: Span,
    pub text: String,
    pub state: StandInState,
}

/// How a term that was set aside stands when its declaration's elaboration ends.
pub enum StandInState {
    /// It waits. `root`: a blank, an implicit argument or a hole that it waits for, directly or
    /// through `through` other terms that wait. That is what the user can act on.
    Waits { root: MetaId, through: u32 },
    /// It waits for universe levels alone.
    WaitsForLevels,
    /// It waits, and nothing that it waits for can be named: the elaboration ended before its
    /// comparisons were run again; or it waits only for terms that wait for one another.
    Left,
    /// A comparison that it waited for has failed: it is never let through.
    Failed,
    /// Every comparison has held, and the metavariable is solved by the term.
    LetThrough,
}

/// What is left of one `check`'s comparisons.
#[derive(Default)]
struct Waits {
    /// every constraint that was posted with this run's number, re-run since or not
    posted: Vec<ConstraintId>,
    /// one of them has failed: the term is never let through
    failed: bool,
    /// the metavariables that stand for terms that wait for this run's comparisons ([`Origin::Guarded`]), each with its term closed
    /// over its context; all are solved when the last comparison holds
    stands: Vec<(MetaId, TmId)>,
}

/// More level metavariables than a declaration can have: each takes tens of bytes, so this many would take over a hundred gigabytes. A level
/// metavariable is a level parameter past the declaration's own. The elaborator asks the kernel for judgments on terms that mention
/// them, so its kernel contexts have spare level parameters in scope past the declaration's own,
/// or those judgments would fail the level-scope check. An admitted term mentions none: zonking
/// substitutes them, and admission checks against the declaration's own count.
pub const LEVEL_METAS_MOST: u32 = 1 << 31;

/// The name by which a text can write an entry of a context, if any, and that name's binder.
pub(crate) type Writable = Option<(antt_terms::syntax::Name, crate::ast::BinderId)>;

/// The per-declaration metavariable context. `MetaId(i)` is `entries[i]`; a level
/// metavariable is a level PARAMETER past the declaration's own (`LevelParam(n + k)` is
/// `levels[k]`), so the kernel evaluates and compares it as a rigid atom with no change and
/// zonking substitutes it.
pub struct MetaCxt {
    entries: Vec<MetaEntry>,
    /// the holes of the text of the top-level group, in the order of their places ([`Self::numbering_after`])
    holes: HolesOfTheText,
    /// by which numbers the entries are shown: kept up as they are made ([`Self::number_the_last`])
    numbers: antt_text::print::MetaNumbers,
    /// where the elaborator stands: it says so as it goes ([`super::Elab::in_arena`], [`super::Elab::back_to`];
    /// a `mutual` block's task, between its members)
    pub(crate) now: MadeIn,
    /// For a term that [`Self::holds_any_metavariable`] has been asked about, its answer.
    any_metavariable_held: std::cell::RefCell<Map<TmId, bool>>,
    /// where the comparisons not known to hold are left when this context is dropped; `None` when nobody asked
    still_waiting: Option<StillWaiting>,
    /// what would fit is to be told
    pub(crate) tells_what_fits: bool,
    /// the entry for what the core could not hand over
    pub(super) left_out: Option<MetaId>,
    /// the entries that are definitions made in the task ([`Origin::is_definition`]), in the order in which they were made: what a fresh
    /// metavariable's telescope keeps folded ([`Self::fresh`])
    defined_order: Vec<MetaId>,
    /// how many metavariables are [`MetaStatus::Dropped`]
    dropped: usize,
    pub constraints: Vec<Constraint>,
    /// how many `check`s have been entered
    checks: u32,
    /// per `check` whose comparisons left something waiting: what waits ([`Waits`])
    waits: Map<Guard, Waits>,
    /// the places of the clauses, and of the cases of local forms, whose bodies have been read in a sketch ([`Self::a_clause_is_read`])
    clauses_read: Vec<Span>,
    /// Where [`Self::first_undetermined_in`] meets the metavariable `?g` of a term that waits, it
    /// answers with the blank or hole that the term waits for. It puts `?g` here, because `?g` is
    /// what the text in question SHOWS, and a sentence about that text must name what its
    /// reader sees (`Elab::finish_nf_jobs`, which clears this before it asks).
    pub came_through: std::cell::Cell<Option<MetaId>>,
    /// how many constraints have been posted or re-blocked in place ([`MetaCxt::stamp`])
    posts: u64,
    /// the declaration's own level parameters
    decl_levels: u32,
    /// per level metavariable: its origin, its solution once found, the constraints waiting on it
    levels: Vec<(LevelOrigin, Option<Level>, Vec<ConstraintId>)>,
    /// by the place of a head, the level arguments that it leaves out
    pub(super) level_lists: Map<Span, Vec<Level>>,
    /// by the place of a constructor that has left a parameter of a block open, the name of its type, and its own if it is written by its whole path
    pub(super) of_a_block: Map<Span, (String, Option<String>)>,
    /// the places of constructors that stand as functions at an open type
    pub(super) as_a_function: Set<Span>,
    /// visited-node sets for the term-graph walks below and the unifier's `mentions` scans,
    /// kept between walks instead of made and grown anew for each ([`MetaCxt::node_set`]): a
    /// declaration runs thousands of such walks, and growing a fresh hash set through its first
    /// doublings was half of what they cost (13 M insertions on a math library,
    /// half their instructions in regrowth). A small stack, because walks nest (a scan
    /// reads a metavariable's type facts, which walks that type); a set one large walk grew past
    /// `POOLED_SET_MAX_CAPACITY` is dropped rather than kept, since clearing costs capacity.
    /// Scratch space only: a set leaves and returns empty, so nothing a walk answers depends on
    /// it
    node_sets: std::cell::RefCell<Vec<NodeSet>>,
    /// how many level metavariables are solved: the "generation" a substituted term is valid
    /// for (level solutions are never retracted, so substitution at an equal count is the same
    /// function)
    levels_solved: u32,
    /// the written placeholders (`_`) a comparison has solved, in the order solved: while there
    /// is none, no message looks for one ([`Self::decided_placeholders_in`])
    placeholders_decided: Vec<MetaId>,
    /// the metavariables solved so far in the order they were solved, and the level
    /// metavariables likewise.
    /// They hold EVERY solution ever made and are never trimmed: [`Self::unsolved_count`] reads
    /// their lengths, and a wrong count can move a verdict. That each holds
    /// what is solved, once, and nothing else is asserted where the context ends ([`Self::assert_the_logs_are_in_step`]).
    solved_order: Vec<MetaId>,
    levels_solved_order: Vec<LevelParam>,
    /// the level metavariables' printed names `?ℓk`, made once each (`level_names` is asked for at
    /// every kernel question and formatted every name anew)
    level_meta_names: std::cell::RefCell<Vec<std::sync::Arc<str>>>,
    /// where the thread's stack ends ([`Self::probe_stack`])
    pub(super) stack: antt_terms::StackBudget,
    /// the definitions for which a native extension answers at literals
    native_ops: Vec<DefId>,
    /// the proof fields of the data types that carry literals
    proof_fields: Vec<(antt_terms::syntax::DataId, u32, u32)>,
}

/// Panics unless `log` names each index at which `solved` is true once, and no other index. `name` writes an index as messages do.
fn assert_in_step(
    what: &str,
    name: impl Fn(usize) -> String,
    solved: impl ExactSizeIterator<Item = bool>,
    log: impl Iterator<Item = usize>,
) {
    let mut logged = vec![0_u32; solved.len()];
    log.for_each(|k| logged[k] += 1);
    for (k, (solved, logged)) in solved.zip(logged).enumerate() {
        assert!(
            logged == u32::from(solved),
            "the log of solved {what} is out of step with them: {} is {}, and the log names it {logged} time(s)",
            name(k),
            if solved { "solved" } else { "open" }
        );
    }
}

impl Drop for MetaCxt {
    /// Where the context ends in the ordinary way, asserts that the logs of solutions are in step with the
    /// metavariables.
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.assert_the_logs_are_in_step();
        }
    }
}

impl MetaCxt {
    /// `holes`: the holes of the text of the top-level group that this task elaborates a part of. They have the first numbers in what is shown, and every other metavariable a
    /// number past theirs (`antt_text::print::MetaNumbers`).
    pub(crate) fn numbering_after(mut self, holes: HolesOfTheText) -> Self {
        assert!(
            self.entries.is_empty(),
            "the numbering is told before any metavariable is made"
        );
        self.numbers = antt_text::print::MetaNumbers::over(holes.len() as u32);
        self.holes = holes;
        self
    }

    /// The number of the hole at `span` of the text, which is its goal's; `None`: the text has no hole there.
    pub(crate) fn number_of_the_hole_at(&self, span: Span) -> Option<u32> {
        (self.holes)
            .binary_search_by_key(&(span.start, span.end), |(at, _)| (at.start, at.end))
            .ok()
            .map(|rank| rank as u32)
    }

    pub(super) fn has_a_hole_within(&self, span: Span) -> bool {
        let first = (self.holes).partition_point(|(at, _)| at.start < span.start);
        self.holes
            .get(first)
            .is_some_and(|(at, _)| span.covers(*at))
    }

    /// An entry has just been made. If it stands for a hole of the text, that is noted.
    fn number_the_last(&mut self) {
        let m = self.entries.len() as u32 - 1;
        if let Origin::Hole { span } = self.entries[m as usize].origin
            && let Some(number) = self.number_of_the_hole_at(span)
        {
            self.numbers.stands_for_a_hole(m, number);
        }
    }

    /// `m`, if it is the last that was made, stands for what `twin` stands for, and is shown as that.
    pub(super) fn is_shown_as(&self, m: MetaId, twin: MetaId) {
        if m.0 as usize + 1 == self.entries.len() && !self.is_hole(m) {
            self.numbers.stands_for_a_hole(m.0, self.number(twin));
        }
    }

    /// By which numbers the metavariables are shown. What is handed out goes on learning of the holes that this task comes to.
    pub(crate) fn numbers(&self) -> antt_text::print::MetaNumbers {
        self.numbers.clone()
    }

    /// `m` as it is shown: `?3`.
    pub(crate) fn shown(&self, m: MetaId) -> String {
        self.numbers.shown(m.0)
    }

    /// The number under which `m` is shown.
    pub(crate) fn number(&self, m: MetaId) -> u32 {
        self.numbers.of(m.0)
    }

    /// `stack`: the calling thread's budget. Panics if it was measured on another thread. A term too deep
    /// for it is refused by unwinding, which only a kernel task's boundary catches, so make the context
    /// inside a task.
    pub fn new(decl_levels: u32, stack: antt_terms::StackBudget) -> Self {
        stack.check_thread();
        MetaCxt {
            entries: Vec::new(),
            holes: Default::default(),
            numbers: Default::default(),
            now: MadeIn::default(),
            any_metavariable_held: Default::default(),
            defined_order: Vec::new(),
            dropped: 0,
            constraints: Vec::new(),
            checks: 0,
            waits: Map::default(),
            clauses_read: Vec::new(),
            came_through: std::cell::Cell::new(None),
            posts: 0,
            decl_levels,
            levels: Vec::new(),
            still_waiting: None,
            tells_what_fits: false,
            level_lists: Map::default(),
            of_a_block: Map::default(),
            as_a_function: Set::default(),
            left_out: None,
            node_sets: std::cell::RefCell::new(Vec::new()),
            levels_solved: 0,
            placeholders_decided: Vec::new(),
            solved_order: Vec::new(),
            levels_solved_order: Vec::new(),
            level_meta_names: std::cell::RefCell::new(Vec::new()),
            stack,
            native_ops: Vec::new(),
            proof_fields: Vec::new(),
        }
    }

    /// …of an elaborator that begins in the arena of this number ([`MetaCxt::now`]).
    pub(crate) fn standing_in(mut self, tree: u32) -> Self {
        self.now.tree = tree;
        self
    }

    /// Says which definitions are native operations, and which fields
    /// proof fields. Without this call: none.
    pub(crate) fn with_native_ops(mut self, (ops, proof_fields): super::seen::OfNatives) -> Self {
        (self.native_ops, self.proof_fields) = (ops, proof_fields);
        self
    }

    /// The native operations and the proof fields.
    pub(crate) fn natives(&self) -> super::Natives<'_> {
        super::Natives {
            ops: &self.native_ops,
            proof_fields: &self.proof_fields,
        }
    }

    /// For a recursion over a term where no store is in hand: below the budget's floor the task is
    /// refused at the stack limit, as by `Tables::probe_stack`, but with no step or byte figure. A term
    /// read back from a computed spine can be deeper than anything evaluated or elaborated to make it.
    #[inline(always)]
    pub(crate) fn probe_stack(&self) {
        if self.stack.exhausted() {
            stack_exhausted(self.stack);
        }
    }

    /// Adds `terms` to what [`WhatWaits::fits`] holds of the blank `m`. It is called at each horizon, so a list may hold a term twice.
    pub(crate) fn it_fits(&self, m: MetaId, terms: Vec<String>) {
        let mut fits = self.still_waiting.as_ref().map(|s| s.fits.borrow_mut());
        if let Some(Some(fits)) = fits.as_deref_mut() {
            let origin = &self.entry(m).origin;
            match fits.iter_mut().find(|fit| fit.2 == m) {
                Some(fit) => fit.3.extend(terms),
                None => fits.push((origin.site(), origin.describe(), m, terms)),
            }
        }
    }

    /// Whether `m` is solved, and by nothing that is open.
    pub(super) fn is_solved_outright(&self, ts: &Terms, m: MetaId) -> bool {
        let mut open = Vec::new();
        self.open_in(ts, ts.add(Tm::Meta(m)), &mut open, &mut Vec::new());
        open.is_empty()
    }

    /// An empty visited-node set for one walk of a term graph, from the scratch stack
    /// (`node_sets`): returned to it, emptied but keeping its room, when the guard drops. Walks
    /// may nest; each gets its own.
    pub(crate) fn node_set(&self) -> PooledNodeSet<'_> {
        let set = self.node_sets.borrow_mut().pop().unwrap_or_default();
        debug_assert!(set.is_empty(), "a pooled node set comes back empty");
        PooledNodeSet {
            set: Some(set),
            pool: &self.node_sets,
        }
    }

    /// Whether a metavariable or a level metavariable stands anywhere in `t`, solved or not. The answer is kept for the task: a node never
    /// changes under its id, and no term holds a level metavariable's number before that level metavariable is made.
    pub(crate) fn holds_any_metavariable(&self, ts: &Terms, t: TmId) -> bool {
        if let Some(&held) = self.any_metavariable_held.borrow().get(&t) {
            debug_assert_eq!(
                held,
                self.any_metavariable_stands_in(ts, t),
                "a fault in antt: MetaCxt::holds_any_metavariable kept an answer for {t:?}, and a fresh walk says otherwise: a node changed under \
                 its id, or a term held a level metavariable's number before it was made. Please report this message to antt's maintainers."
            );
            return held;
        }
        let held = self.any_metavariable_stands_in(ts, t);
        self.any_metavariable_held.borrow_mut().insert(t, held);
        held
    }

    /// [`Self::holds_any_metavariable`], by a walk of `t`'s graph.
    fn any_metavariable_stands_in(&self, ts: &Terms, t: TmId) -> bool {
        let level = |l: Level| l.summands().1.iter().any(|&(p, _)| self.is_level_meta(p));
        let (mut stack, mut seen) = (vec![t], self.node_set());
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let here = match ts.get(t) {
                Tm::Meta(_) => true,
                Tm::Type(l) => level(ts.get_level(l)),
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => (0..ls.len()).any(|i| level(ts.level_arg(ls, i))),
                _ => false,
            };
            if here {
                return true;
            }
            ts.each_child(t, &mut |c| stack.push(c));
        }
        false
    }

    pub fn entry(&self, m: MetaId) -> &MetaEntry {
        let m = self.left_out.filter(|_| m == LEFT_OUT).unwrap_or(m);
        &self.entries[m.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_solved(&self, m: MetaId) -> bool {
        matches!(self.entry(m).status, MetaStatus::Solved)
    }

    /// Whether `m` may still be solved: it is neither solved nor dropped. A loop over ALL the metavariables that looks for the open ones
    /// asks this, not `!is_solved`, which is true of a dropped one too.
    pub fn is_open(&self, m: MetaId) -> bool {
        matches!(self.entry(m).status, MetaStatus::Unsolved { .. })
    }

    /// Record that the comparison made at `site` solved `m` (a second call for `m` changes nothing).
    pub fn note_solved_at(&mut self, m: MetaId, site: Span) {
        let e = &mut self.entries[m.0 as usize];
        if e.solved_at.is_none() {
            e.solved_at = Some(site);
            if matches!(e.origin, Origin::Placeholder { .. }) {
                self.placeholders_decided.push(m);
            }
        }
    }

    /// The written placeholders a comparison has solved so far: what a
    /// read-back keeps folded so that [`Self::decided_placeholders_in`] finds them.
    pub fn decided_placeholders(&self) -> &[MetaId] {
        &self.placeholders_decided
    }

    /// Appends to `found`, skipping any already in it, each of [`Self::decided_placeholders`]
    /// that `t` names, in the term's child order, and then those that their solutions name in
    /// turn (`c := d` at one place, `d := suc zero` at another: both sites explain the value).
    /// `t` is a read-back that kept these, alone among solved metavariables, as metavariables.
    pub fn decided_placeholders_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
        let mut seen = self.node_set();
        let mut next = found.len();
        let mut todo = vec![t];
        loop {
            while let Some(t) = todo.pop() {
                if !seen.insert(t) {
                    continue;
                }
                // (exactly the members of `placeholders_decided`, read off the entry)
                if let Tm::Meta(m) = ts.get(t)
                    && matches!(self.entry(m).origin, Origin::Placeholder { .. })
                    && self.entry(m).solved_at.is_some()
                    && !found.contains(&m)
                {
                    found.push(m);
                }
                let mut kids = Vec::new();
                ts.each_child(t, &mut |c| kids.push(c));
                todo.extend(kids.into_iter().rev());
            }
            // (a solution was recorded before any later placeholder was solved, so it still names
            // those as metavariables)
            let Some(&m) = found.get(next) else { break };
            next += 1;
            todo.extend(self.entry(m).solution());
        }
    }

    /// `m`, whose origin says so ([`Origin::is_definition`]), is noted as a definition made in the task.
    fn is_a_definition_from_now(&mut self, m: MetaId) {
        self.defined_order.push(m);
    }

    /// Spec §5.2: a fresh `?m : Π Δ. A` in `cx`, where the telescope Δ is the context's BOUND
    /// entries (not its `let`s) interleaved with the branch's hypotheses as proof binders,
    /// returning `m` and the TERM `?m x̄` applied to Δ's variables (and proofs) in order.
    pub fn fresh(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        ty: Val,
        origin: Origin,
    ) -> (MetaId, TmId) {
        let blank = matches!(
            origin,
            Origin::Placeholder { .. } | Origin::Implicit { .. } | Origin::Field { .. }
        );
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        if let Some(kept) = (cx.but_left_behind()).and_then(|seed| closed.kept(ts, &seed, &[])) {
            closed = closed.only(ts, &kept);
        }
        let m = self.push_closed(cx, st, &closed, origin);
        let (applied, at): (_, std::rc::Rc<[u32]>) =
            (closed.applied(ts, m), closed.levels().into());
        if blank {
            self.entries[m.0 as usize].made_at = Some(Box::new(MadeAt {
                reach: cx.reach(),
                written: cx.place_in_a_leaf(),
                depth: cx.lvl().0,
                at,
            }));
        }
        (m, applied)
    }

    /// Enters what was closed over `cx`, as a metavariable solved on the spot. Returns the metavariable and how to
    /// re-apply it to its telescope from any context extending `cx` ([`Spine`]).
    pub fn define_closed(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        definition: ClosedDefinition,
        origin: Origin,
    ) -> Lifted {
        debug_assert!(origin.is_definition());
        let ClosedDefinition { closed, body } = definition;
        let m = self.push_closed(cx, st, &closed, origin);
        self.is_a_definition_from_now(m);
        self.solve(st, m, body);
        Lifted {
            meta: m,
            spine: Spine(closed.at),
        }
    }

    /// How many metavariables and level metavariables have been solved.
    pub(super) fn solved_so_far(&self) -> usize {
        self.solved_order.len() + self.levels_solved_order.len()
    }

    /// Whether anything is unsolved, holes among it.
    pub fn anything_open(&self) -> bool {
        self.unsolved_count() > 0
    }

    /// The entry for a metavariable of closed type `closed.ty_tm`, unsolved.
    fn push_closed(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        closed: &Closed,
        origin: Origin,
    ) -> MetaId {
        let m = MetaId(self.entries.len() as u32);
        let its_own = |(l, at): &(u32, &SpineAt)| **at == SpineAt::Var(*l);
        st.declare(m, closed.ty_tm);
        self.entries.push(MetaEntry {
            ty_tm: closed.ty_tm,
            arity: closed.arity as u32,
            leading: (0..).zip(&closed.at).take_while(its_own).count() as u32,
            theory: cx.k.theory().clone(),
            origin,
            status: MetaStatus::Unsolved {
                blocked: Vec::new(),
            },
            solution: None,
            solved_at: None,
            made_in: self.now,
            made_at: None,
        });
        self.number_the_last();
        m
    }

    /// A hole. `seed`: the levels that its telescope keeps, beside what its type or `boundary` names.
    pub fn hole(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        (ty, boundary): (Val, &[Val]),
        span: Span,
        seed: &[bool],
    ) -> TmId {
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        let named = boundary
            .iter()
            .map(|&v| close_over(cx, st, v, &self.defined_order).codomain(ts));
        if let Some(kept) = closed.kept(ts, seed, &Vec::from_iter(named)) {
            closed = closed.only(ts, &kept);
        }
        let m = self.push_closed(cx, st, &closed, Origin::Hole { span });
        closed.applied(ts, m)
    }

    /// `solution`: a closed term, a λ for each entry of the telescope.
    pub fn solve(&mut self, st: &mut Reader<'_, '_>, m: MetaId, solution: TmId) {
        st.solve(m, solution);
        let e = &mut self.entries[m.0 as usize];
        self.dropped -= usize::from(matches!(e.status, MetaStatus::Dropped));
        e.status = MetaStatus::Solved;
        if e.solution.replace(solution).is_none() {
            self.solved_order.push(m);
        }
    }

    /// The metavariable that `e` was pruned or split off, through however many steps; `e` itself, if it was made for a place of its own.
    pub(crate) fn root_of<'s>(&'s self, mut e: &'s MetaEntry) -> &'s MetaEntry {
        while let Origin::Pruned { from, .. }
        | Origin::Refined { from, .. }
        | Origin::Projected { from, .. } = &e.origin
        {
            e = self.entry(*from);
        }
        e
    }

    // ---- terms that wait for their types (spec §5.3) ----

    /// A run of its own that is no `check` of a written term: one `fit`'s comparison of two types, or a composition's agreement
    /// comparisons.
    pub fn new_check(&mut self) -> Guard {
        self.checks += 1;
        Guard(self.checks)
    }

    // ---- constraints ----

    /// Stamps `c`, lists it for the `check` whose term waits for it, and adds it to the list of constraints.
    pub fn push_constraint(&mut self, mut c: Constraint) -> ConstraintId {
        let id =
            ConstraintId(u32::try_from(self.constraints.len()).expect("constraint count fits u32"));
        c.posted = self.stamp();
        if let Some(g) = c.guard {
            self.waits.entry(g).or_default().posted.push(id);
        }
        self.constraints.push(c);
        id
    }

    /// The next count of constraints posted or re-blocked ([`Constraint::posted`]).
    pub fn stamp(&mut self) -> u64 {
        self.posts += 1;
        self.posts
    }

    /// `cs` in the order they were posted or last re-blocked.
    fn in_posting_order(&self, mut cs: Vec<ConstraintId>) -> Vec<ConstraintId> {
        cs.sort_by_key(|c| self.constraints[c.0 as usize].posted);
        cs
    }

    pub fn constraint(&self, c: ConstraintId) -> &Constraint {
        &self.constraints[c.0 as usize]
    }

    /// Store a postponed constraint and register it with every metavariable and level
    /// metavariable it waits on (`push_constraint` + `block_newest` + `block_levels_newest`).
    pub fn postpone(
        &mut self,
        c: Constraint,
        on: &[MetaId],
        on_levels: &[LevelParam],
    ) -> ConstraintId {
        let id = self.push_constraint(c);
        self.block_newest(id, on);
        self.block_levels_newest(id, on_levels);
        id
    }

    /// Whether a level metavariable of the declaration is unsolved. While none is, no level equation waits: one waits only for such a
    /// metavariable. It walks nothing.
    pub fn a_level_is_open(&self) -> bool {
        self.levels.len() > self.levels_solved_order.len()
    }

    /// Whether no metavariable or level metavariable is unsolved, holes included. It walks nothing.
    pub(super) fn all_is_solved(&self) -> bool {
        self.unsolved_count() == 0
    }

    /// How many metavariables and level metavariables are unsolved (holes included). It walks
    /// nothing.
    fn unsolved_count(&self) -> usize {
        // (every solution is logged once, where it is made: `solve`, `solve_level`)
        let open = self.entries.len() - self.solved_order.len() - self.dropped;
        let open_levels = self.levels.len() - self.levels_solved_order.len();
        open + open_levels
    }

    /// Each log holds what is solved, once, and nothing else: what [`Self::unsolved_count`] rests on. Run once, where the
    /// context ends, in every build. No solution is taken back and neither a log nor a list is ever cut, so a
    /// breach at any moment before still shows here. (A check at each asking would take time by the square of the metavariables, which no step counts.)
    fn assert_the_logs_are_in_step(&self) {
        let solved = |e: &MetaEntry| matches!(e.status, MetaStatus::Solved);
        assert_in_step(
            "metavariables",
            |k| format!("?{k}"),
            self.entries.iter().map(solved),
            self.solved_order.iter().map(|m| m.0 as usize),
        );
        assert_in_step(
            "level metavariables",
            |k| format!("?ℓ{}", k as u32 + self.decl_levels),
            self.levels.iter().map(|(_, s, _)| s.is_some()),
            (self.levels_solved_order.iter()).map(|p| (p.0 - self.decl_levels) as usize),
        );
    }

    pub fn is_hole(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Hole { .. })
    }

    /// What no comparison solves or narrows, because it is given from elsewhere: a term that waits for its type
    /// ([`Origin::Guarded`]).
    pub fn is_awaited(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Guarded { .. })
    }

    /// Whether `m` stands for a term that waits for its type ([`Origin::Guarded`]), solved or not.
    pub fn waits_for_its_type(&self, m: MetaId) -> bool {
        matches!(self.entry(m).origin, Origin::Guarded { .. })
    }

    /// Every term of this declaration that waits for its type, and with `let_through_too` those that
    /// did and have been let through, in the order in which they were set aside. No step is
    /// counted: it goes twice through the declaration's metavariables, and at most twice through
    /// the constraints that were posted for terms which still wait.
    pub fn stand_ins(&self, let_through_too: bool) -> Vec<StandIn> {
        let roots = self.roots_of_what_waits();
        let mut out = Vec::new();
        for (i, e) in self.entries.iter().enumerate() {
            let Origin::Guarded { span, text, .. } = &e.origin else {
                continue;
            };
            let id = MetaId(i as u32);
            if matches!(e.status, MetaStatus::Dropped) {
                continue;
            }
            let state = if self.is_solved(id) {
                if !let_through_too {
                    continue;
                }
                StandInState::LetThrough
            } else if matches!(&e.origin, Origin::Guarded { run, .. } if self.waits.get(run).is_some_and(|w| w.failed))
            {
                StandInState::Failed
            } else if let Some(&(root, through)) = roots.get(&id) {
                StandInState::Waits { root, through }
            } else if (self.still_waited_for_by(id))
                .any(|(_, ls)| ls.iter().any(|p| self.level_solution(*p).is_none()))
            {
                StandInState::WaitsForLevels
            } else {
                StandInState::Left
            };
            out.push(StandIn {
                id,
                span: *span,
                text: text.clone(),
                state,
            });
        }
        out
    }

    /// For each unsolved term that waits: a blank, else a hole, that it waits for, itself or through
    /// other terms that wait, and through how few of those. Worked out BACKWARD from the blanks and
    /// holes, breadth first: a term that waits for one directly has it at no remove; then whatever
    /// waits for a term that has its answer takes the same, one further. So each "waits for" is
    /// gone along once, however long the chain; a ring of terms that wait for one another does no
    /// harm; and one that is in no answer waits for nothing that can be named.
    fn roots_of_what_waits(&self) -> Map<MetaId, (MetaId, u32)> {
        let mut roots: Map<MetaId, (MetaId, u32)> = Map::default();
        let mut waited_for_by: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut next = std::collections::VecDeque::new();
        for (i, e) in self.entries.iter().enumerate() {
            let g = MetaId(i as u32);
            if !matches!(e.origin, Origin::Guarded { .. }) || !self.is_open(g) {
                continue;
            }
            let (mut blank, mut hole) = (None, None);
            for (on, _) in self.still_waited_for_by(g) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                    if self.waits_for_its_type(b) {
                        waited_for_by.entry(b).or_default().push(g);
                    } else if self.is_hole(b) {
                        hole.get_or_insert(b);
                    } else {
                        blank.get_or_insert(b);
                    }
                }
            }
            if let Some(root) = blank.or(hole) {
                roots.insert(g, (root, 0));
                next.push_back(g);
            }
        }
        while let Some(g) = next.pop_front() {
            let (root, through) = *roots.get(&g).expect("it was given one when it was queued");
            for &h in waited_for_by.get(&g).map_or(&[][..], Vec::as_slice) {
                if !roots.contains_key(&h) {
                    roots.insert(h, (root, through + 1));
                    next.push_back(h);
                }
            }
        }
        roots
    }

    /// The unsolved metavariables and holes that the term behind `m` waits for ([`Origin::Guarded`]),
    /// through other such terms, in the order met. Empty if `m` stands for no term, or is solved.
    pub fn waits_on(&self, m: MetaId) -> Vec<MetaId> {
        let (mut found, mut todo) = (Vec::new(), vec![m]);
        let mut seen: Set<MetaId> = Set::default();
        while let Some(g) = todo.pop() {
            if self.is_solved(g) || !seen.insert(g) {
                continue;
            }
            for (on, _) in self.still_waited_for_by(g) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                    if self.waits_for_its_type(b) {
                        todo.push(b);
                    } else if seen.insert(b) {
                        found.push(b);
                    }
                }
            }
        }
        found
    }

    /// What each constraint that the term behind `g` still waits for is blocked on: metavariables,
    /// level metavariables. Nothing if `g` stands for no term. (Read off the run's own list: to go
    /// through the declaration's constraints for each stand-in made the horizon's listing cubic
    /// in a chain of them.)
    fn still_waited_for_by(
        &self,
        g: MetaId,
    ) -> impl Iterator<Item = (&Vec<MetaId>, &Vec<LevelParam>)> {
        let posted = match self.entry(g).origin {
            Origin::Guarded { run, .. } => self.waits.get(&run).map(|w| w.posted.as_slice()),
            _ => None,
        };
        (posted.unwrap_or_default().iter()).filter_map(|id| {
            match &self.constraints[id.0 as usize].state {
                ConstraintState::Blocked { on, on_levels, .. } => Some((on, on_levels)),
                ConstraintState::Failed => None,
            }
        })
    }

    /// The declaration's level names, each as it is written ([`crate::names::written`]), followed by
    /// its level metavariables' (`?ℓk`), for printing (each `?ℓk` made once and shared from then on).
    pub fn level_names(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
        let mut made = self.level_meta_names.borrow_mut();
        for k in made.len()..self.levels.len() {
            made.push(std::sync::Arc::from(format!("?ℓ{k}").as_str()));
        }
        decl.iter()
            .map(|s| std::sync::Arc::from(&*crate::names::written(s)))
            .chain(made[..self.levels.len()].iter().cloned())
            .collect()
    }

    /// [`Self::level_names`] for a text printed AS RECORDED, its levels not substituted: a level
    /// metavariable solved since to a constant, a level parameter or another open level
    /// metavariable gets that as its name; one solved to a compound level keeps its own
    /// ([`Self::level_shown`]). Builds a new table on each call, so use it for messages only.
    pub fn level_names_as_solved(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
        debug_assert_eq!(decl.len(), self.decl_levels as usize);
        let mut names = self.level_names(decl);
        for k in 0..self.levels.len() {
            let own = decl.len() + k;
            match self.level_shown(LevelParam(own as u32)) {
                LevelShown::Itself => {}
                LevelShown::Constant(c) => {
                    names[own] = std::sync::Arc::from(c.to_string().as_str())
                }
                LevelShown::Other(q) => {
                    if let Some(other) = names.get(q.0 as usize).cloned() {
                        names[own] = other;
                    }
                }
            }
        }
        names
    }

    /// What the level metavariable `p` is printed as by [`Self::level_names_as_solved`].
    pub fn level_shown(&self, p: LevelParam) -> LevelShown {
        if !self.is_level_meta(p) || self.level_solution(p).is_none() {
            return LevelShown::Itself;
        }
        match self.zonk_level(&Level::param(p, 0)).summands() {
            (c, []) => LevelShown::Constant(c),
            (0, [(q, 0)]) => LevelShown::Other(*q),
            _ => LevelShown::Itself,
        }
    }

    /// Record that the constraint `c`, posted LAST, waits on the unsolved among `on`. The caller
    /// registers `c` before any OTHER constraint is registered with any list (a re-blocked older
    /// one included), so a waiting list that already has `c` (an earlier repeat in `on`, or this
    /// posting's own registration a moment ago) has it as its last entry: no list is searched.
    pub(crate) fn block_newest(&mut self, c: ConstraintId, on: &[MetaId]) {
        debug_assert_eq!(
            c.0 as usize + 1,
            self.constraints.len(),
            "a constraint registered as the newest is not the last posted"
        );
        for m in on {
            if let MetaStatus::Unsolved { blocked } = &mut self.entries[m.0 as usize].status
                && blocked.last() != Some(&c)
            {
                debug_assert!(
                    !blocked.contains(&c),
                    "?{}'s waiting list has the newest constraint before its end",
                    m.0
                );
                blocked.push(c);
            }
        }
    }

    /// [`Self::block_newest`] for level metavariables.
    pub(crate) fn block_levels_newest(&mut self, c: ConstraintId, on: &[LevelParam]) {
        debug_assert_eq!(
            c.0 as usize + 1,
            self.constraints.len(),
            "a constraint registered as the newest is not the last posted"
        );
        for p in on {
            let blocked = &mut self.levels[(p.0 - self.decl_levels) as usize].2;
            if blocked.last() != Some(&c) {
                debug_assert!(
                    !blocked.contains(&c),
                    "?ℓ{}'s waiting list has the newest constraint before its end",
                    p.0
                );
                blocked.push(c);
            }
        }
    }

    // ---- level metavariables (spec §5.5) ----

    /// A fresh level metavariable.
    pub fn fresh_level(&mut self, origin: LevelOrigin) -> LevelParam {
        let made = u32::try_from(self.levels.len()).expect("level metavariable count fits u32");
        assert!(
            made < LEVEL_METAS_MOST,
            "level metavariables stay below those that stand for a lemma's level parameters"
        );
        self.levels.push((origin, None, Vec::new()));
        LevelParam(self.decl_levels + made)
    }

    /// `p` is the level of the universe at which `m` stands for a type.
    pub(super) fn level_is_of(&mut self, p: LevelParam, m: MetaId, (hole, written): (bool, bool)) {
        let what = self.entry(m).origin.describe();
        let origin = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        match (hole, written) {
            (true, _) => origin.of_the_hole = Some(m),
            (_, true) => {}
            _ => (origin.refined_from, origin.head) = (Some(m), what),
        }
    }

    /// `p` is a level of the data type to which `from`, which is `what`, was refined.
    pub(super) fn level_is_of_a_refined(&mut self, p: LevelParam, from: MetaId, what: &str) {
        let it = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        let [of, param] = [&it.head, &it.param].map(|it| crate::names::shown(it).into_owned());
        it.head =
            format!("the `{of}` that {what} was refined to, at its level parameter `{param}`");
        (it.refined_from, it.stated_by, it.item) = (Some(from), None, None);
    }

    /// The stand-in `m`, for the term `behind`, waits for `c`.
    pub(super) fn is_guarded_by(&mut self, m: MetaId, c: ConstraintId, behind: TmId) {
        let Origin::Guarded { run, .. } = self.entry(m).origin else {
            return;
        };
        self.constraints[c.0 as usize].guard = Some(run);
        let w = self.waits.entry(run).or_default();
        w.posted.push(c);
        if w.stands.is_empty() {
            w.stands.push((m, behind));
        }
    }

    pub(super) fn has_failed(&mut self, m: MetaId) {
        if let Origin::Guarded { run, .. } = self.entry(m).origin {
            self.waits.entry(run).or_default().failed = true;
        }
    }

    /// No report lists `m` as open.
    pub(super) fn is_not_owed(&mut self, m: MetaId) {
        let status = &mut self.entries[m.0 as usize].status;
        if let MetaStatus::Unsolved { .. } = status {
            *status = MetaStatus::Dropped;
            self.dropped += 1;
        }
    }

    pub fn is_level_meta(&self, p: LevelParam) -> bool {
        p.0 >= self.decl_levels && ((p.0 - self.decl_levels) as usize) < self.levels.len()
    }

    pub fn level_solution(&self, p: LevelParam) -> Option<&Level> {
        self.levels
            .get((p.0 - self.decl_levels) as usize)
            .and_then(|(_, s, _)| s.as_ref())
    }

    /// Solve the level metavariable `p := l`.
    pub fn solve_level(&mut self, p: LevelParam, l: Level) {
        if self.levels[(p.0 - self.decl_levels) as usize]
            .1
            .replace(l)
            .is_none()
        {
            self.levels_solved += 1;
            self.levels_solved_order.push(p);
        }
    }

    /// Appends to `found`, skipping any already in it, each unsolved metavariable of `t`, in the
    /// term's child order. These are all the `?N` a message that prints `t` can show, in close to
    /// the order it shows them but not always exactly: for one, the printer writes an `hcom`'s
    /// cap, its fourth child, after its tubes.
    pub fn unsolved_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
        let mut todo = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Tm::Meta(m) = ts.get(t)
                && m != LEFT_OUT
                && !self.is_solved(m)
                && !found.contains(&m)
            {
                found.push(m);
            }
            let mut kids = Vec::new();
            ts.each_child(t, &mut |c| kids.push(c));
            todo.extend(kids.into_iter().rev());
        }
    }

    /// [`Self::unsolved_in`] for LEVEL metavariables: appends to `found`, skipping any already in
    /// it, each one still open in the levels `t` writes (a universe's, a level argument's) once
    /// the solved ones are substituted, as the display substitutes them ([`Self::zonk_level`]:
    /// `?ℓ1 := ?ℓ0` shows, and lists, `?ℓ0`), in the term's child order.
    pub fn unsolved_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
        self.levels_in(ts, t, found, false);
    }

    /// The level metavariables a print of `t` as recorded shows ([`Self::level_names_as_solved`]):
    /// each one `t` writes that is open or was solved to a compound level; one solved to another
    /// open one is listed as that other. Appended to `found` in child order, skipping repeats.
    pub fn written_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
        self.levels_in(ts, t, found, true);
    }

    /// The walk [`Self::unsolved_levels_in`] and [`Self::written_levels_in`] share: each level the
    /// term writes is read as [`Self::level_shown`] shows it, or with the solved ones substituted.
    fn levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>, as_written: bool) {
        let mut note = |l: &Level| {
            if as_written {
                for &(p, _) in l.summands().1.iter() {
                    let written = match self.level_shown(p) {
                        LevelShown::Itself => p,
                        LevelShown::Other(q) => q,
                        LevelShown::Constant(_) => continue,
                    };
                    if self.is_level_meta(written) && !found.contains(&written) {
                        found.push(written);
                    }
                }
                return;
            }
            for &(p, _) in self.zonk_level(l).summands().1.iter() {
                if self.is_level_meta(p) && self.level_solution(p).is_none() && !found.contains(&p)
                {
                    found.push(p);
                }
            }
        };
        let mut todo = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = todo.pop() {
            if !seen.insert(t) {
                continue;
            }
            match ts.get(t) {
                Tm::Type(l) => note(&ts.get_level(l)),
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => {
                    for i in 0..ls.len() {
                        note(&ts.level_arg(ls, i));
                    }
                }
                _ => {}
            }
            let mut kids = Vec::new();
            ts.each_child(t, &mut |c| kids.push(c));
            todo.extend(kids.into_iter().rev());
        }
    }

    /// [`Self::first_undetermined_in`] as a message names it: "?3 (the implicit argument {A} of
    /// `f`)", "?ℓ0 (the level argument {ℓ} of `f`)".
    pub fn undetermined_in(&self, ts: &Terms, t: TmId, holes_too: bool) -> Option<String> {
        (self.first_undetermined_in(ts, t, holes_too)).map(|u| match u {
            Undetermined::Meta(m) => {
                format!("{} ({})", self.shown(m), self.entry(m).origin.describe())
            }
            Undetermined::Level(p) => self.describe_level_meta(p),
        })
    }

    /// The first unsolved metavariable or level metavariable that `t` mentions, a solved one read
    /// through to its solution; a hole counts only when `holes_too`. For a term that waits for its
    /// type ([`Origin::Guarded`]): what it waits for ([`Self::waits_on`]), a metavariable before a hole.
    ///
    /// A LEVEL is looked at as it is written, with nothing substituted: one that is solved to another that is open counts as determined. So this is for a
    /// term whose levels are zonked. [`Self::first_undetermined_in_what_is_not_zonked`] reads them through.
    pub fn first_undetermined_in(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
    ) -> Option<Undetermined> {
        self.first_undetermined(ts, t, holes_too, Some(false), &|_| false)
    }

    /// [`Self::first_undetermined_in`] for a term that has not been zonked, such as a value just read back: a solved level metavariable is read through to
    /// its solution too.
    pub fn first_undetermined_in_what_is_not_zonked(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
    ) -> Option<Undetermined> {
        self.first_undetermined(ts, t, holes_too, Some(true), &|_| false)
    }

    /// Whether [`Self::first_undetermined_in_what_is_not_zonked`] finds something, a hole too, outside the parts that are `closed`.
    pub(crate) fn something_is_open_but_in(
        &self,
        ts: &Terms,
        t: TmId,
        closed: &dyn Fn(TmId) -> bool,
    ) -> bool {
        (self.first_undetermined(ts, t, true, Some(true), closed)).is_some()
    }

    fn first_undetermined(
        &self,
        ts: &Terms,
        t: TmId,
        holes_too: bool,
        levels_through: Option<bool>,
        closed: &dyn Fn(TmId) -> bool,
    ) -> Option<Undetermined> {
        let open_in = |l: Level| match levels_through? {
            true => self.open_level_in(&self.zonk_level(&l)),
            false => self.open_level_in(&l),
        };
        // (a walk of the term GRAPH, each node once: `t` may be a zonk's output, whose shared
        // subterms unfold to a tree exponentially larger than what the zonk built and counted)
        let mut stack = vec![t];
        let mut seen = self.node_set();
        while let Some(t) = stack.pop() {
            if closed(t) || !seen.insert(t) {
                continue;
            }
            match ts.get(t) {
                Tm::Meta(LEFT_OUT) => {}
                Tm::Meta(m) => {
                    let e = self.entry(m);
                    match (&e.origin, e.solution()) {
                        (Origin::Hole { .. }, _) if !holes_too => {}
                        // a solved one left folded (a lifted `where`-bound function, say) is as
                        // determined as its solution
                        (_, Some(solution)) => stack.push(solution),
                        (Origin::Guarded { .. }, None) => {
                            let on = self.waits_on(m);
                            let blank = on.iter().find(|b| !self.is_hole(**b));
                            match blank.or(on.first().filter(|_| holes_too)) {
                                Some(&b) => {
                                    self.came_through.set(Some(m));
                                    return Some(Undetermined::Meta(b));
                                }
                                None if on.is_empty() => return Some(Undetermined::Meta(m)),
                                None => {}
                            }
                        }
                        (_, None) => return Some(Undetermined::Meta(m)),
                    }
                    continue;
                }
                Tm::Type(l) => {
                    if let Some(p) = open_in(ts.get_level(l)) {
                        return Some(Undetermined::Level(p));
                    }
                }
                Tm::Def(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::PathCon(_, ls) => {
                    for i in 0..ls.len() {
                        if let Some(p) = open_in(ts.level_arg(ls, i)) {
                            return Some(Undetermined::Level(p));
                        }
                    }
                }
                _ => {}
            }
            ts.each_child(t, &mut |c| stack.push(c));
        }
        None
    }

    /// "?ℓN (the level argument {ℓ} of `f`)" for a level metavariable of this declaration.
    pub(crate) fn describe_level_meta(&self, p: LevelParam) -> String {
        let l = self.level_meta_legend(p);
        format!("{} ({})", l.name, l.whose)
    }

    /// Where the level metavariable `p` of this declaration came from.
    pub fn level_origin(&self, p: LevelParam) -> &LevelOrigin {
        &self.levels[(p.0 - self.decl_levels) as usize].0
    }

    /// A level metavariable of this declaration as a message's legend says it.
    pub fn level_meta_legend(&self, p: LevelParam) -> LevelLegend {
        self.level_meta_legend_under(p, None)
    }

    /// [`Self::level_meta_legend`]; `written`: how the text writes the item whose level argument it is.
    pub(crate) fn level_meta_legend_under(
        &self,
        p: LevelParam,
        written: Option<String>,
    ) -> LevelLegend {
        let o = &self.levels[(p.0 - self.decl_levels) as usize].0;
        let name = format!("?ℓ{}", p.0 - self.decl_levels);
        let whose = if o.written_as_a_blank && o.head.is_empty() {
            "a level that is written as a blank".to_string()
        } else if o.of_the_hole.is_some() {
            "the universe level of the type that goes in this hole".to_string()
        } else if o.refined_from.is_some() {
            format!("the universe level of {}", o.head)
        } else if o.param.is_empty() {
            // (of a form that takes no level argument: `head` says what it is)
            format!("the universe level of {}", o.head)
        } else if let Some(con) = &o.stated_by {
            format!(
                "the universe level `{}` of `{}` in the type that constructor `{con}` states for itself",
                crate::names::shown(&o.param),
                crate::names::shown(&o.head),
                con = crate::names::shown(&con)
            )
        } else {
            format!(
                "the level argument {} of `{}`",
                crate::names::braced(&o.param),
                written.unwrap_or_else(|| crate::names::shown(&o.head).to_string())
            )
        };
        LevelLegend {
            name,
            whose,
            site: o.site,
        }
    }

    /// The first unsolved level metavariable among `l`'s own summands (no substitution), if any.
    pub(super) fn open_level_in(&self, l: &Level) -> Option<LevelParam> {
        l.summands()
            .1
            .iter()
            .map(|&(p, _)| p)
            .find(|&p| self.is_level_meta(p) && self.level_solution(p).is_none())
    }

    // ---- the horizon (spec §5.7) ----

    /// The body of the clause, or of a local form's case, at this place has been read.
    pub(super) fn a_clause_is_read(&mut self, span: Span) {
        self.clauses_read.push(span);
    }

    /// For each hole, by where it is written: the places of the source texts whose comparisons still
    /// wait in the waiting list (`blocked`) of its metavariable (spec §5.2), and of the terms that are stood for while those comparisons wait
    /// (the comparison's own place can be the hole itself: a composition's is its tube, a case's its body), unordered, with repeats. And so on
    /// through those terms: what waits for a term that waits for the hole waits for the hole. A hole that is elaborated
    /// more than once (once in each branch of a cofibration) has the places of all its metavariables.
    ///
    /// A comparison need not wait in the list of each hole that it hangs on. The face check of a case that matches further compares a stuck eliminator, with the
    /// holes in its methods, with a neighbor's case that is stood for: it waits for that term alone. So two more things count. What waits for a term that is stood for
    /// waits for each hole that stands IN that term. And a comparison that waits is listed under each hole that is written in its own place.
    ///
    /// The place of such a face check is the case's FIRST clause, and the case's own term is stood for while the check waits. Under a hole that stands in that term the check is
    /// listed by the clause in which the hole is written ([`Self::a_clause_is_read`]), and it is listed under every such hole.
    pub(super) fn waiting_for_holes(&self, ts: &Terms) -> Map<Span, Vec<Span>> {
        let mut out: Map<Span, Vec<Span>> = Map::default();
        // for an open metavariable, the terms that are stood for in which it stands
        let mut stands_in: Map<MetaId, Vec<MetaId>> = Map::default();
        for (m, e) in self.entries.iter().enumerate() {
            let (MetaStatus::Unsolved { .. }, Origin::Guarded { run, .. }) = (&e.status, &e.origin)
            else {
                continue;
            };
            let m = MetaId(m as u32);
            let term = self
                .waits
                .get(run)
                .and_then(|w| w.stands.iter().find(|s| s.0 == m));
            let (mut found, mut levels) = (Vec::new(), Vec::new());
            if let Some(&(_, term)) = term {
                // (not in the type that it states)
                let term = if let Tm::The(_, it) = ts.get(term) {
                    it
                } else {
                    term
                };
                self.open_in(ts, term, &mut found, &mut levels);
            }
            for inner in found {
                stands_in.entry(inner).or_default().push(m);
            }
        }
        for (hole, e) in self.entries.iter().enumerate() {
            let Origin::Hole { span } = &e.origin else {
                continue;
            };
            let sites = out.entry(*span).or_default();
            let holds = |c: &Span| c.start <= span.start && span.end <= c.end;
            // the terms that are stood for in which the hole stands, however deep
            let (mut inside, mut outward) = (Set::<MetaId>::default(), vec![MetaId(hole as u32)]);
            while let Some(m) = outward.pop() {
                for outer in stands_in.get(&m).into_iter().flatten() {
                    if inside.insert(*outer) {
                        outward.push(*outer);
                    }
                }
            }
            let listed_at = |m: Option<MetaId>, c: &Constraint, at: Span| {
                let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                let mut its_own = stood_for.iter().flat_map(|w| &w.stands).map(|s| s.0);
                let of_its_case = match m {
                    Some(m) => inside.contains(&m),
                    None if c.demanded.contains(&MetaId(hole as u32)) => false,
                    None => its_own.any(|m| inside.contains(&m)),
                };
                // (the clause beside `at`: the widest that holds the hole and not `at`; a case of a local form in it is narrower)
                let beside = |c: &Span| holds(c) && !(c.start <= at.start && at.end <= c.end);
                if !of_its_case || holds(&at) {
                    return at;
                }
                let own = (self.clauses_read.iter().copied().filter(beside))
                    .max_by_key(|c| c.end - c.start);
                own.unwrap_or(at)
            };
            let (mut todo, mut seen) = (vec![MetaId(hole as u32)], Set::<MetaId>::default());
            while let Some(m) = todo.pop() {
                let MetaStatus::Unsolved { blocked } = &self.entry(m).status else {
                    continue;
                };
                if !seen.insert(m) {
                    continue;
                }
                todo.extend(stands_in.get(&m).into_iter().flatten());
                let waiting = blocked.iter().map(|c| self.constraint(*c));
                for c in waiting.filter(|c| c.is_waiting()) {
                    let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                    sites.push(listed_at(None, c, c.site));
                    for (m, _) in stood_for.iter().flat_map(|w| &w.stands) {
                        if let Origin::Guarded { span, .. } = &self.entry(*m).origin {
                            sites.push(listed_at(Some(*m), c, *span));
                            todo.push(*m);
                        }
                    }
                }
            }
            for c in self.constraints.iter().filter(|c| c.is_waiting()) {
                let at = listed_at(None, c, c.site);
                if holds(&at) {
                    sites.push(at);
                }
            }
        }
        out
    }

    /// Appends to `levels` each unsolved level metavariable of `l`, through the solutions of the solved ones, by its place in [`Self::levels`].
    fn open_in_level(&self, l: &Level, levels: &mut Vec<usize>) {
        for &(p, _) in self.zonk_level(l).summands().1 {
            let k = (p.0.wrapping_sub(self.decl_levels)) as usize;
