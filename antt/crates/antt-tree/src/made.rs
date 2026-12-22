






























                ([Some(*it), None], &[][..])
            _ => ([None; 2], &[][..]),
            Shows::AtItsUse(all) => ([None; 2], &all[..]),
            Shows::Goal(it) => ([Some(*it), None], &[][..]),
            Shows::Name(it) | Shows::Checked(it) | Shows::Synthesized(it) | Shows::Bound(it) => {
            Shows::Term(t, ty) => ([Some(*t), *ty], &[][..]),
            }
        /// the signature's implicit binders that lie ahead, past an explicit one
        ahead: Vec<Thing>,
        blank: Blank,
        block: bool,
        boundary: Vec<(Shown, Shown, Option<Shown>)>,
        given: bool,
        in_a_match: bool,
        k: u32,
        let (one, more) = match &self.is {
        one.into_iter().flatten().chain(more.iter().copied())
        probe: Option<bool>,
        record: u32,
        sort: crate::ids::Sort,
        var: Var,
        };
    #[default]
    #[default]
    /// 65536 + k
    /// [`Made::filled`], and no types; a term is read only if its place touches this stretch
    /// [`Made::hovers`] are wanted
    /// `e` are wanted.
    /// `f.@unfolding`
    /// `h.@clauses`
    /// `open` defines.
    /// `R.f`
    /// `steps`, by [`Phase`]
    /// `Written`, `Implicit` or `Field`
    /// `x.@unfold-k`, and what holds its body
    /// a declaration with holes stands by its signature
    /// a declaration with holes, by its type alone
    /// a name on an `unfolding` line or in `unfold … in` that unfolds nothing
    /// a name's type
    /// a part of tag 1, 2, 3 or 5 (docs/kernel/wire.md), whose names and levels count from 0
    /// a pattern's variable may be spelled like a constructor of its type, which is a data type
    /// a run that has guessed what is left open, and ended with nothing open: its `told.fits`
    /// a tactic that refuses may try more, to add advice to its words
    /// a tactic's account of its call, by its number in [`Made::remarks`]
    /// a tactic's proof, which it writes another way after a no
    /// a tactic's, by its number in [`Made::remarks`]
    /// a term that is checked at `[φ] → A`
    /// a tube in the face of a path constructor
    /// a type in no universe
    /// a written clause, or a case of an `elim`, computes as written
    /// An abstract function by its signature: the symbol, the holder with no body yet, the constant. The body is not read.
    /// apart
    /// at a call that `first_of` went past, which could not use its list or goal
    /// at a refused call in an entry, the rest of which is not read
    /// at a refused call whose text names a variable, the second of `of`, that is bound to a hole
    /// at the blank, which the tactic has solved by its own choice
    /// at the call: its last argument is refused against this type
    /// blanks made and solved
    /// blanks that nothing determined
    /// by the blank of a hole
    /// Chains of calls `f ⦃g ⦃… x⦄⦄`: the ids of the instances `f`, `g`, …, and of `x` its level (`Ok`) or, if it is an instance, its id.
    /// clauses whose right side was carried over from the compiled case (s6 §6.8): by a rule of the text, and since it could not be read
    /// Each time a tactic was run, with the steps of its task; a note's `@making` is a number here. One that is no case of the call (it
    /// Empty where the group stopped before it knew: all are then unadmitted.
    /// field `k` of a declared record; `given`: in a record term
    /// Filling in `told` and `shown` stopped, at this limit or on a fault: they are empty.
    /// how far the signature got by itself
    /// how many of the first variables it shares, how many it skips, and the terms for the rest of its context; level blank k is parameter
    /// how many terms cost too much to be compared with what they were made from
    /// if a limit stopped the search for what determines implicit arguments: whose they are, and their names
    /// if a single charge was larger than the limit: the steps before it
    /// instance variables
    /// it; with a face of a path constructor's case, the call that it is. `probe`: `{! e !}`, and whether `e` gave the type.
    /// nodes as on the wire, whose names and levels count from 0, and one form more, which no kernel reads: a blank is tag 51, its number,
    /// of a binder: the type that the context of this handle has for it
    /// of a call; `of` names its tactic first
    /// Of a data declaration. If one of these, or a record's projection, is refused, `stop` says so and `rows` still name the type, which
    /// of a definition in blocks: which of their parameters it uses
    /// of a head: the types of its explicit arguments, then that of the application
    /// of a question: the sides differ
    /// of a run of many steps: the definitions that it unfolded, with how often
    /// of a run of many steps: the solutions that took long to write out, the largest first
    /// of an `open`: what each listed name is
    /// Of functions with holes or open blanks: what their bodies have put lies after this mark and goes once all is told. The signatures
    /// of its name
    /// of the term that it made: its nodes as a graph, and as a tree if that could be counted
    /// One for each name, in order: a function; a block's members; a record, then its fields; each sort, then its constructors; what an
    /// Refused, declined or at a limit. `None`: admitted, or with holes or open blanks.
    /// s6 §6.7
    /// some of that was before the verdict, and not where words were made
    /// stays.
    /// terms.
    /// text that was read and is in no term
    /// that were put last stay.
    /// the `_`, or the application up to the argument that is written next
    /// the application
    /// The blank that stands for it has the goal's type and context. `boundary`: what a filling must be on each face that is carried to
    /// the body of a clause, with the patterns after the hypothesis, and perhaps a `where` block
    /// the body of a face or tube, the sides of a pair, the type after `[φ] →`
    /// the body of a λ, with the binders after the hypothesis
    /// the cases of this `elim` were not put to the kernel, since too many others nest in it (s6 §6.8)
    /// the expected types around a refusal, and with hovers around a hole, of which the host wants parts ([`Shows::Goal`])
    /// the field's row; none for a label of a record type with no name
    /// the holes that a group may hold though it is admitted: those of a term in reserve that was never read
    /// the item's whole name; empty for a question
    /// the label of this projection
    /// the label, or the `_` of a pattern, that is written here
    /// the limits of the group's task: steps, bytes of values, the lowest address of the stack
    /// the longest first
    /// the most steps first
    /// the most work beside evaluation that a run did, five units to a step
    /// The name that heads this application, section or call, or that the node is; of an operator, each part.
    /// the node's term, and its type unless it is a pretype
    /// the projections by which the kernel comes to it; empty: as written
    /// the rest of a telescope
    /// The run tries a probe `{! e !}`: the tree has `e` where the probe stood, at this place. `true`: only the notes of the tactics in
    /// the same is not known, since the variable's type takes too long to compute
    /// the session keeps the words under that number
    /// the terms of the nodes that cover this stretch ([`Shows::Term`])
    /// the whole names of the sorts and of the constructors
    /// the words of a panic while terms were compared with what they were made from, which moves no verdict
    /// the work that reading one type back may take, if more than a message's term gets
    /// this text stands under this face, which can never hold, and is neither checked nor used
    /// those of the run that took most
    /// types only of what lies inside this stretch
    /// under this face, which cannot hold
    /// Up to the `open` line at which the tree is cut off, for [`Made::opened`]. Nothing is put.
    /// waited, or is of an earlier run) has no call.
    /// what a `V`, `vin` or `vproj` has where its dimension is 0
    /// What is derived from the tree's data declaration, which was admitted under this id before the prelude was whole.
    /// what stands there; if it is not `read`, only its context counts
    /// What tactics have said, by the numbers in `Matter::ByATactic` and `NoteKind::Tactic`, each with the number of its task if it shows
    /// what the handles of all these stand for; a term is the number of a node of `shown`
    /// what the node is checked against
    /// what the row stands for: a definition, an axiom, a sealed constant
    /// what was said where the core's code broke, in any run
    /// where a refusal of it stands, unless it names one of these nodes
    /// whether a refusal is to say more than its kind
    /// which reading of a clause's text it comes from; 0 outside matches
    Account(u32),
    Admitted,
    Assumed,
    AtAPartialType,
    AtItsUse(Vec<Shown>),
    Binder(Var),
    Binders,
    Blank, BlankOrigin, Finding, KernelKind, Limit, Said, Shown, Sym, Thing, Told, Unsolved,
    Bound(Shown),
    BoundToAHole,
    Call(OfACall),
    Call,
    Checked(Shown),
    Clause,
    Clauses,
    Clauses,
    Cofibration,
    Confirmation,
    Cutting,
    Data(Vec<String>, Vec<String>),
    Decided(Blank),
    Declared,
    Def(Role),
    Derived(u32),
    Derived,
    Differ,
    Dimension,
    Dropped,
    Field {
    Form,
    Formula(Place),
    Goal {
    Goal(Shown),
    HasHoles,
    Head(TmId),
    Holder,
    HolderOfAForm,
    InAV,
    LabelOf(TmId),
    Left(Shown),
    Limit(Limit, Said),
    Name(Shown),
    NestNotChecked,
    NeverHolds(Shown, TmId, Dead),
    No(KernelKind, Said, Option<Place>),
    Node(TmId),
    NotRead,
    OneElement,
    PassedOver,
    Patterns {
    Projection,
    Proof,
    pub advice: bool,
    pub allow_holes: bool,
    pub ask: Ask,
    pub asked: Asked,
    pub at: Hovered,
    pub at: Place,
    pub at: Place,
    pub beside: u64,
    pub binder: Option<(Sym, String)>,
    pub blanks: (u32, u32),
    pub broke: Vec<String>,
    pub broke_deciding: bool,
    pub bytes: u64,
    pub bytes: Vec<u8>,
    pub calls: Vec<(Option<crate::syntax::TmId>, u64)>,
    pub calls: Vec<(Vec<u32>, Result<u32, u32>)>,
    pub carried: (u32, u32),
    pub copy: u32,
    pub derived: Vec<(crate::ids::Sort, crate::rows::Derived)>,
    pub determined: Vec<Option<How>>,
    pub doing: Doing,
    pub examined: Option<(Thing, Vec<String>)>,
    pub filled: Vec<Filled>,
    pub fillings: Option<Place>,
    pub fixity: Option<Fixity>,
    pub floor: usize,
    pub fn shown(&self) -> impl Iterator<Item = Shown> {
    pub found_again: Vec<(Blank, FoundAgain)>,
    pub goals: bool,
    pub guessed: Option<Box<Made>>,
    pub hold_broke: Option<String>,
    pub holes: Vec<Hole>,
    pub holes_spared: Vec<crate::syntax::TmId>,
    pub hovers: bool,
    pub hovers: Vec<Hover>,
    pub is: HoleIs,
    pub is: Shows,
    pub kernel: Kernel,
    pub kind: NoteKind,
    pub labels: Vec<String>,
    pub large: Vec<SolvedLate>,
    pub largest: u64,
    pub levels: Vec<u32>,
    pub lifted: Option<crate::looks::Mark>,
    pub name: Option<Name>,
    pub name: String,
    pub nos: Vec<(No, Option<u32>)>,
    pub notes: Vec<Note>,
    pub of: Option<TmId>,
    pub of: Vec<Thing>,
    pub one_charge: Option<u64>,
    pub opened: Option<Vec<Opened>>,
    pub origin: BlankOrigin,
    pub origin: BlankOrigin,
    pub own_work: Vec<OwnWork>,
    pub peak_bytes: u64,
    pub phases: [u64; 6],
    pub place: Place,
    pub place: Place,
    pub place: Place,
    pub place: Place,
    pub places: Vec<(u32, Place)>,
    pub probe: Option<(Place, bool)>,
    pub read: bool,
    pub remarks: Vec<(call::Note, Option<u32>)>,
    pub row: Option<Item>,
    pub rows: Vec<Declared>,
    pub shown: Vec<u8>,
    pub signature: Signature,
    pub solved_late: Vec<SolvedLate>,
    pub steps: u64,
    pub steps: u64,
    pub steps: u64,
    pub steps: u64,
    pub stop: Option<Finding>,
    pub tasks: Vec<Task>,
    pub telescope: Vec<Option<Implicit>>,
    pub term: Option<(u64, Option<u64>)>,
    pub term: Shown,
    pub terms_over: Option<Place>,
    pub told: Told<u32, Level>,
    pub unfolded: Vec<(u32, u64)>,
    pub unheld: u32,
    pub unsolved: Vec<Unsolved>,
    pub untold: Option<Option<Limit>>,
    pub uses: Option<Vec<bool>>,
    pub what: What,
    pub whose: Option<LeftOut>,
    pub within: Option<Place>,
    pub worded: bool,
    pub work: u64,
    Question(About),
    ReadingBack,
    Record,
    Rejected,
    Retrying,
    Section,
    Shared,
    Signature,
    SignatureNotAdmitted,
    Sortless(Sortless),
    Statement,
    Symbol,
    Synthesized(Shown),
    Tactic(u32),
    Telescope,
    Term(Shown, Option<Shown>),
    Term,
    Terms,
    Token(Place),
    TubeInAFace,
    Twin,
    UnfoldsNothing,
    Unification,
    Universe,
    Unreachable(Shown),
    UpToTheOpen,
    VariableAtADearType(Var),
    VariableLikeAConstructor {
    Where,
    Whole,
    WritingOut,
    Yes,
    Zonking,
    }
    },
    },
    },
    },
#[derive(Clone, Copy, Debug, Default)]
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[derive(Clone, Copy, Debug, PartialEq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a group is asked for, what it puts to the kernel, and what it gives back.
/// `determined` its fields and then its type's parameters.
/// A blank with its place, its origin and its binder's name (s7 §7.1). `steps`: in `solved_late`, how long comparisons went on without
/// A written `_`, or an implicit argument or field that is left out.
/// In the order of reading: of two at one place, in one branch of one copy, the later counts.
/// it; in `large`, how long writing its solution took.
/// Names and shapes: s4 §4.12, §4.14, §4.15; Appendix B.
/// One part for the kernel (docs/kernel/wire.md).
/// Said beside a verdict, whatever it is.
/// The instances that a look-up at a hole would find: a print of its goal may leave them out.
/// The part of a new row that elaboration decides; the session adds what the text says. Of a constructor, `telescope` has its fields, and
/// What else an editor asks, where hovers are wanted, or a host.
/// What is passed over under a face that can never hold.
/// What steps are spent on.
/// Where the text leaves something out, what, and the name of its binder.
/// Work that no text asks for by name, where it took many steps (s7 §7.1).
impl Hover {
pub enum About {
pub enum Answer {
pub enum Ask {
pub enum Dead {
pub enum Doing {
pub enum HoleIs {
pub enum Hovered {
pub enum NoteKind {
pub enum OfACall {
pub enum Phase {
pub enum Role {
pub enum Shows {
pub enum Signature {
pub enum What {
pub struct Asked {
pub struct Declared {
pub struct Filled {
pub struct FoundAgain {
pub struct Hole {
pub struct Hover {
pub struct Made {
pub struct Mode {
pub struct Note {
pub struct Opened {
pub struct OwnWork {
pub struct Part {
pub struct SolvedLate {
pub type LeftOut = (Place, BlankOrigin, Option<(Sym, String)>);
use crate::call::{self, No, Task};
use crate::finding::parts::Sortless;
use crate::finding::{
use crate::ids::{Item, Level, Place};
use crate::Name;
use crate::rows::{Fixity, How, Implicit, Kernel};
use crate::syntax::{TmId, Var};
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
