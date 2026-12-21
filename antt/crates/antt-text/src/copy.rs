// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies a kernel term out of the arena into a [`Term`]: it looks up the names of the items that the term
//! mentions, chooses a name for every binder, and recognizes the shapes that have a spelling of their own
//! (a path type, a `×` type). It walks the term as `crate::print::Printer` does, so that the names
//! are the ones that printer chooses.

use crate::names::Made;
use crate::print::{Names, Printer, free_indices, holds, occurs, positional};
use crate::show::{
    Applying, Home, ImplicitName, Item, Level, NameWriter, Node, NodeId, Ref, Spelling, Term,
    trial::{ForATrial, Trial},
};
use antt_terms::Globals;
use antt_terms::StackBudget;
use antt_terms::interval::{Cof, CofF, CofVar, Holds, I, ILvl};
use antt_terms::level::LevelParam;
use antt_terms::published::{Items, Showing};
use antt_terms::syntax::{
    Args, ConRef, DefId, Fields, LevelArgs, Name, RecordId, SortRef, Terms, Tm, TmId,
};
use std::cell::Cell;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

mod known;
use known::{Closed, Known, Shape};

/// What a node of a copy refers to by its name. A [`Term`] holds no handle into a session, so this is given beside
/// it ([`Copier::term_under_with_referents`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Referent {
    /// The variable that `taken[position]` names. It is one of the caller's if the position is below the length
    /// that `taken` had at the call, and else one that the term itself binds.
    Variable(usize),
    Def(DefId),
    Sort(SortRef),
    Record(RecordId),
    Con(ConRef),
    /// The field of that number of a declared record. No node refers to one: it is what [`Copier::knowing_implicits`]'s question is
    /// asked about for an application of `r.f`.
    Field(RecordId, u32),
    /// A constructor read as the function of its type's parameters, all implicit, and of its fields. No node refers to one either.
    ConOfParameters(ConRef),
}

type ByItem<T> = std::cell::RefCell<crate::hashed::Map<Referent, T>>;

/// Of an item, under `name`: where its own name begins in its whole name, the ways to write it, and how it is written if no path leads to its module.
struct Asked {
    name: Arc<str>,
    own: Option<u32>,
    ways: Vec<Spelling>,
    otherwise: std::cell::OnceCell<Option<Spelling>>,
    /// [`Copier::knowing_what_gave_way`]'s answer
    gave_way: Option<String>,
    used: std::cell::OnceCell<Option<Option<crate::show::Fixity>>>,
}

/// [`Copier::knowing_where_own_names_begin`]'s question.
pub type OwnNames<'g> = Box<dyn Fn(Referent, &str) -> Option<u32> + 'g>;

/// [`Copier::knowing_what_gave_way`]'s question.
pub type GaveWay<'g> = Box<dyn Fn(DefId) -> Option<String> + 'g>;

/// How many arguments, those of nested calls among them, are looked at for one mark ([`Copier::folding_what_is_passed_on`]), and how many nodes for one [`Walk::can_wait`].
const ARGUMENTS_LOOKED_AT: u32 = 1024;

/// How many calls, one inside another, are looked at for one [`Walk::wants_its_place`], and how many constructors' values for the arguments of one spine ([`Walk::tells`]). Past them the answer is no.
const CALLS_THAT_WAIT: u32 = 32;

/// [`Copier::inside_blocks`]'s question.
pub type Silent<'g> = Box<dyn Fn(Referent) -> (u32, u32) + 'g>;

/// One position of an item's telescope ([`Copier::knowing_implicits`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Position {
    Explicit,
    Implicit { name: ImplicitName, told_by: Told },
}

/// The later explicit positions whose types determine an implicit one EXACTLY, as far as antt recorded them at the item's declaration. There it stands whole, as a pattern, with
/// nothing above it that a use can make drop it: not in the spine of a variable, be that an argument, which the use supplies (`P a` at `P := λ _. ℕ` forgets `a`), or one that the
/// type binds (at a type with one element, conversion reads neither side). Nor does it stand in a part whose type depends on an earlier part that mentions it. So two applications whose
/// arguments at such a position have one type have one value here, up to computation (argued, not proved).
///
/// A bit for each of the next 64 positions. Packed: a loaded library has one for each position.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(Rust, packed)]
pub struct Told(u64);

impl Told {
    pub const BY_NONE: Told = Told(0);

    fn bit(later: usize) -> u64 {
        let bit = (later.checked_sub(1)).and_then(|it| 1u64.checked_shl(it.try_into().ok()?));
        bit.unwrap_or(0)
    }

    /// With the position that comes `later` positions after the implicit one.
    #[must_use]
    pub fn and_by(self, later: usize) -> Told {
        Told(self.0 | Told::bit(later))
    }

    pub fn is_by(self, later: usize) -> bool {
        self.0 & Told::bit(later) != 0
    }

    #[must_use]
    pub fn on_both(self, other: Told) -> Told {
        Told(self.0 & other.0)
    }

    pub fn bits(self) -> u64 {
        self.0
    }

    pub fn of_bits(bits: u64) -> Told {
        Told(bits)
    }
}

/// An implicit position of one application: a number for the head with its arguments, and the position. Applications that are written alike share it, and so do arguments in `⦃ ⦄` that are.
pub type Site = (u64, u32);

/// The position in the [`Site`] of an argument in `⦃ ⦄`.
const AN_INSTANCE: u32 = u32::MAX;

/// Who can read a print back ([`Copier::asking`]).
pub trait Reader {
    /// A hash of `t`, a type over the first `depth` variables, and of all that decides how a print of it is read. `None`: no print of it is read back.
    fn asked(&self, t: TmId, depth: usize) -> Option<u64>;
    /// Whether the variable at that level has a name that may not be used at the place.
    fn is_barred(&self, level: u32) -> bool;
    /// Whether it has all the candidates that a look-up has at the place.
    fn knows_the_instances(&self) -> bool;
    /// A hash of the term's tree, binder names apart.
    fn number(&self, t: TmId) -> u64;
    /// How `trial`, a print of the type `t` over the first `depth` variables of the context, is read there.
    fn reads(&self, trial: &Trial, t: TmId, depth: usize) -> Reading;
    fn settled(&self) -> &Settled;
}

/// The arguments that each print writes, by a hash of the type, its context and the rule's text. A [`Site`] is kept as its places in the rule's copy, since its own number depends on the depth.
pub type Settled = std::cell::RefCell<crate::hashed::Map<u64, Writes<usize>>>;

/// [`Reader::reads`]'s answer.
pub enum Reading {
    /// it is read as a type that converts with the one that was printed
    Back,
    /// these arguments, which the print leaves out, were not found
    Wants(Vec<Site>),
    /// it is refused, or read as another type
    Otherwise,
    /// it was not read
    Untried,
}

/// Which arguments in braces a copy writes.
#[derive(Clone, Default)]
pub enum Braces<S> {
    /// those that no printed argument determines ([`implicits_told`])
    #[default]
    ByTheRule,
    These(std::rc::Rc<[S]>),
    All,
}

/// The same, and which of those in `⦃ ⦄` that their rule writes, if not all.
#[derive(Clone, Default)]
pub struct Writes<S = Site>(Braces<S>, Option<std::rc::Rc<[S]>>);

impl<S> Writes<S> {
    fn by<T>(&self, others: impl Fn(&[S]) -> Option<Vec<T>>) -> Option<Writes<T>> {
        let braces = match &self.0 {
            Braces::ByTheRule => Braces::ByTheRule,
            Braces::These(these) => Braces::These(others(these)?.into()),
            Braces::All => Braces::All,
        };
        match &self.1 {
            Some(these) => Some(Writes(braces, Some(others(these)?.into()))),
            None => Some(Writes(braces, None)),
        }
    }
}

/// How many prints are read, each with more arguments put back, before the rule's print is tried.
const ROUNDS: usize = 6;

/// A longer print goes by the rule: it would take long to read.
const READ_AT_MOST: usize = 2048;

/// An instance ([`Variables::is_found_again`]): a definition or a variable by its level, under calls of these definitions, the outermost first. Each takes one instance argument, which determines its others.
pub type Found = (Vec<DefId>, Referent);

/// [`Copier::knowing_what_a_pattern_reads_as_an_item`]'s question.
pub type ItemsNamed<'g> = Box<dyn Fn(&str) -> bool + 'g>;

/// [`Copier::knowing_implicits`]'s question.
pub type Telescopes<'g> = Box<dyn Fn(Referent) -> Option<Arc<[Position]>> + 'g>;

/// [`Copier::knowing_the_parents`]'s question: of a record, a field of it by its number, and the name that is wanted behind that field.
pub type LooksThrough<'g> = Box<dyn Fn(RecordId, usize, &str) -> bool + 'g>;

/// A name that an `open` line gave a field of the value that it opened, and that is in force at the place where a term is shown
/// ([`Copier::knowing_the_opened`]). Or, with no `labels`, a variable or a definition of the `module _` blocks that is itself an operator and can
/// be used in operator form at the place; or a definition or a variable under the names that are lent for it ([`Copier::with_names_that_are_lent`]).
#[derive(Clone, Debug)]
pub struct Opened {
    pub name: Arc<str>,
    /// the head of the opened value; or the operator itself
    pub head: OpenedHead,
    /// the labels of the opened value's projections, in order, and then the field's; none for an operator of the blocks' own
    pub labels: Box<[Arc<str>]>,
    /// of a path that a host lends: the variable of the blocks that its first name means, counted as in `head`; none if it means no such variable
    pub through: Option<u32>,
    /// the name is an operator's, and can be used in operator form at the place
    pub operator: bool,
    /// the fixity that is in force for it at the place, if one is
    pub fixity: Option<crate::show::Fixity>,
    /// the field's own type has an implicit argument
    pub implicit: bool,
    /// a call that the name comes to may be printed by it
    pub names_calls: bool,
}

/// A name for an item at certain levels and leading arguments ([`Copier::knowing_what_lines_pass`]).
#[derive(Clone, Debug)]
pub struct Used {
    pub name: Arc<str>,
    pub levels: Vec<antt_terms::level::Level>,
    /// over the first `over` variables of the blocks that the place lies in
    pub terms: Vec<TmId>,
    pub over: u32,
    /// what `levels` and `terms` come from
    pub passes: crate::show::Passes,
    /// as [`Opened::operator`] and [`Opened::fixity`]
    pub operator: bool,
    pub fixity: Option<crate::show::Fixity>,
}

impl Used {
    fn as_an_operator(&self, may_be: bool) -> Opened {
        Opened {
            name: self.name.clone(),
            head: OpenedHead::Lent,
            labels: [].into(),
            through: None,
            operator: self.operator && may_be,
            fixity: self.fixity,
            implicit: false,
            names_calls: false,
        }
    }
}

pub type AsksForUsed<'g> = Box<dyn Fn(Referent) -> Vec<Used> + 'g>;

/// [`Copier::knowing_what_that_computes_to`]'s question.
pub type UsedComputed<'g> = Box<dyn Fn(&Used) -> Vec<Vec<TmId>> + 'g>;

/// The head of a value that an `open` line opened, or an operator of the blocks' own ([`Opened`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenedHead {
    /// a variable of the `module _` blocks that the place lies in, counted from the first of the outermost
    Variable(u32),
    /// a definition, at the blocks' own variables if it was declared under some of them
    Def(DefId),
    /// a constructor under a path that a host lends, which takes nothing of its blocks
    Con(ConRef),
    /// a variable whose name at the place is a path; or a name that a host's scope has taken, and under which nothing is written
    Lent,
}

/// What the variables of a term stand for where two terms are compared (`Walk::alike`).
#[derive(Clone, Copy)]
enum Under {
    /// the first so many variables in view at the place, which begin with those of the `module _` blocks
    First(usize),
    /// by their number in [`Walk::binders`]
    Binders(usize),
}

/// A term, and what its variables stand for.
type Closure = (TmId, Under);

/// The λs and `let`s that a body stands under.
struct Binders {
    /// what is put for each, the last first; nothing for a λ that η drops
    given: Vec<Option<Closure>>,
    /// of a definition's body: its level arguments, as the place has them
    levels: Option<Vec<antt_terms::level::Level>>,
    /// what lies outside them
    around: Under,
}

/// What an opened name comes to ([`Walk::comes_to`]).
struct ComesTo {
    head: Closure,
    /// the last first
    arguments: Vec<Closure>,
}

/// How many nodes [`Walk::alike`] compares, and how many steps [`Walk::reduced`] takes.
const ALIKE: u32 = 64;

/// How many projections [`Walk::alike`] may take for their values, for one node of the copy.
const REDUCED: u32 = 16;

/// [`Copier::knowing_the_opened`]'s question.
pub type OpenedNames<'g> = Box<dyn Fn() -> Vec<Opened> + 'g>;

/// [`Copier::unfolding_what_cannot_be_named`]'s question.
pub type StandsFor<'g> = Box<dyn Fn(TmId) -> Option<TmId> + 'g>;

/// [`Copier::copying_in_place_of`]'s question: a term, where it stands, and which of its nodes must stay the nodes that they are, with all beneath them: those
/// are known by their numbers ([`Copier::showing_as_written`]).
pub type InPlaceOf<'g> = Box<dyn Fn(TmId, Standing, &dyn Fn(TmId) -> bool) -> TmId + 'g>;

/// What [`Copier::keeping_a_count`] is given: see there.
pub struct Count<'g> {
    pub begins: Box<dyn Fn(Walked) + 'g>,
    pub again: Box<dyn Fn(&Term) -> bool + 'g>,
    pub binding: Binding<'g>,
    pub stands: Box<dyn Fn(&Term) -> bool + 'g>,
}

/// A definition at its level arguments.
pub type Instance = (DefId, Box<[antt_terms::level::Level]>);

/// [`Count::binding`]: shown a copy of a term, the definitions that it marks, and that term. The answer is the term beneath one `let` for each definition that is listed with it, the
/// outermost first. Each `let` has its definition's type, and the definition for its value.
pub type Binding<'g> = Box<dyn Fn(&Term, &[Instance], TmId) -> Option<(TmId, Vec<Instance>)> + 'g>;

/// What [`Count::begins`] is told of the walk that begins.
#[derive(Clone, Copy, Debug)]
pub struct Walked {
    /// How many level parameters have names in the copy. One past them is printed as a level metavariable.
    pub levels_named: usize,
    /// the copy that the first walk made of the same term was turned down ([`Count::again`])
    pub again: bool,
    /// the term stands beneath [`Count::binding`]'s `let`s
    pub with_lets: bool,
    /// the most bytes that a display of the copy is to hold, if the copier was told ([`Copier::with_output_cap`])
    pub cap: Option<usize>,
}

/// What [`Copier::reading_definitions`]'s question asks for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Part {
    DeclaredType,
    /// `None` of a definition that does not unfold everywhere
    Body,
}

/// [`Copier::reading_definitions`]'s question.
pub type Definitions<'g> = Box<dyn Fn(DefId, Part) -> Option<TmId> + 'g>;

/// [`Copier::seeing_through_seals`]'s question.
pub type BehindSeals<'g> = Box<dyn Fn(DefId) -> Option<TmId> + 'g>;

/// [`Copier::marking_what_cannot_be_written`]'s question.
pub type Unwritable<'g> = Box<dyn Fn(Referent, &str) -> bool + 'g>;

/// What one walk gives (`Copier::walk`).
type Walks = (Term, Noted, [bool; 4], Vec<Instance>);

type Noted = (Vec<(NodeId, Referent)>, ForATrial);

/// [`Copier::writing_paths_by`]'s question.
pub type OperatorForPaths<'g> = Box<dyn Fn() -> Option<DefId> + 'g>;

/// [`Copier::supposing_use_lines`]'s question.
pub type Supposed<'g> =
    Box<dyn Fn(Referent, &str, &str) -> Option<Option<crate::show::Fixity>> + 'g>;

/// [`Copier::supposing_use_lines`]'s second question.
pub type SupposedLevels<'g> = Box<dyn Fn(Referent, &str, AtLevels<'_>) -> Option<usize> + 'g>;

/// [`Copier::supposing_use_lines`]'s third question.
pub type SupposedApplied<'g> = Box<
    dyn Fn(Referent, &str, &Applying, AtLevels<'_>) -> Option<Option<crate::show::Fixity>> + 'g,
>;

/// The levels at which an item stands.
pub struct AtLevels<'a> {
    pub levels: &'a [antt_terms::level::Level],
    /// how one is written
    pub shown: &'a dyn Fn(&antt_terms::level::Level) -> Level,
    /// whether the item's levels are written wherever it stands, since no arguments can tell them all
    pub always_written: &'a dyn Fn() -> bool,
}

/// [`Copier::knowing_what_lies_out_of_reach`]'s question.
pub type OutOfReach<'g> = Box<dyn Fn(&str) -> Option<Spelling> + 'g>;

/// A stuck eliminator, read as the call of the function that it was compiled from, or constructors, read as a pattern's call ([`Copier::showing_calls`]): the function, its level
/// arguments and its arguments. Anyone can make one. Only the copier reads
/// one, and all that it makes of it are nodes of a [`Term`], which holds no handle into a session: so what is read as a call can be
/// displayed, and can be fed back to nothing. No term is built for the call. An argument is a part of the term that is being copied, or a term that whoever made the call has built for
/// the copier alone: one that was chosen ([`ShownArg::chosen`]), or a part that stood beneath binders, with its variables renumbered for the place (`Seen::shown_call` in `antt-elab`).
pub struct ShownCall {
    def: DefId,
    levels: Box<[antt_terms::level::Level]>,
    /// `None`: nothing tells this argument, because the function never uses it. Whatever stands there, the call is the same value. It is written `_`,
    /// unless whoever made the call has chosen something of the argument's type ([`ShownArg::chosen`]).
    args: Box<[Option<ShownArg>]>,
    /// which of `args` the function matches on: what the eliminator is stuck on
    matched: usize,
    /// it is shown only where a `use` line names the function at these arguments
    pub only_by_a_line: bool,
}

/// An argument of a [`ShownCall`]: `λ ȳ. body`. `body` is a term of the place where the call stands, or of a context that is deeper by `beneath` binders
/// of the term that is asked about. `bound` says which of those are `ȳ`, in order, counted from the outermost, each with a name to call it by if there is one.
/// `body` may mention no other of them. (Anyone can make one. Only the copier reads one. `antt-elab` hands every argument over as a term of the place, with `beneath` 0 and no `ȳ`, except where it
/// has too little stack left to renumber one.)
pub struct ShownArg {
    body: TmId,
    beneath: u32,
    bound: Box<[(u32, Option<Name>)]>,
    /// whether this argument was chosen from the context, and not read from the term ([`Self::chosen`])
    chosen: bool,
}

impl ShownArg {
    pub fn new(body: TmId, beneath: u32, bound: Vec<(u32, Option<Name>)>) -> ShownArg {
        ShownArg {
            body,
            beneath,
            bound: bound.into(),
            chosen: false,
        }
    }

    /// `body`, a term of the place where the call stands, for an argument that nothing tells. The function never uses it, so anything of its type
    /// gives the same value, and `body` was chosen among what has that type. It is no part of the term that is asked about.
    pub fn chosen(body: TmId) -> ShownArg {
        ShownArg {
            chosen: true,
            ..ShownArg::new(body, 0, Vec::new())
        }
    }
}

impl ShownCall {
    /// `matched`: which of `args` the function matches on.
    pub fn new(
        def: DefId,
        levels: Vec<antt_terms::level::Level>,
        args: Vec<Option<ShownArg>>,
        matched: usize,
    ) -> ShownCall {
        ShownCall {
            def,
            levels: levels.into(),
            args: args.into(),
            matched,
            only_by_a_line: false,
        }
    }

    /// Its arguments, as [`Walk::by_a_line`] takes them.
    fn told(&self) -> Vec<Option<(TmId, u32)>> {
        let told = |arg: &Option<ShownArg>| {
            let arg = arg.as_ref().filter(|arg| !arg.chosen)?;
            Some((arg.body, arg.beneath))
        };
        Vec::from_iter(self.args.iter().map(told))
    }
}

/// What may be a name in `text`, a piece of the surface language. Which words are names is not known, so each counts: a run of characters between white
/// space and the surface lexer's delimiters, `( ) { } ⦃ ⦄ . ; , @ "`, and `[ ]`. Each is given as the name that it spells ([`crate::atoms::canonical`]).
fn words_of(text: &str) -> impl Iterator<Item = std::borrow::Cow<'_, str>> {
    (text.split(|c: char| c.is_whitespace() || "(){}⦃⦄[].;,@\"".contains(c)))
        .filter(|word| !word.is_empty())
        .map(crate::atoms::canonical)
}

/// [`Copier::showing_as_written`]'s nodes, each with the text that it is shown as.
pub type Texts = Arc<[(TmId, Arc<str>)]>;

/// [`Copier::showing_calls`]'s question: of a term, and of where it stands.
pub type Calls<'g> = Box<dyn Fn(TmId, Standing) -> Option<ShownCall> + 'g>;

/// [`Copier::leaving_forms_blank`]'s question: of a constant, and whether a yes is written now.
pub type LeavesBlank<'g> = Box<dyn Fn(DefId, bool) -> bool + 'g>;

/// [`Copier::naming_local_functions`]'s question.
pub type LocalCalls<'g> = Box<dyn Fn(TmId, Standing) -> Option<(Local, Vec<TmId>)> + 'g>;

/// The name by which the text writes a function that is no item, and its telescope, as [`Variables::telescope`].
pub type Local = (Arc<str>, Option<Arc<[Position]>>);

/// Whether `t` applies an eliminator, bare or in a data type's `rec_below`, or projects from such an application, or begins with a `let` of such a term, be it under λs. `named_so`: whether a definition's name ends so.
pub fn eliminates(ts: &Terms, mut t: TmId, named_so: impl Fn(DefId, &str) -> bool) -> bool {
    let mut bound = false;
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, f) if bound => f,
            Tm::App(f, _) | Tm::Proj(f, _) => f,
            Tm::Let(_, _, f, _) if !std::mem::replace(&mut bound, true) => f,
            _ => break,
        };
    }
    match ts.get(t) {
        Tm::Def(d, _) => named_so(d, ".rec_below"),
        it => matches!(it, Tm::Elim(..)),
    }
}

/// Where a part of a term that is copied stands.
#[derive(Clone, Copy, Debug)]
pub struct Standing {
    /// how many variables the term that is copied stands over: its context
    pub context: usize,
    /// how many variables are in scope at the part: those, and then the binders of the term that the part stands beneath
    pub depth: usize,
}

/// How many definitions are unfolded in one copy ([`Copier::unfolding_what_cannot_be_named`]). What one stands for may name two more, so a
/// tower of them would double at each level, and an unfolding need not write anything that a cap on the output would count.
pub const UNFOLDINGS: u32 = 4_096;

/// What a caller knows of the variables of a term's scope, each by its level, beside their names. It goes with each call and not with
/// the copier: one copier prints terms of many contexts. A closure `|level: usize, name: &str| …` is one that
/// answers [`Variables::written`] and knows no record.
pub trait Variables {
    /// Is `name`, by which the variable is printed, the very name that the reader writes it by? Only such a name is the variable's in
    /// every text about the context, so only on its strength is an implicit argument left out. A name that
    /// the display made (for a variable that cannot be written, or primed away from another name) can be something else's in the
    /// next text. Whoever does not know answers no ([`NOTHING_WRITTEN`]): more is written. Whoever prints a goal's record answers yes
    /// also for the name of a line of that record which shows the variable's type: all its texts go by one assignment of names, and the
    /// line stands with them.
    fn written(&self, level: usize, name: &str) -> bool;

    /// What stands at the head of the variable's type, if that is a declared record or a definition; `None` if it is neither, or if the caller
    /// does not know. With that, the implicit arguments of a field that is projected from the variable are copied as implicit ones
    /// ([`Copier::knowing_implicits`]). Of a function the caller may tell the whole type ([`TypeHead::Whole`]).
    fn record(&self, _level: usize) -> Option<TypeHead> {
        None
    }

    /// Can no text at the place name the variable, by any name? Such a variable is left out of the arguments that a metavariable is shown with:
    /// antt reads `?0 k` as a blank if `k` is in scope, so the print can be pasted back. Whoever does not know
    /// answers no: more is written.
    fn cannot_be_written(&self, _level: usize) -> bool {
        false
    }

    /// Would the look-up of an omitted `⦃x⦄` of its type take the variable? Whoever does not know answers no.
    fn is_an_instance(&self, _level: usize) -> bool {
        false
    }

    /// Is it known that the look-up takes `it` for an omitted `⦃x⦄` of its type? Whoever does not know answers no.
    fn is_found_again(&self, _it: &Found) -> bool {
        false
    }

    /// May a face on the scope's variables change the type of something that the look-up can take? (Asked only of what is found again.)
    fn faces_bear_on_instances(&self) -> bool {
        false
    }

    /// Is `t` read under a face that it does not show, as a value of a goal's boundary is?
    fn stands_under_a_face(&self, _t: TmId) -> bool {
        false
    }

    /// The telescope by which the text reads a call of the variable, if it has an implicit position: what [`Copier::knowing_implicits`]'s question answers of an item. A
    /// function that is being defined has one: while antt reads a clause of `f`, `f` is a variable, and the text still calls it by its signature, `f {n = 0} p`. So has an earlier field in a record's declaration. `None` of any
    /// other variable, and from whoever does not know: every argument is then written in an explicit place.
    fn telescope(&self, _level: usize) -> Option<Arc<[Position]>> {
        None
    }

    /// The `let` that is defined as `part`, by its level: what a tuple pattern binds.
    fn let_of(&self, _part: &PartOf) -> Option<usize> {
        None
    }
}

/// A variable, by its level, and the labels by which a part of it is projected, the last first.
pub type PartOf = (u32, Vec<Arc<str>>);

/// `t`, a term over `depth` variables, as a part of one of them, if `counts` says yes of that one's level.
pub fn as_a_part(
    ts: &Terms,
    (t, depth): (TmId, usize),
    counts: impl Fn(usize) -> bool,
) -> Option<PartOf> {
    let step = |t: &TmId| match ts.get(*t) {
        Tm::Proj(of, _) => Some(of),
        _ => None,
    };
    let Tm::Var(i) = ts.get(std::iter::successors(step(&t), step).last()?) else {
        return None;
    };
    let level = (depth.checked_sub(1 + i.0 as usize)).filter(|level| counts(*level))?;
    let labels = std::iter::successors(Some(t), step).filter_map(|t| match ts.get(t) {
        Tm::Proj(_, f) => Some(ts.name_str(f)),
        _ => None,
    });
    Some((level as u32, labels.collect()))
}

impl<F: Fn(usize, &str) -> bool> Variables for F {
    fn written(&self, level: usize, name: &str) -> bool {
        self(level, name)
    }
}

/// A reference to [`Variables`], given with each copy.
pub type Written<'a> = &'a dyn Variables;

/// [`Written`], for whoever does not know.
pub const NOTHING_WRITTEN: Written<'static> = &|_: usize, _: &str| false;

/// Copies kernel terms out of the arena ([`Copier::term_under`]).
pub struct Copier<'g> {
    terms: &'g Terms,
    items: Items<'g>,
    /// the prelude's `Equiv`, for [`Copier::of`]'s copier: what a V type's equivalence is held against ([`Walk::equivalences`])
    equiv: Option<DefId>,
    names: Option<NameWriter>,
    level_names: Vec<Arc<str>>,
    /// [`Copier::with_level_bounds`]
    level_bounds: LevelBounds,
    /// whether `level_names` are texts to be written as they stand ([`Copier::with_written_levels`])
    levels_written: bool,
    /// [`Copier::naming_the_levels_past_those`]
    spare_levels: Option<fn(u32) -> String>,
    stack: StackBudget,
    cap: Option<usize>,
    /// [`Copier::for_texts_of_at_most`]
    longest_text: Option<usize>,
    /// [`Copier::with_no_plain_copy`]
    no_plain_copy: bool,
    /// [`Copier::showing_implicits`]
    shows_implicits: bool,
    /// [`Copier::leaving_forms_blank`]
    leaves_forms_blank: Option<LeavesBlank<'g>>,
    /// [`Copier::wrote_a_private_field`]
    private_field: Cell<bool>,
    home: Home,
    /// [`Copier::hidden_by`]
    hiders: Arc<[Arc<str>]>,
    /// [`Copier::inside_blocks`]
    silent: Option<Silent<'g>>,
    /// [`Copier::knowing_what_lines_pass`]
    used_by_lines: Option<AsksForUsed<'g>>,
    /// [`Copier::knowing_what_that_computes_to`]
    used_computed: Option<UsedComputed<'g>>,
    /// Whether the copy in hand has left a definition folded because a `use` line names it. `None`: it leaves none so, since a copy that did could not be pasted, and unfolding may drop what was in the way.
    kept_by_a_line: Cell<Option<bool>>,
    /// [`Copier::with_names_that_are_lent`]
    lends: bool,
    /// [`Copier::at_the_blocks_alone`]
    at_the_blocks_alone: Option<Box<dyn Fn() -> bool + 'g>>,
    /// [`Copier::folding_what_is_passed_on`]
    folds: Option<fn(&str) -> bool>,
    /// [`Copier::knowing_implicits`]
    telescopes: Option<Telescopes<'g>>,
    /// [`Copier::knowing_the_parents`]
    looks_through: Option<LooksThrough<'g>>,
    /// [`Copier::term_of_a_signature`]'s
    signature: Option<Arc<[Position]>>,
    /// [`Copier::term_read_by_a_signature`]'s positions and declared type
    read_by: Option<(Arc<[Position]>, TmId)>,
    /// [`Copier::holding`]
    held: Vec<Held>,
    /// [`Copier::of_one_type_with`]
    like: Option<TmId>,
    /// [`Copier::whose_hints_are_the_names_of_a_texts_binders`]
    hints_are_a_texts: bool,
    /// [`Copier::writing_what_the_text_hides`]
    what_the_text_hides_is_written: bool,
    /// [`Copier::for_the_text_of_a_data_declaration`]
    declared_here: Option<DeclaredHere<'g>>,
    /// [`Copier::naming`]
    also: Arc<[(DefId, Arc<str>)]>,
    /// [`Copier::numbering_the_metavariables`]
    metas: crate::print::MetaNumbers,
    /// [`Copier::showing_as_written`]
    as_written: Texts,
    /// [`Copier::knowing_the_opened`], and the answer once it was asked for
    opened: Option<(OpenedNames<'g>, std::cell::OnceCell<Vec<Opened>>)>,
    /// [`Copier::unfolding_what_cannot_be_named`]
    stands_for: Option<StandsFor<'g>>,
    /// [`Copier::copying_in_place_of`]
    in_place_of: Option<InPlaceOf<'g>>,
    count: Option<Count<'g>>,
    /// [`Copier::writing_out_the_cases_that_cannot_be_named`]
    cases_of: Option<StandsFor<'g>>,
    /// [`Copier::marking_what_cannot_be_written`]
    unwritable: Option<Unwritable<'g>>,
    /// [`Copier::knowing_what_lies_out_of_reach`]
    out_of_reach: Option<OutOfReach<'g>>,
    /// [`Copier::supposing_use_lines`]
    supposed: Option<(Supposed<'g>, SupposedLevels<'g>, SupposedApplied<'g>)>,
    own_names: Option<OwnNames<'g>>,
    gave_way: Option<GaveWay<'g>>,
    /// [`Copier::reading_definitions`]
    definitions: Option<Definitions<'g>>,
    /// [`Copier::seeing_through_seals`]
    behind_seals: Option<BehindSeals<'g>>,
    /// [`Copier::typing_a_lambda_by_its_place`]
    by_place: bool,
    /// [`Copier::writing_a_blank_for_a_level_that_is_read_blank_by_blank`]
    whole_levels_blank: bool,
    /// [`Copier::leaving_the_types_of_lets_to_antt`]
    types_of_lets_blank: bool,
    /// [`Copier::showing_calls`]
    calls: Option<Calls<'g>>,
    /// [`Copier::naming_local_functions`]
    local_calls: Option<LocalCalls<'g>>,
    /// [`Copier::writing_paths_by`]
    paths: Option<OperatorForPaths<'g>>,
    /// [`Copier::naming_what_only_a_call_mentions`]
    named_for_calls: Vec<usize>,
    /// [`Copier::knowing_what_a_pattern_reads_as_an_item`]
    items_named: Option<ItemsNamed<'g>>,
    /// [`Copier::knowing_the_parts_of_operators`]
    parts_named: Option<ItemsNamed<'g>>,
    /// [`Copier::knowing_what_hides_the_prelude`]
    hides_the_prelude: Option<ItemsNamed<'g>>,
    /// [`Copier::knowing_what_hides_a_library`]
    hides_a_library: Option<ItemsNamed<'g>>,
    /// [`Copier::knowing_what_is_no_value_before_a_dot`]
    no_value: Option<ItemsNamed<'g>>,
    /// [`Copier::knowing_what_begins_a_path`]
    begins_a_path: Option<ItemsNamed<'g>>,
    /// [`Copier::telling_what_it_writes`]
    writes: Option<&'g Cell<usize>>,
    /// [`Copier::asking`]
    reader: Option<&'g dyn Reader>,
    /// [`Copier::asking_of_instances`]
    of_instances: bool,
    unread: Cell<bool>,
    /// what the copy in hand, or the last one, writes
    in_braces: std::cell::RefCell<Writes>,
    /// [`Copier::writing_as`]
    braces_are_settled: bool,
    /// the copy in hand is one that `reader` has a say in
    notes_sites: Cell<bool>,
}

/// Adds to a count the nodes that are written into the arena while it lives. Of two that nest, the outer one counts.
pub struct NodesWritten<'g> {
    terms: &'g Terms,
    count: &'g Cell<usize>,
    began: [usize; 2],
}

impl<'g> NodesWritten<'g> {
    pub fn from_now(terms: &'g Terms, count: &'g Cell<usize>) -> NodesWritten<'g> {
        let began = [count.get(), terms.nodes_written()];
        NodesWritten {
            terms,
            count,
            began,
        }
    }
}

impl Drop for NodesWritten<'_> {
    fn drop(&mut self) {
        let [count, nodes] = self.began;
        (self.count).set(count + self.terms.nodes_written().saturating_sub(nodes));
    }
}

impl<'g> Copier<'g> {
    /// A copier over everything that `globals` has admitted. It cannot read the session's name writer from
    /// `globals`: to print as `Printer::of` does, pass the writer to [`Copier::writing_names`] and to
    /// [`crate::show::layout`]. The copy recurses as deep as the term and checks `stack`, the budget of the
    /// thread that copies (another thread's is a panic here: `StackBudget::check_thread`). When the stack
    /// runs out, the copy panics with `antt_terms::store::ResourceLimitExceeded`.
    pub fn of(globals: &'g Globals, stack: StackBudget) -> Copier<'g> {
        Copier {
            equiv: Some(globals.prelude().equiv),
            ..Copier::standing_on(globals.terms(), globals.items(), stack)
        }
    }

    /// A copier for the terms that a kernel refusal shows. `over` is `showing.of(&refusal)`, so that the sorts and constructors of
    /// a refused data declaration have their names. Otherwise as [`Copier::of`].
    pub fn of_a_refusal(over: Showing<'g>) -> Copier<'g> {
        Copier::standing_on(over.terms(), over.items(), over.stack())
    }

    fn standing_on(terms: &'g Terms, items: Items<'g>, stack: StackBudget) -> Copier<'g> {
        stack.check_thread();
        Copier {
            terms,
            items,
            equiv: None,
            names: None,
            level_names: Vec::new(),
            level_bounds: Arc::new([]),
            levels_written: false,
            spare_levels: None,
            stack,
            cap: None,
            longest_text: None,
            no_plain_copy: false,
            shows_implicits: false,
            leaves_forms_blank: None,
            private_field: false.into(),
            home: Home::default(),
            hiders: Arc::new([]),
            silent: None,
            used_by_lines: None,
            used_computed: None,
            kept_by_a_line: Cell::new(None),
            lends: false,
            at_the_blocks_alone: None,
            folds: None,
            telescopes: None,
            looks_through: None,
            signature: None,
            read_by: None,
            held: Vec::new(),
            like: None,
            hints_are_a_texts: false,
            what_the_text_hides_is_written: false,
            declared_here: None,
            also: Arc::new([]),
            metas: Default::default(),
            as_written: Arc::new([]),
            opened: None,
            stands_for: None,
            in_place_of: None,
            count: None,
            cases_of: None,
            unwritable: None,
            out_of_reach: None,
            supposed: None,
            own_names: None,
            gave_way: None,
            definitions: None,
            behind_seals: None,
            by_place: false,
            whole_levels_blank: false,
            types_of_lets_blank: false,
            calls: None,
            local_calls: None,
            paths: None,
            named_for_calls: Vec::new(),
            items_named: None,
            parts_named: None,
            hides_the_prelude: None,
            hides_a_library: None,
            no_value: None,
            begins_a_path: None,
            writes: None,
            reader: None,
            of_instances: false,
            unread: Cell::new(false),
            in_braces: Default::default(),
            braces_are_settled: false,
            notes_sites: Cell::new(false),
        }
    }

    /// Under [`Copier::asking`]: the terms to be copied are parts of the type that `other` copied last, and write the arguments in braces that it wrote.
    #[must_use]
    pub fn writing_as(mut self, other: &Copier<'_>) -> Copier<'g> {
        self.in_braces = other.in_braces.clone();
        (self.braces_are_settled, self.notes_sites) = (true, other.notes_sites.clone());
        self
    }

    /// Each term to be copied is a type. Its arguments in `⦃ ⦄` are left out, then those in braces, and those that `reader` doesn't find are put back. The rule's print stands if it is no longer and is
    /// read back too, or if no print is read back. The print that writes them all is the last to be tried.
    #[must_use]
    pub fn asking(mut self, reader: Option<&'g dyn Reader>) -> Copier<'g> {
        self.reader = reader;
        self
    }

    /// The same of the arguments in `⦃ ⦄` alone.
    #[must_use]
    pub fn asking_of_instances(mut self, reader: &'g dyn Reader) -> Copier<'g> {
        (self.reader, self.of_instances) = (Some(reader), true);
        self
    }

    /// Under it: a copy that writes an instance was not read back.
    pub fn left_one_unread(&self) -> bool {
        self.unread.get()
    }

    /// The nodes that a copy writes into the arena, as where it unfolds a name, are added to `count`.
    #[must_use]
    pub fn telling_what_it_writes(mut self, count: &'g Cell<usize>) -> Copier<'g> {
        self.writes = Some(count);
        self
    }

    /// `named` says of a bare name whether a pattern, where the terms are shown, reads it as an item: one of the module's own, one that a `use`
    /// line brings, or one of the prelude's. (A pattern looks at no variable in view, so the answer may be yes where in a term the name means a variable.) A case of an
    /// `elim` binds no variable by such a name: it would be read as a constructor. Without this call no eliminator is
    /// written as an `elim`.
    #[must_use]
    pub fn knowing_what_a_pattern_reads_as_an_item(mut self, named: ItemsNamed<'g>) -> Copier<'g> {
        self.items_named = Some(named);
        self
    }

    /// `named` says of a bare name whether, where the terms are shown, it is a part of the name of an operator that is in scope: `x` under `◌x◌`. No
    /// binder can be written so: the word would be read as the part. So no binder whose name the copier picks gets such a name, and an
    /// item that is written by such a word is marked ([`crate::show::Ref::a_part`]). And the prelude's `Path` is written
    /// `Prim.Path` where that word is such a part.
    #[must_use]
    pub fn knowing_the_parts_of_operators(mut self, named: ItemsNamed<'g>) -> Copier<'g> {
        self.parts_named = Some(named);
        self
    }

    /// `hides` says whether a bare name, where the terms are shown, means something other than the prelude's item: an item of the module's
    /// own, or one that a `use` or `open` line brings. A definition that unfolds to the same type and is called alike need not count
    /// ([`is_the_type_of_paths`]). antt writes a type of paths that the kernel holds unfolded as
    /// `Path A a b`, and as `Prim.Path A a b` where that word means something else; likewise `cap u`, and each item of the prelude, `Unit`. A word that the
    /// declaration binds somewhere is to count too. Without this call it writes those items whole, and for `Path` and `cap` looks only at variables, labels and `where`-bound functions, and at the parts of operators if it is told of those.
    #[must_use]
    pub fn knowing_what_hides_the_prelude(mut self, hides: ItemsNamed<'g>) -> Copier<'g> {
        self.hides_the_prelude = Some(hides);
        self
    }

    /// `hides` says whether a bare name, where the terms are shown, means something of the file's: an item of the module's own, one that a
    /// `use` or `open` line brings, or a name of the prelude's. It is asked of the first segment of each item's whole name, its library's.
    /// What is spelled like that hides it, so antt writes the whole name behind `package.` ([`Ref::rooted`]). Without this call it looks only at
    /// variables, labels and `where`-bound functions.
    #[must_use]
    pub fn knowing_what_hides_a_library(mut self, hides: ItemsNamed<'g>) -> Copier<'g> {
        self.hides_a_library = Some(hides);
        self
    }

    /// `no_value` says of the bare name of a definition whether, where the terms are shown, it is read otherwise before a dot: as a module's name, say. A projection from the
    /// definition is then written `(d).f`. Without this call that is so of every definition.
    #[must_use]
    pub fn knowing_what_is_no_value_before_a_dot(mut self, no_value: ItemsNamed<'g>) -> Copier<'g> {
        self.no_value = Some(no_value);
        self
    }

    /// `begins` says of a word whether a path can begin with it where no variable is called so. A projection from a variable of that name is then written
    /// `(x).f`, which is not read as a path, unless the text is known to write the variable so ([`Variables`]).
    #[must_use]
    pub fn knowing_what_begins_a_path(mut self, begins: ItemsNamed<'g>) -> Copier<'g> {
        self.begins_a_path = Some(begins);
        self
    }

    /// An application whose head is an eliminator is copied as the call that `calls` reads it as, if it reads it as one. The question is
    /// asked of the whole application. The answer must be convertible with the application where the text is shown.
    pub fn showing_calls(mut self, calls: Calls<'g>) -> Copier<'g> {
        self.calls = Some(calls);
        self
    }

    /// As [`Copier::showing_calls`], where that shows no call, for a function that is no item. Its arguments are terms of the place.
    #[must_use]
    pub fn naming_local_functions(mut self, calls: Option<LocalCalls<'g>>) -> Copier<'g> {
        self.local_calls = calls;
        self
    }

    /// `Path A a b` is written `a ≡ b` if the ends tell `A`. `operator` names the `≡`: a definition with the body and the level of the prelude's `Path`
    /// ([`is_the_type_of_paths`], [`takes_a_type_at_any_level`]) that the place can write. `None`: it is written `Path A a b`.
    #[must_use]
    pub fn writing_paths_by(mut self, operator: Option<OperatorForPaths<'g>>) -> Copier<'g> {
        self.paths = operator;
        self
    }

    /// A call that is shown can mention a variable that what it stands for does not mention: an argument that the function never uses. A binder of a function type or of a pair's type at one
    /// of `levels`, counted from the context's first variable, gets a name wherever calls are shown, though the term does not use it.
    #[must_use]
    pub fn naming_what_only_a_call_mentions(mut self, levels: Vec<usize>) -> Copier<'g> {
        self.named_for_calls = levels;
        self
    }

    /// Each node that `texts` lists is copied as the text beside it, a [`Node::Written`], and is not entered. The node is told by its handle, so the caller
    /// marks a place with a node that it has added for that place alone. The text must mean there what the node stands for.
    #[must_use]
    pub fn showing_as_written(mut self, texts: Texts) -> Copier<'g> {
        self.as_written = texts;
        self
    }

    /// The names of definitions that `globals` does not hold and a term may name all the same: the entries of a task's layer
    /// (such a reference is written by its name, like any other).
    #[must_use]
    pub fn naming(mut self, also: Arc<[(DefId, Arc<str>)]>) -> Copier<'g> {
        self.also = also;
        self
    }

    /// A metavariable is copied under the number that `metas` gives it. So a [`Node::Meta`] holds the number that is SHOWN, and whoever words something of a copy's
    /// metavariables says the same as the copy's text.
    #[must_use]
    pub fn numbering_the_metavariables(mut self, metas: crate::print::MetaNumbers) -> Copier<'g> {
        self.metas = metas;
        self
    }

    /// Write the level parameters' names through `write`. (Every other name is copied as it is, and
    /// [`crate::show::layout`] writes it.)
    #[must_use]
    pub fn writing_names(mut self, write: NameWriter) -> Copier<'g> {
        self.names = Some(write);
        self
    }

    /// Name level parameter `i` as `names[i]`. A parameter past the end of `names` is named `α` and its
    /// position, such as `α0`, unless [`Copier::naming_the_levels_past_those`] says how.
    #[must_use]
    pub fn with_level_names(mut self, names: Vec<Arc<str>>) -> Copier<'g> {
        self.level_names = names;
        self.levels_written = false;
        self
    }

    /// The reader takes each of these parameters for its join with its bound, so what lies under the bound is not written beside it.
    #[must_use]
    pub fn with_level_bounds(mut self, bounds: LevelBounds) -> Copier<'g> {
        self.level_bounds = bounds;
        self
    }

    /// Name a level parameter past the end of the names as `name` says, which is told how far past it stands: 0 for the first. It is for a term
    /// of a context that has level parameters with no names. The text is written as it stands.
    #[must_use]
    pub fn naming_the_levels_past_those(mut self, name: fn(u32) -> String) -> Copier<'g> {
        self.spare_levels = Some(name);
        self
    }

    /// [`Copier::with_level_names`] with texts that are written as they stand and not through the name writer
    /// (`Printer::with_written_levels`).
    #[must_use]
    pub fn with_written_levels(mut self, texts: Vec<Arc<str>>) -> Copier<'g> {
        self.level_names = texts;
        self.levels_written = true;
        self
    }

    /// Copy for a reader of the module `home`. The copy holds every item's name whole, and with it how the item is written where it
    /// stands ([`Ref::written`]): the module's own items as [`Home::short`] gives them, another module's in the best way that the header
    /// gives and nothing hides there, and whole where a variable or a label hides every shorter way.
    #[must_use]
    pub fn at_home(mut self, home: Home) -> Copier<'g> {
        self.home = home;
        self
    }

    /// After [`Copier::at_home`]: wherever this copier's terms are shown, each of `names` means something that is no
    /// variable of the term's context and no item of the module, such as a `where`-bound function. An item of the
    /// module that is so spelled is hidden throughout the term, and written whole (a constructor: behind its data type).
    #[must_use]
    pub fn hidden_by(mut self, names: Arc<[Arc<str>]>) -> Copier<'g> {
        self.hiders = names;
        self
    }

    /// The terms are shown at a place inside `module _` blocks. `silent` says of a definition, a data type, a record
    /// type or a path constructor how many of the blocks' level parameters, and how many of their variables, a use
    /// of its name stands applied to at that place without their being written: (0, 0) for an item that was declared
    /// under none of the blocks. Such an item applied to exactly those is copied as a [`Node::Sibling`]. Applied to
    /// anything else it is not what its name means there: the name counts as hidden once more ([`Ref::past`]). The
    /// blocks' variables are the first of a term's scope, from `taken[floor]` on (over a telescope: as far as
    /// [`Copier::term_over_a_telescope`]'s `leading` goes).
    #[must_use]
    pub fn inside_blocks(mut self, silent: Silent<'g>) -> Copier<'g> {
        self.silent = Some(silent);
        self
    }

    /// `used` gives the names that `use` lines have brought for an item at the place, the best first. An item that stands at what such a name passes is copied as a [`Node::Sibling`].
    #[must_use]
    pub fn knowing_what_lines_pass(mut self, used: AsksForUsed<'g>) -> Copier<'g> {
        self.used_by_lines = Some(used);
        self
    }

    /// The first of `lines` (`Walk::lines_that_may_name`) that passes `given` (`Walk::by_a_line`), as its terms are written, by `alike`, or else as they compute.
    fn the_line_that_passes(
        &self,
        ts: &Terms,
        lines: Vec<(Used, Option<u32>)>,
        given: &[Option<(TmId, u32)>],
        alike: &mut Alike<'_>,
    ) -> Option<Used> {
        let are_given = |terms: &[TmId], below: Option<u32>, alike: &mut Alike<'_>| {
            terms.iter().zip(given).all(|(passed, given)| {
                given.is_none_or(|(given, beneath)| {
                    below.is_some_and(|below| alike((*passed, below + beneath), given))
                })
            })
        };
        let as_written = |(used, below): &(Used, _)| are_given(&used.terms, *below, alike);
        let at = lines.iter().position(as_written).or_else(|| {
            let computed = self.used_computed.as_ref()?;
            let alike = &mut |passed, given| written_alike(ts, passed, given);
            lines.iter().position(|(used, below)| {
                below.is_some() && (computed(used).iter()).any(|it| are_given(it, *below, alike))
            })
        });
        Some(lines.into_iter().nth(at?)?.0)
    }

    /// `computed` gives other forms of [`Used::terms`], which convert with them at the place. The name stands for the item at those too.
    #[must_use]
    pub fn knowing_what_that_computes_to(mut self, computed: UsedComputed<'g>) -> Copier<'g> {
        self.used_computed = Some(computed);
        self
    }

    /// `folds` says of an item, by its whole name, whether what is passed on to it is shown as one mark, `f ‹g..› x`: three or more leading arguments, each a field of
    /// the one variable `g`, or such an item or constructor by itself or at arguments that are all so, or a tuple or record value of such. Asked of a variable's name, it says whether a field of a field counts too, at any depth. They take none of the display's room. The copy is a [`Node::Sibling`], which holds the whole
    /// application too. Its text does not read back.
    #[must_use]
    pub fn folding_what_is_passed_on(mut self, folds: Option<fn(&str) -> bool>) -> Copier<'g> {
        self.folds = folds;
        self
    }

    /// `telescopes` gives the telescope of a definition, a data type or a record type, the fields of a constructor, or (below) the
    /// telescope of a record's field, if it has an implicit position, and `None` for any other item. An argument at such a
    /// position is then copied as a [`Node::Implicit`]. It is marked as told by the arguments beside it ([`implicits_told`]) only if the telescope
    /// names an explicit position that determines it exactly, and this application has an argument there whose type antt
    /// synthesizes and its text fixes (a global, a variable of the scope under its written name ([`Written`]) or a binder whose type the
    /// text shows, applied or projected from or not; a universe; an ascription; a function of dimensions whose body is such a term, at
    /// a position that is declared to take one; a constructor's value whose fields so tell its type's parameters). An argument that holds a metavariable, a level's
    /// too, or at which a capped copy was cut short, is never so marked. The head of an application is noted if the arguments
    /// determine its level arguments ([`Walk::levels_told`]). The core text format prints the copy as it would
    /// without this call.
    ///
    /// It is asked about a field of a declared record too ([`Referent::Field`]: the telescope of its projection function `R.f`, which takes
    /// the record's parameters, then the record, then what the field's own type takes), for an application of `r.f`.
    /// The kernel's projection names no record, so that is asked only where the declared types tell which
    /// record `r` is of ([`Walk::type_of`]). It is asked, and the answer dropped, about each field that is passed through on the way
    /// to `r` too: what is printed hangs on that field's declared type, so a caller that lists what a text hangs on lists a read of
    /// the record's declaration at each such question.
    ///
    /// It is not asked about a variable. The telescope of a variable that has one goes with each copy ([`Variables::telescope`]), and is looked at only by a copier that this was
    /// called on.
    #[must_use]
    pub fn knowing_implicits(mut self, telescopes: Telescopes<'g>) -> Copier<'g> {
        self.telescopes = Some(telescopes);
        self
    }

    /// `through` says whether a declared record opens its field `m`, given by its number, for the reader. Where such a record has no field `f`, antt reads
    /// `r.f` as `r.m.f`. So the surface syntax leaves `.m` out before `.f` where the declared types tell that `r` is of such a record
    /// ([`Walk::type_of`]), the record has no field `f`, and the text fixes `r` ([`Walk::plain`]): what is read back is then the same term. The node stays in the copy, and the
    /// core text format writes it. A caller that lists what a text hangs on lists a read of the record's declaration at each question.
    #[must_use]
    pub fn knowing_the_parents(mut self, through: LooksThrough<'g>) -> Copier<'g> {
        self.looks_through = Some(through);
        self
    }

    /// `names` gives the names that `open` lines brought and that are in force at the place where the terms are shown. It is asked
    /// once. A projection of such a field from such a value is noted, and the surface syntax
    /// writes it by the name, unless a variable, a label or a `where`-bound function of that spelling hides the name there.
    /// A call that such a name comes to is copied as that projection ([`Walk::as_an_opened_field`]). A text that is cut there prints the projection. Whoever calls this answers for it that nothing else at the place is written by one of the names. The
    /// blocks' variables are where [`Copier::inside_blocks`] says.
    #[must_use]
    pub fn knowing_the_opened(mut self, names: OpenedNames<'g>) -> Copier<'g> {
        self.opened = Some((names, std::cell::OnceCell::new()));
        self
    }

    /// `so` says whether all at the place has the items of the blocks at their own parameters.
    #[must_use]
    pub fn at_the_blocks_alone(mut self, so: Box<dyn Fn() -> bool + 'g>) -> Copier<'g> {
        self.at_the_blocks_alone = Some(so);
        self
    }

    /// Among those names are some for a definition itself, with no labels and no operator: it is written so, unless the first of them is hidden.
    #[must_use]
    pub fn with_names_that_are_lent(mut self, lends: bool) -> Copier<'g> {
        self.lends = lends;
        self
    }

    /// `stands_for` is asked about each definition that a term mentions, bare or with all the arguments that it is applied to, and about each
    /// projection and each application at dimensions, likewise. It answers
    /// with a term of the same arena and the same context that is definitionally equal, if the reader cannot name the definition and
    /// it unfolds at the place: another module's private `abbrev`, a `where`-bound function or a sealed definition that unfolds there, unfolded and applied,
    /// or a definition that antt made of a case, `f.@3`. That term is copied in its
    /// place, in every syntax, and is asked about in its turn. Its text need not fix its type: where antt synthesizes one, a term
    /// that has none to give is not taken. `None`: the definition is written by its name. So is each one past the first
    /// [`UNFOLDINGS`] of a copy. Within one walk an answer is kept, and the question may come early: a `None` must stay one for that walk, and a
    /// `Some` must stay the same term.
    #[must_use]
    pub fn unfolding_what_cannot_be_named(mut self, stands_for: StandsFor<'g>) -> Copier<'g> {
        self.stands_for = Some(stands_for);
        self
    }

    /// `in_place_of` is asked of each term that is copied, whole, before anything is decided from it, and so of each term that
    /// [`Copier::unfolding_what_cannot_be_named`] or [`Copier::writing_out_the_cases_that_cannot_be_named`] has answered. It answers with a term of the same arena
    /// and the same context that is definitionally equal, and that term is copied.
    #[must_use]
    pub fn copying_in_place_of(mut self, in_place_of: InPlaceOf<'g>) -> Copier<'g> {
        self.in_place_of = Some(in_place_of);
        self
    }

    /// For questions that keep a count for one printed term, as one copier may copy many. `count.begins` is called before each walk over a term. After the
    /// first walk `count.again` is shown the copy. If it says yes, the copy is dropped, and the term is walked once more, with [`Walked::again`] set: so the
    /// questions can answer all or nothing, by what the whole came to. If `count.binding` then binds what the copy in hand marks, its term is walked too, as that copy's was, with each use of a bound definition
    /// written as the `let`'s variable, and that copy is taken if `count.stands` says so (in the first copy's place, only if it writes no private field). The plain copy beside a copy that shows calls ([`Term::plain`]) is made as the first or the
    /// second walk was, never with the `let`s, so it can hold marks that the copy does not.
    #[must_use]
    pub fn keeping_a_count(mut self, count: Count<'g>) -> Copier<'g> {
        self.count = Some(count);
        self
    }

    /// `cases_of` is asked about each application of an eliminator that no call is shown for ([`Copier::showing_calls`]). It answers with a term
    /// of the same arena and the same context that is definitionally equal: the application with its motive and cases written out, where
    /// they were references to definitions that antt made of them, `f.3 A`, names that no text can write. That term is copied in its place,
    /// in every syntax. `None`: it has no such reference. It counts among the [`UNFOLDINGS`] of a copy.
    #[must_use]
    pub fn writing_out_the_cases_that_cannot_be_named(
        mut self,
        cases_of: StandsFor<'g>,
    ) -> Copier<'g> {
        self.cases_of = Some(cases_of);
        self
    }

    /// `unwritable` is asked about each definition, data type, record and constructor that a term mentions, with the item's whole name (not
    /// about the data type that a raw eliminator names; about a field only beneath [`Count::binding`]'s `let`s). It says whether the item is private to another module, or a `where` block binds it, so that no text
    /// can name it where the copy is shown. The copy says so of each use of such an item ([`Ref::private`]), and the layout writes a mark.
    /// Without this call the item is written by its whole name, which is refused when it is read.
    #[must_use]
    pub fn marking_what_cannot_be_written(mut self, unwritable: Unwritable<'g>) -> Copier<'g> {
        self.unwritable = Some(unwritable);
        self
    }

    /// `supposed` is asked about an item of another module that would be written by a whole path, with its whole name and that path. `Some`: the copy is to be read as if a `use`
    /// line brought the item from there, so it is written by its last name ([`Spelling::Used`]), with this fixity. The plain reading ([`Term::plain`]) keeps the path.
    /// `levels` is then asked how many of the item's levels that line passes. `None`: it passes others, so the path stays. `applied` is asked as `supposed` is, of an item that is out of
    /// reach but for a line that gives a module these levels.
    #[must_use]
    pub fn supposing_use_lines(
        mut self,
        supposed: Supposed<'g>,
        levels: SupposedLevels<'g>,
        applied: SupposedApplied<'g>,
    ) -> Copier<'g> {
        self.supposed = Some((supposed, levels, applied));
        self
    }

    /// `out_of_reach` is asked about an item that would be written by its whole name, or down from a qualifier for a module above its own,
    /// with its whole name. `None`: it is written so.
    /// Else no path leads from where the copy is shown to the item's module: its library is none that the reader's library declares, say. The answer
    /// is how the item is written instead: through a module that passes it on ([`Spelling::Through`]), or as a mark ([`Spelling::OutOfReach`]). It
    /// counts only for an item that was declared under a name ([`Copier::knowing_where_own_names_begin`]).
    /// Without this call such an item is written by its whole name, which is refused when it is read.
    #[must_use]
    pub fn knowing_what_lies_out_of_reach(mut self, out_of_reach: OutOfReach<'g>) -> Copier<'g> {
        self.out_of_reach = Some(out_of_reach);
        self
    }

    /// `own_names` is asked about each definition, data type, record and constructor that a term mentions, with the item's whole name. It says at
    /// which byte of that the name begins under which the item was declared, so that what stands before it is its module's name; `None` for an
    /// item that was declared under no name, which antt made. With it an item is written behind the qualifier of a module ABOVE its own too,
    /// `Q.S.x` ([`Home::ways_to`]). Without this call no such way is taken.
    #[must_use]
    pub fn knowing_where_own_names_begin(mut self, own_names: OwnNames<'g>) -> Copier<'g> {
        self.own_names = Some(own_names);
        self
    }

    /// `gave_way` is asked about each definition that a term mentions. It answers for one that was derived for a data type which has a constructor of the same name: with the
    /// name that a text writes behind the type, `below'` for `N.below`.
    #[must_use]
    pub fn knowing_what_gave_way(mut self, gave_way: GaveWay<'g>) -> Copier<'g> {
        self.gave_way = Some(gave_way);
        self
    }

    /// `definitions` answers with a definition's declared type, or with its body. With it, the text of a definition's call tells which
    /// declared record the call is a value of, so the implicit arguments of a field that is projected from it are written as such:
    /// `𝓣.comp {X = A} {Y = B} {Z = C} f g` ([`Walk::type_of`]). And a type tells its record through a
    /// shorthand: `LargeCategory C = Category C`. The copier could read both for itself. It asks, so that whoever saves what is printed
    /// hears of each look.
    #[must_use]
    pub fn reading_definitions(mut self, definitions: Definitions<'g>) -> Copier<'g> {
        self.definitions = Some(definitions);
        self
    }

    /// `behind` answers with what an abstract definition equals where it is unfolded. For a text in which everything is unfolded, a normal form: there a type
    /// is followed to its head through such a definition too ([`Walk::shape`]). Nothing else goes by the answer.
    #[must_use]
    pub fn seeing_through_seals(mut self, behind: BehindSeals<'g>) -> Copier<'g> {
        self.behind_seals = Some(behind);
        self
    }

    /// In the copies, a λ's binder counts as one that shows its type where the λ stands in a place whose type the text fixes
    /// ([`Walk::fixed`]). For a text that is read on its own: a goal, a line of its context. Not for a text that a
    /// reader holds against another one, the two sides of a refusal, or a term that was looked for and the term in which it was not
    /// found. A λ that is one of those texts writes what its variable does not tell, `λ x. S {A = ℕ} x x`. The same λ inside the other
    /// text would leave it out, `K (λ x. S x x)`, and the reader could not see where the two differ.
    #[must_use]
    pub fn typing_a_lambda_by_its_place(mut self) -> Copier<'g> {
        self.by_place = true;
        self
    }

    /// In the copies, a level that antt would read blank by blank is written `_`. A level metavariable is written `?ℓ3`, and
    /// that is read as a blank. A level that holds one beside other summands, `κ ⊔ ?ℓ3`, is read as ONE blank with a condition, which whatever the
    /// level is compared with decides. Not so where some parameter's offset is below every blank's, `κ ⊔ (?ℓ3 + 1)`: that is read blank by
    /// blank, and stays open wherever several levels fit the blank. `_` for the whole level is read as one blank,
    /// which the comparison decides. The bound that the level shows is lost, so this is for texts that are pasted back (a goal, a line of its
    /// context) and not for a message, whose legend explains `?ℓ3` by that name. Such copies also leave out what a blank is applied to if that could not be read
    /// ([`Walk::is_left_out_of_a_blanks_arguments`]).
    #[must_use]
    pub fn writing_a_blank_for_a_level_that_is_read_blank_by_blank(mut self) -> Copier<'g> {
        self.whole_levels_blank = true;
        self.leaving_the_types_of_lets_to_antt()
    }

    /// A `let` whose type is `antt_terms::quote::LEFT_OUT` is written `let x : _ = …`. It is left out, as a blank's `let` is, if the text does not show its variable.
    #[must_use]
    pub fn leaving_the_types_of_lets_to_antt(mut self) -> Copier<'g> {
        self.types_of_lets_blank = true;
        self
    }

    /// Whether [`Copier::inside_blocks`] was called: the copies may then differ from what the plain printer prints.
    pub fn is_inside_blocks(&self) -> bool {
        self.silent.is_some()
    }

    /// The names in `t` that cannot be renamed, each once, as they are written: what
    /// `Printer::collect_fixed_names` lists, with the module's own items short. A short name that is written with a dot
    /// (`Bool.no_confusion`, `Low.not`) is read back through its first segment, an item of the module or a qualifier of its header, which is
    /// listed too where a module is set. The first segment of a whole name (`mid.Second.B`) is a library's, and is not listed: under a variable that
    /// is spelled like the library the name is written behind `package.` ([`Ref::rooted`]). A binder of `t` keeps off all that
    /// is listed. Whoever names the variables of `t`'s context may let one that the reader wrote keep such a
    /// short spelling: it hides the item, which is then written in the next way that is free, or whole ([`Ref::written`]), or, a
    /// constructor, behind its data type.
    pub fn collect_fixed_names(&self, t: TmId, out: &mut Names) {
        let mut labels = Names::default();
        self.fixed_names_but(t, out, &mut labels, &|_| false);
        (0..labels.len()).for_each(|i| out.push_new(labels[i].clone()));
    }

    /// [`Copier::collect_fixed_names`] with the labels of record types listed apart. NO VARIABLE OF `t`'s CONTEXT GIVES WAY TO A LABEL: it has
    /// its name already, in the reader's text and in what else is shown beside `t`. A label is met late, and cannot be written in another way. So it is pushed
    /// where it binds, as a binder is. If it hides a variable there, the field's binder is written apart from it, `x as x' : A`; in core text the variable is
    /// written as a hidden one is, `x@1`. Whoever names the context reserves the labels
    /// AFTER it: the binders of `t` itself keep off them, so that none of those is hidden for nothing.
    pub fn collect_fixed_names_and_labels(&self, t: TmId, out: &mut Names, labels: &mut Names) {
        self.fixed_names_but(t, out, labels, &|_| false);
    }

    /// [`Copier::collect_fixed_names_and_labels`], less each short spelling of an own item of which `held` says that a variable in view where
    /// `t` is read holds it.
    fn fixed_names_but(
        &self,
        t: TmId,
        out: &mut Names,
        labels: &mut Names,
        held: &dyn Fn(&str) -> bool,
    ) {
        let printer = Printer::new(self.terms, self.items, self.stack);
        if self.home.prefix.is_empty() {
            return printer.collect_fixed_names_and_labels(t, true, out, labels);
        }
        let mut whole = Names::default();
        printer.collect_fixed_names_and_labels(t, false, &mut whole, labels);
        for i in 0..whole.len() {
            let short = self.home.written(&whole[i]);
            if *short == *whole[i] {
                out.push_new(whole[i].clone());
                continue;
            }
            let head = short.split_once('.').map(|(head, _)| head);
            for name in [Some(short), head].into_iter().flatten() {
                if !held(name) {
                    out.push_new(name.into());
                }
            }
        }
    }

    /// Copy `t` in a scope whose variables, outermost first, have the given name hints (`Printer::term`). A hint
    /// that is the short spelling of an own item is the variable's to keep, and the item is written whole: the hints
    /// are either names that were decided already, or all that is known of the variables.
    pub fn term(&self, scope: &[Name], t: TmId) -> Term {
        self.over(scope, ByLevel::default(), &[], 0, u32::MAX, t)
    }

    /// [`Copier::term`] for a scope whose names a display has decided. By level ([`Variables`]): `written`, whether that name is the one
    /// that the reader writes the variable by, and `records`, what stands at the head of the variable's type. A level
    /// past the end of either counts as not, or as none.
    pub fn term_of_a_context(
        &self,
        scope: &[Name],
        written: &[bool],
        records: &[Option<TypeHead>],
        t: TmId,
    ) -> Term {
        let known = ByLevel {
            written,
            records,
            ..ByLevel::default()
        };
        self.term_of_a_context_leaving_out(scope, known, t)
    }

    /// [`Copier::term_of_a_context`] for a caller that knows more of the variables than those two lists say: `known`.
    pub fn term_of_a_context_leaving_out(
        &self,
        scope: &[Name],
        known: ByLevel<'_>,
        t: TmId,
    ) -> Term {
        self.over(scope, known, &[], 0, u32::MAX, t)
    }

    /// [`Copier::term_of_a_context_leaving_out`] for `t`, a term over the first `depth` variables of `scope`, shown to a reader of the whole scope: a value that a goal's
    /// context keeps. Each later variable whose `written` flag is set hides whatever else is so spelled, as [`Copier::term_under`]'s `hidden` does. `depth` is at most
    /// `scope.len()`; at that depth no variable is later.
    pub fn term_of_an_earlier_line(
        &self,
        scope: &[Name],
        depth: usize,
        known: ByLevel<'_>,
        t: TmId,
    ) -> Term {
        let later: Vec<Arc<str>> = (depth..scope.len())
            .filter(|&l| known.written.get(l).copied().unwrap_or(false))
            .map(|l| self.terms.name_str(scope[l]))
            .collect();
        self.over(
            &scope[..depth],
            known.of_the_first(depth),
            &later,
            0,
            u32::MAX,
            t,
        )
    }

    /// [`Copier::term`] of `t`, the closed declared type of an item whose telescope is `positions` ([`Telescopes`]' answer for that item). The Π at each
    /// implicit position is copied as a [`Node::ImplicitPi`], so that the surface syntax shows the signature's braces, `(n : ℕ) → {m : ℕ} → …`, and the
    /// reader sees how the item is called. Position k is the k-th Π on the way down the codomains from `t` itself: so `t` is the type as declared (of a
    /// sealed constant the `A` of its `A [ψ ↦ u]`). A Π in a binder's own type, or under anything else, is none of them: the surface language has
    /// an implicit binder in a declared type's telescope alone (docs/elaborator/s4-bidirectional-rules.md §4.11). So this is for a signature, and
    /// not for a type that is shown as a term. It uses the copier up, since no other way into a copy collects the binders' names beforehand.
    pub fn term_of_a_signature(mut self, positions: Arc<[Position]>, t: TmId) -> Term {
        self.signature = Some(positions);
        self.term(&[], t)
    }

    /// [`Copier::term`] of `t`, a closed term that is to be read as the body of an item with the telescope `positions` (empty if none is implicit)
    /// and the closed declared type `declared`, both as [`Copier::term_of_a_signature`]'s. antt reads such a body by the telescope
    /// (docs/elaborator/s4-bidirectional-rules.md §4.11, "implicit λ-insertion"): at an implicit position it binds a variable itself unless the text has
    /// `{x}` or `{x = y}` there, and a plain binder is the next explicit position's. So a λ of `t` at an implicit position is noted
    /// ([`Term::implicit_position`]), and the surface syntax writes `λ {A} x {B = B'} y. x`. Where the λs of `t` end at an implicit position, it
    /// is η-expanded there: `λ n {A}. (elim n as P [ … ]) A`, and a system is expanded in each face: `λ {A}. [ φ ↦ f A | … ]`.
    ///
    /// antt reads the value of a record's field by the field's telescope in the same way, so the same is done in a record literal, given
    /// [`Copier::knowing_implicits`]. Which record it is of is read off the declared types, as [`known`] follows them beside the term. It uses the copier up.
    pub fn term_read_by_a_signature(
        mut self,
        positions: Arc<[Position]>,
        declared: TmId,
        t: TmId,
    ) -> Term {
        self.read_by = Some((positions, declared));
        self.term(&[], t)
    }

    /// Each of `held` is a term that this copier is asked to copy, with the type that antt holds it against where its text is read: a value that a goal's context keeps, beside
    /// its line's type, a face's value, beside the goal, or a proof that a note shows. By that type the walk finds the record of a literal and the types of a λ's variables, as under [`Copier::term_read_by_a_signature`], but it is read
    /// by no telescope.
    #[must_use]
    pub fn holding(mut self, held: Vec<Held>) -> Copier<'g> {
        self.held = held;
        self
    }

    /// A record literal that this copier is asked to copy has the type of `like`, a term of the same scope. The walk finds its record by that, as far as the declared types tell.
    #[must_use]
    pub fn of_one_type_with(mut self, like: TmId) -> Copier<'g> {
        self.like = Some(like);
        self
    }

    /// The hints of a scope ([`Copier::term`]) are the names of a text's own binders, the outermost first: a declaration's parameters, then a constructor's fields. In a text a name
    /// means its nearest binder. So of two variables with one hint the inner one keeps it, which is how the text there writes it, and the outer one, which no text there can
    /// write, is primed. (Else the outer one keeps it: of binders that nobody wrote, `i` and then `i'` is what a reader expects.) An application's implicit
    /// argument that would write the outer one is left out, in a full print too: `U x` for `U {n = n'} x`. Written, it is refused; left out, antt fills in what
    /// the text forces, or says that it cannot. What that costs: two terms that differ in such arguments alone read alike ([`Copier::writing_what_the_text_hides`]).
    /// Not left out: an implicit field of a constructor of the declaration's own ([`Copier::for_the_text_of_a_data_declaration`]).
    #[must_use]
    pub fn whose_hints_are_the_names_of_a_texts_binders(mut self) -> Copier<'g> {
        self.hints_are_a_texts = true;
        self
    }

    /// Under [`Copier::whose_hints_are_the_names_of_a_texts_binders`], an implicit argument that no text can write is written all the same. For two terms of one refusal that
    /// would each lose one: that may be all that they differ in, and a reader is better served by `{k = n'}` against `{k = m'}`, which do not paste, than by one text twice.
    #[must_use]
    pub fn writing_what_the_text_hides(mut self) -> Copier<'g> {
        self.what_the_text_hides_is_written = true;
        self
    }

    /// What is copied is shown for the text of a data declaration: `declared_here` says whether a data type is that declaration's own. In that text a composition
    /// at the declaration's own type can stand in a face of a path constructor's boundary alone, and is marked so
    /// ([`crate::show::Term::stands_in_a_face`]). And a constructor of the declaration's own stands in a face alone, which wants its implicit fields given: they are always written.
    #[must_use]
    pub fn for_the_text_of_a_data_declaration(
        mut self,
        declared_here: DeclaredHere<'g>,
    ) -> Copier<'g> {
        self.declared_here = Some(declared_here);
        self
    }

    /// [`Copier::term`] where the scope is a metavariable's telescope. `scope` holds the telescope's first entries, and
    /// the first `context` Π binders of `t` stand for those after them: each keeps its hint as a variable of `scope`
    /// does. A telescope may have lost variables of the context: its first `leading` entries are the context's first
    /// variables, and of the others nothing is known ([`Copier::inside_blocks`]). For a scope that is the context
    /// itself: no Π binder, and a `leading` past every variable. `known`: what the caller knows of the variables of `scope`. `beside`: the names that the text writes, where
    /// the term is shown, for what the telescope leaves out, a `let` above all. Each hides whatever else is so spelled, as [`Copier::term_under`]'s `hidden` does.
    pub fn term_over_a_telescope(
        &self,
        scope: &[Name],
        known: ByLevel<'_>,
        beside: &[Arc<str>],
        context: u32,
        leading: u32,
        t: TmId,
    ) -> Term {
        self.over(scope, known, beside, context, leading, t)
    }

    /// The names that [`Copier::over`] gives the variables of `scope` and of the telescope's first `context` binders in a copy of `t`: all the names taken, from where in them
    /// the variables' names stand, the variables' hints, and the labels that are to be reserved after them.
    fn names_over(
        &self,
        (scope, written): (&[Name], &[bool]),
        later: &[Arc<str>],
        context: u32,
        t: TmId,
    ) -> (Names, usize, Vec<Arc<str>>, Names) {
        let ts = self.terms;
        let mut taken = Names::of_levels(&self.level_names);
        let mut keep: Vec<Arc<str>> = scope.iter().map(|&x| ts.name_str(x)).collect();
        let mut under = t;
        for _ in 0..context {
            let Tm::Pi(x, _, codomain) = ts.get(under) else {
                break;
            };
            keep.push(ts.name_str(x));
            under = codomain;
        }
        let mut labels = Names::default();
        self.fixed_names_but(t, &mut taken, &mut labels, &|name| {
            keep.iter().chain(later).any(|h| &**h == name)
        });
        // (A signature's implicit binders keep their names, as labels do: so no other binder takes one, and a variable that one of them hides
        // is seen to be hidden. [`Walk::reference`] counts on each such name being taken once before it is bound.)
        for position in self.signature.iter().flat_map(|positions| positions.iter()) {
            if let Position::Implicit { name, .. } = position
                && taken.count_of(&name.name) == 0
            {
                taken.push(name.name.clone());
            }
        }
        let floor = taken.len();
        match self.hints_are_a_texts {
            false => {
                for (k, hint) in keep[..scope.len()].iter().enumerate() {
                    let kept = written.get(k) == Some(&true)
                        && taken.held_by_a_level_alone(self.level_names.len(), hint);
                    let fresh = (!kept).then(|| taken.fresh(hint.clone()));
                    taken.push(fresh.unwrap_or_else(|| hint.clone()));
                }
            }
            // ([`Copier::whose_hints_are_the_names_of_a_texts_binders`]: the names are decided from the innermost outward. First those of the binders that the text names and no
            // nearer binder hides: each is written by its own name, so a parameter `n'` keeps it beside two fields `n`. Then those that a nearer binder hides. Last those that the
            // text leaves unnamed, `ℕ → …`, which hide nothing, and take what is left.)
            true => {
                let hints = &keep[..scope.len()];
                let mut decided: Vec<Option<Arc<str>>> = vec![None; hints.len()];
                let hidden = hidden_by_a_nearer_binder(hints);
                // (which turn a binder takes its name in)
                let turn =
                    |k: usize| match (Names::base_of(hints[k].clone()) == hints[k], hidden[k]) {
                        (true, false) => 0,
                        (true, true) => 1,
                        (false, _) => 2,
                    };
                for now in 0..3 {
                    for (k, hint) in hints.iter().enumerate().rev() {
                        if turn(k) == now {
                            let fresh = taken.fresh(hint.clone());
                            taken.reserve_quiet(&fresh);
                            decided[k] = Some(fresh);
                        }
                    }
                }
                let decided: Vec<Arc<str>> = decided.into_iter().flatten().collect();
                decided.iter().for_each(|name| taken.unreserve_quiet(name));
                decided.into_iter().for_each(|name| taken.push(name));
            }
        }
        (taken, floor, keep, labels)
    }

    /// Under [`Copier::whose_hints_are_the_names_of_a_texts_binders`]: the variables of `scope` that the text names and that a nearer binder of the same name hides where a copy
    /// of `t` is shown, the outermost first, each by the name that the copy shows it by and by its binder's own. (A binder that the text leaves unnamed is not among them: no
    /// term that comes of the text mentions it.)
    pub fn hidden_in_the_text(&self, scope: &[Name], t: TmId) -> Vec<(Arc<str>, Arc<str>)> {
        let (taken, floor, keep, _) = self.names_over((scope, &[]), &[], 0, t);
        let hidden = hidden_by_a_nearer_binder(&keep[..scope.len()]);
        (0..scope.len())
            .filter(|k| hidden[*k] && &*keep[*k] != "_")
            .map(|k| (taken[floor + k].clone(), keep[k].clone()))
            .collect()
    }

    fn over(
        &self,
        scope: &[Name],
        known: ByLevel<'_>,
        later: &[Arc<str>],
        context: u32,
        leading: u32,
        t: TmId,
    ) -> Term {
        let (mut taken, floor, keep, labels) =
            self.names_over((scope, known.written), later, context, t);
        // (where the hints are a text's names, the text has no name for a variable that is shown by another name than its hint)
        let hidden_in_the_text: Vec<bool>;
        let known = match self.hints_are_a_texts {
            true => {
                let hidden = (0..scope.len()).map(|k| taken[floor + k] != keep[k]);
                hidden_in_the_text = hidden.collect();
                ByLevel {
                    unwritable: &hidden_in_the_text,
                    ..known
                }
            }
            false => known,
        };
        // (after the context's variables, which give way to none: [`Copier::collect_fixed_names_and_labels`])
        (0..labels.len()).for_each(|i| taken.reserve_quiet(&labels[i]));
        // (a binder of the telescope that nothing mentions is written without its name, and hides all the same)
        let telescope = ((keep.len() - scope.len()) as u32, leading as usize);
        let as_decided = AsDecided { keep: &keep, known };
        // (hidden throughout the term: the telescope's binders, and the variables that were bound after `scope`)
        let hidden: Vec<Arc<str>> = keep[scope.len()..].iter().chain(later).cloned().collect();
        let scope: (&[Arc<str>], Written<'_>) = (&hidden, &as_decided);
        (self.copy(&mut taken, floor, scope, telescope, t, None)).0
    }

    /// The term is for a display of at most `bytes` bytes: [`crate::show::layout`] cuts its text there, and the
    /// copy stops once it holds more than that text shows. A front end whose spelling is shorter can come to
    /// a [`Node::Cut`] before its own text is as long. The implicit arguments that [`crate::show::Syntax::Surface`] leaves out are not counted in that, and have a room
    /// of their own among them ([`LEFT_OUT_ROOM`]): past it, one is not copied ([`Node::Uncopied`]).
    #[must_use]
    pub fn with_output_cap(mut self, bytes: usize) -> Copier<'g> {
        self.cap = Some(bytes);
        self
    }

    /// Whoever shows this copier's terms shows no text of more than `bytes` bytes, in any of their displays. So a native literal that is longer than that is not
    /// written out: [`crate::print::literal`]. It serves a copy that has no cap of its own, whose text is cut later. Of this bound and the copy's cap
    /// ([`Copier::with_output_cap`]) the lesser counts.
    #[must_use]
    pub fn for_texts_of_at_most(mut self, bytes: usize) -> Copier<'g> {
        self.longest_text = Some(bytes);
        self
    }

    /// Nobody will ask a copy for [`Term::plain`] or [`Term::shows_a_call_that_was_read`], so the walk for that is spared.
    #[must_use]
    pub fn with_no_plain_copy(mut self) -> Copier<'g> {
        self.no_plain_copy = true;
        self
    }

    /// With `yes`, the copies write their implicit arguments, their level arguments and the types of their paths.
    #[must_use]
    pub fn showing_implicits(mut self, yes: bool) -> Copier<'g> {
        self.shows_implicits = yes;
        self
    }

    /// `asked` says of the constant of an `unfold … in`, which no text can name, whether it is written `_` with its arguments, where its place gives it a type.
    #[must_use]
    pub fn leaving_forms_blank(mut self, asked: Option<LeavesBlank<'g>>) -> Copier<'g> {
        self.leaves_forms_blank = asked;
        self
    }

    /// Whether the last copy has a field that no text can write where it is shown, as far as the declared types tell.
    pub fn wrote_a_private_field(&self) -> bool {
        self.private_field.get()
    }

    /// Copy `t`, whose variables are named by `taken[floor..]`, outermost first. Before calling, add the names
    /// in `t` that cannot be renamed ([`Copier::collect_fixed_names`]). `taken` is left as it was. `hidden`: as
    /// [`Copier::hidden_by`]'s names, for this term alone: variables that are in scope where the term is shown and
    /// that `taken` does not show. For instance, those of a goal's context that were bound after a value kept in it.
    /// `written`: [`Written`].
    pub fn term_under(
        &self,
        taken: &mut Names,
        floor: usize,
        hidden: &[Arc<str>],
        written: Written<'_>,
        t: TmId,
    ) -> Term {
        let scope = (hidden, written);
        self.copy(taken, floor, scope, (0, usize::MAX), t, None).0
    }

    /// [`Copier::term_under`], and what each variable, definition, constructor, data type, record type and
    /// eliminator of the copy refers to, by node, in the order in which the nodes were made.
    pub fn term_under_with_referents(
        &self,
        taken: &mut Names,
        floor: usize,
        hidden: &[Arc<str>],
        written: Written<'_>,
        t: TmId,
    ) -> (Term, Vec<(NodeId, Referent)>) {
        let (scope, referents) = ((hidden, written), Some(Vec::new()));
        self.copy(taken, floor, scope, (0, usize::MAX), t, referents)
    }

    /// The copy of `t`, by what [`Copier::asking`] settles.
    fn copy(
        &self,
        taken: &mut Names,
        floor: usize,
        scope: (&[Arc<str>], Written<'_>),
        over: (u32, usize),
        t: TmId,
        referents: Option<Vec<(NodeId, Referent)>>,
    ) -> (Term, Vec<(NodeId, Referent)>) {
        let a_type = !self.shows_implicits && !self.held.iter().any(|held| held.term == t);
        let depth = taken.len() - floor;
        let reader = self.reader.filter(|_| a_type && !self.braces_are_settled);
        let asked = reader.and_then(|it| Some((it, it.asked(t, depth)?)));
        let read = asked.and_then(|it| self.copy_asking(it, (taken, floor), scope, over, t));
        read.unwrap_or_else(|| {
            (self.notes_sites).update(|it| it && self.braces_are_settled);
            let (term, noted) = self.copy_once(taken, floor, scope, over, t, referents);
            (self.unread).update(|it| it || self.of_instances && term.writes_an_instance());
            (term, noted.0)
        })
    }

    /// `None`: it is copied as if there were no reader.
    fn copy_asking(
        &self,
        (reader, asked): (&dyn Reader, u64),
        (taken, floor): (&mut Names, usize),
        scope: (&[Arc<str>], Written<'_>),
        over: (u32, usize),
        t: TmId,
    ) -> Option<(Term, Vec<(NodeId, Referent)>)> {
        let depth = taken.len() - floor;
        self.notes_sites.set(true);
        let mut writing = |writes: &Writes| {
            self.in_braces.replace(writes.clone());
            self.copy_once(taken, floor, scope, over, t, Some(Vec::new()))
        };
        let by_the_rule = writing(&Writes::default());
        if by_the_rule.1.1.sites.is_empty() && by_the_rule.1.1.at_the_blocks.is_empty() {
            return (!self.of_instances).then_some((by_the_rule.0, by_the_rule.1.0));
        }
        let surface = crate::show::Syntax::Surface;
        let shown = |it: &Term| crate::show::layout_as(surface, it, self.names, None);
        let text = shown(&by_the_rule.0);
        let sites = &by_the_rule.1.1.sites;
        let hidden =
            |level: u32| scope.1.cannot_be_written(level as usize) || reader.is_barred(level);
        // (the key holds the text too: one type is printed in several ways)
        let mut of = std::hash::DefaultHasher::new();
        let out_of_reach = by_the_rule.0.variables_of_the_context().map(hidden);
        (asked, &text, Vec::from_iter(out_of_reach)).hash(&mut of);
        let of = of.finish();
        let settled = reader.settled().borrow().get(&of).cloned();
        let at = |places: &[usize]| places.iter().map(|k| Some(sites.get(*k)?.2)).collect();
        if let Some(writes) = settled.and_then(|it| it.by(at)) {
            let (term, noted) = writing(&writes);
            return Some((term, noted.0));
        }
        let in_hand = |level: u32| scope.1.telescope(level as usize).is_some();
        let hindered = |it: &Term| crate::show::shows_a_hindrance(it, &|l| hidden(l as u32));
        let may_be_hindered = hindered(&by_the_rule.0);
        let read =
            |(term, noted): &(Term, Noted)| match term.for_a_trial(noted, [&in_hand, &hidden]) {
                _ if !may_be_hindered && hindered(term) => Reading::Otherwise,
                Some(trial) => reader.reads(&trial, t, depth),
                None => Reading::Untried,
            };
        let looks_up = reader.knows_the_instances() && by_the_rule.0.writes_an_instance();
        let (mut these, mut fewer) = (Vec::<Site>::new(), None);
        for _ in 0..ROUNDS * usize::from(looks_up) {
            let copy = writing(&Writes(Braces::ByTheRule, Some(these[..].into())));
            let its = shown(&copy.0);
            match (its.len() <= READ_AT_MOST).then(|| read(&copy)) {
                Some(Reading::Wants(more))
                    if more.iter().all(|it| it.1 == AN_INSTANCE)
                        && more.iter().any(|it| !these.contains(it)) =>
                {
                    these.extend(more)
                }
                reading => {
                    fewer = matches!(reading, Some(Reading::Back)).then_some(its);
                    break;
                }
            }
        }
        (fewer.is_some() || !self.of_instances).then_some(())?;
        let instances = fewer.as_ref().map(|_| these.into());
        let text = fewer.as_ref().unwrap_or(&text);
        let rule = || {
            fewer
                .as_ref()
                .map_or_else(|| read(&by_the_rule), |_| Reading::Back)
        };
        let mut found = || {
            let mut these: Vec<Site> = Vec::new();
            for _ in 0..ROUNDS {
                let braces = Braces::These(these[..].into());
                let copy = writing(&Writes(braces.clone(), instances.clone()));
                match read(&copy) {
                    Reading::Back => {
                        let its = shown(&copy.0);
                        let no_better = its != *text && its.len() >= text.len();
                        let stays = no_better && matches!(rule(), Reading::Back);
                        return (!stays).then_some(braces);
                    }
                    Reading::Wants(more) if more[0].1 != AN_INSTANCE => these.extend(more),
                    Reading::Wants(_) | Reading::Otherwise => break,
                    Reading::Untried => return None,
                }
            }
            if let Reading::Back | Reading::Untried = rule() {
                return None;
            }
            let all = writing(&Writes(Braces::All, None));
            matches!(read(&all), Reading::Back).then_some(Braces::All)
        };
        let short = text.len() <= READ_AT_MOST && !self.of_instances;
        let braces = short.then(&mut found).flatten().unwrap_or_default();
        let writes = Writes(braces, instances);
        let by_place = writes.by(|these| {
            let known = (these.iter()).all(|site| sites.iter().any(|it| it.2 == *site));
            known.then(|| Vec::from_iter((0..sites.len()).filter(|k| these.contains(&sites[*k].2))))
        });
        (reader.settled().borrow_mut()).extend(by_place.map(|it| (of, it)));
        // (again, for what the copier keeps of its last copy)
        let (term, noted) = writing(&writes);
        Some((term, noted.0))
    }

    /// One copy of `t`. If an eliminator was copied as a call ([`Copier::showing_calls`]), `t` is copied once more with that question never
    /// asked, and the copy holds the second beside it ([`Term::plain`]): so the plain print is, by how it is made, what is printed
    /// where no call is shown at all, down to what each of the two leaves out.
    fn copy_once(
        &self,
        taken: &mut Names,
        floor: usize,
        scope: (&[Arc<str>], Written<'_>),
        over: (u32, usize),
        t: TmId,
        referents: Option<Vec<(NodeId, Referent)>>,
    ) -> (Term, Noted) {
        let _written = (self.writes).map(|count| NodesWritten::from_now(self.terms, count));
        let held = self.held.iter().find(|held| held.term == t).copied();
        let under_a_face = scope.1.stands_under_a_face(t);
        let t = match &self.in_place_of {
            Some(in_place_of) => {
                let stays = |node| self.as_written.iter().any(|(at, _)| *at == node);
                let context = taken.len() - floor;
                let standing = Standing {
                    context,
                    depth: context,
                };
                in_place_of(t, standing, &stays)
            }
            None => t,
        };
        // A binder of `t` keeps off each word of a text ([`Copier::showing_as_written`]), which it would capture. The words are taken only here, once the
        // variables of `t`'s context have their names: a text names those, and they are not to keep off themselves.
        let mut words: Vec<std::borrow::Cow<'_, str>> = Vec::new();
        for (_, text) in self.as_written.iter() {
            for word in words_of(text) {
                if !taken.contains(&word) {
                    taken.reserve_quiet(&word);
                    words.push(word);
                }
            }
        }
        let mut walk = |t, referents: Option<Vec<_>>, asks, again, bound: &[Instance]| {
            let mut marked_under_a_label = Vec::new();
            loop {
                let known = marked_under_a_label.len();
                let walked = self.walk(
                    taken,
                    floor,
                    scope,
                    over,
                    t,
                    (held, under_a_face),
                    referents.clone(),
                    (asks, again),
                    (bound, &mut marked_under_a_label),
                );
                if marked_under_a_label.len() == known {
                    break walked;
                }
            }
        };
        self.kept_by_a_line.set(Some(false));
        let (walked, again) = loop {
            let mut walked = walk(t, referents.clone(), true, false, &[]);
            let again = (self.count.as_ref()).is_some_and(|count| (count.again)(&walked.0));
            if let Some(count) = &self.count {
                if again {
                    walked = walk(t, referents.clone(), true, true, &[]);
                }
                // (A `let` cannot stand above binders that are read as a telescope's. And beneath one the term is built anew, so a node that is shown as written would not be found.)
                let room_for_lets =
                    over.0 == 0 && self.signature.is_none() && self.as_written.is_empty();
                if room_for_lets
                    && let Some((beneath, bound)) = (count.binding)(&walked.0, &walked.3, t)
                {
                    let with_lets = walk(beneath, referents.clone(), true, again, &bound);
                    if (again || !with_lets.2[2]) && (count.stands)(&with_lets.0) {
                        walked = with_lets;
                    }
                }
            }
            let unwritable = |level| scope.1.cannot_be_written(level);
            if self.kept_by_a_line.get() != Some(true)
                || !crate::show::shows_a_hindrance(&walked.0, &unwritable)
            {
                break (walked, again);
            }
            self.kept_by_a_line.set(None);
        };
        let (term, referents, [call_read, used, private, local], _) = walked;
        self.private_field.set(private);
        let copied = match (call_read || used || local) && !self.no_plain_copy {
            true => {
                let (plain, ..) = walk(t, None, false, again, &[]);
                (term.beside_the_plain(plain, (call_read, used)), referents)
            }
            false => (term, referents),
        };
        words
            .into_iter()
            .for_each(|word| taken.unreserve_quiet(&word));
        copied
    }

    /// One walk over `t`. `asks`: [`Copier::showing_calls`]'s question is asked. `again`: [`Walked::again`]. `bound`: [`Binding`]'s list, if `t` is its term. Beside it
    /// [`Walk::marked_under_a_label`], to which this walk adds. With the copy: whether an eliminator was copied as a call, whether a name was written as if a line brought it, [`Walk::private_field`], and whether a local function was named; and the definitions that it marks.
    fn walk(
        &self,
        taken: &mut Names,
        floor: usize,
        (hidden, written): (&[Arc<str>], Written<'_>),
        (telescope, leading): (u32, usize),
        t: TmId,
        (held, under_a_face): (Option<Held>, bool),
        referents: Option<Vec<(NodeId, Referent)>>,
        (asks, again): (bool, bool),
        (bound, marked_under_a_label): (&[Instance], &mut Vec<usize>),
    ) -> Walks {
        let mut walk = Walk {
            of: self,
            ts: self.terms,
            floor,
            scope: taken.len(),
            given: taken.len(),
            typed: Vec::new(),
            under_labels: 0,
            copying_for: None,
            marked_under_a_label,
            in_a_fold: false,
            types: Vec::new(),
            types_moved: 0,
            defined: Vec::new(),
            at_ends: Vec::new(),
            equal_dimensions: Vec::new(),
            put_in: Default::default(),
            last_met: Default::default(),
            followed: Default::default(),
            bare_behind: Default::default(),
            asked: Default::default(),
            unwritable: Default::default(),
            used_by_lines: Default::default(),
            telescope,
            position: self.signature.as_ref().map(|_| 0),
            read_by: self.read_by.as_ref().map(|(positions, declared)| {
                Box::new(ReadBy {
                    positions: positions.clone(),
                    at: 0,
                    ty: Some(Known::Whole(Closed::with_nothing_known(*declared))),
                })
            }),
            annotates: None,
            alone: None,
            implicit_binders: Vec::new(),
            instances_bound: 0,
            faces_on_the_scope: under_a_face.into(),
            leading,
            hidden,
            written,
            whole_of: None,
            root: t,
            with_levels_of_its_own: Vec::new(),
            nodes: Vec::new(),
            always_shown: Vec::new(),
            referents,
            left: self.cap,
            pi_uses: Default::default(),
            times_uses: Default::default(),
            free: Default::default(),
            spine: None,
            quiet: Vec::new(),
            by_their_own_names: Vec::new(),
            elims: Vec::new(),
            lets: Vec::new(),
            in_faces: Vec::new(),
            values: Vec::new(),
            of_the_context: Vec::new(),
            lent_behind: Vec::new(),
            behind_prim: Vec::new(),
            wider_faces: Vec::new(),
            elims_open: Vec::new(),
            case_binders: Vec::new(),
            vague: Vec::new(),
            infix: Vec::new(),
            parts: Vec::new(),
            opened: Vec::new(),
            unfoldings_left: UNFOLDINGS,
            beside_a_tcoe: false,
            family_of_a_tcoe: None,
            fixed: false,
            synthesized: false,
            projected: None,
            stands_for: Default::default(),
            calls: self.calls.as_ref().filter(|_| asks),
            call_read: false,
            supposed: self.supposed.as_ref().filter(|_| asks),
            used: Default::default(),
            calls_read: Vec::new(),
            local_functions: Vec::new(),
            weighed: Default::default(),
            spare: self.cap.unwrap_or(0).min(LEFT_OUT_ROOM),
            in_what_is_left_out: false,
            perhaps_left_out: false,
            values_that_tell: Default::default(),
            binders: Default::default(),
            may_reduce: Default::default(),
            comes_to: Default::default(),
            begins: true,
            stays_a_field: None,
            behind_a_name: false,
            bound,
            lets_entered: 0,
            next_let: (!bound.is_empty()).then_some(t),
            marked: Vec::new(),
            private_field: false,
            marked_fields: Vec::new(),
            untold_field: false,
            last_spine: Cell::new(0),
            instance_at: Default::default(),
            levels_met: Cell::new(None),
            of_an_item_apart: false,
            spine_in_hand: 0,
            for_a_trial: Default::default(),
        };
        if let Some(count) = &self.count {
            (count.begins)(Walked {
                levels_named: self.level_names.len(),
                again,
                with_lets: !bound.is_empty(),
                cap: self.cap,
            });
        }
        if let (None, Some(held)) = (&walk.read_by, held) {
            let against = match held.over {
                NOTHING_KNOWN => Closed::with_nothing_known(held.against),
                over => Closed(held.against, walk.met_under(floor + over)),
            };
            walk.read_by = Some(ReadBy::against(Known::Whole(against)));
        }
        if let (None, Some(like), Tm::Rec(_)) = (&walk.read_by, self.like, self.terms.get(t)) {
            walk.read_by = walk.type_of(taken, like).map(ReadBy::against);
        }
        walk.alone = walk.read_by.is_none().then_some(t);
        let root = walk.go(taken, t);
        // (a head is noted when its spine is finished, so after the nodes that are noted in its arguments)
        walk.quiet.sort_unstable();
        walk.by_their_own_names.sort_unstable_by_key(|(id, _)| *id);
        walk.keep_the_parts_apart();
        walk.values.sort_unstable();
        let term = Term::new(walk.nodes, root, self.cap, self.home.clone())
            .with_the_calls_read(walk.calls_read)
            .with_quiet_nodes(walk.quiet)
            .with_own_names(walk.by_their_own_names)
            .with_elims(walk.elims)
            .with_lets(walk.lets)
            .with_nodes_in_faces(walk.in_faces)
            .with_the_contexts_variables(walk.of_the_context)
            .with_what_takes_a_dot(walk.values, walk.lent_behind)
            .with_implicit_binders(walk.implicit_binders)
            .with_words_behind_prim(walk.behind_prim)
            .with_wider_faces(walk.wider_faces)
            .with_marked_fields(walk.marked_fields, walk.untold_field)
            .with_infix_nodes(walk.infix)
            .with_opened_names(
                (walk.opened.into_iter())
                    .map(|(id, o)| (id, o.name))
                    .collect(),
            );
        let term = match self.shows_implicits {
            true => term.with_implicits_shown(),
            false => term,
        };
        let term = match self.types_of_lets_blank {
            true => crate::show::without_the_lets_that_show_no_variable(term),
            false => term,
        };
        let referents = walk.referents.unwrap_or_default();
        let local = !walk.local_functions.is_empty();
        let read = [walk.call_read, walk.used.get(), walk.private_field, local];
        (term, (referents, walk.for_a_trial), read, walk.marked)
    }
}

/// What a caller knows of the variables of a scope that it hands over as names ([`Copier::term_of_a_context_leaving_out`]): a list by level for each question of
/// [`Variables`]. Of a level past the end of a list the answer is that of whoever does not know, so an empty list says nothing. They go together, so that whoever keeps what a
/// display knew for a later print hands all of it on.
#[derive(Clone, Copy, Default)]
pub struct ByLevel<'a> {
    /// [`Variables::written`], of the name that the scope has for the variable
    pub written: &'a [bool],
    /// [`Variables::record`]
    pub records: &'a [Option<TypeHead>],
    /// [`Variables::cannot_be_written`]
    pub unwritable: &'a [bool],
    /// [`Variables::is_an_instance`]
    pub instances: &'a [bool],
    /// [`Variables::is_found_again`]
    pub found_again: &'a [Found],
    /// [`Variables::faces_bear_on_instances`]
    pub faces_bear: bool,
    /// [`Variables::stands_under_a_face`]
    pub under_a_face: &'a [TmId],
    /// [`Variables::telescope`]
    pub telescopes: &'a [Option<Arc<[Position]>>],
    /// [`Variables::let_of`]: each such `let`, by its level
    pub parts: &'a [(u32, PartOf)],
}

impl<'a> ByLevel<'a> {
    /// What is known of the first `depth` variables.
    fn of_the_first(self, depth: usize) -> ByLevel<'a> {
        fn cut<T>(list: &[T], depth: usize) -> &[T] {
            &list[..depth.min(list.len())]
        }
        ByLevel {
            written: cut(self.written, depth),
            records: cut(self.records, depth),
            unwritable: cut(self.unwritable, depth),
            instances: cut(self.instances, depth),
            telescopes: cut(self.telescopes, depth),
            ..self
        }
    }
}

/// The level parameters that have a lower bound, in rising order, each with it.
pub type LevelBounds = Arc<[(LevelParam, antt_terms::level::Level)]>;

/// What a text means by its level parameter number `k`: the parameter, joined with its bound.
pub fn own_level(bounds: &LevelBounds, k: u32) -> antt_terms::level::Level {
    let own = antt_terms::level::Level::param(LevelParam(k), 0);
    match bounds.binary_search_by_key(&k, |it| it.0.0) {
        Ok(at) => own.max(&bounds[at].1),
        Err(_) => own,
    }
}

/// Joins each of `levels`, the first level arguments of an item, with the bound of its parameter. `None`: one is too large to be written.
pub fn at_their_bounds(
    bounds: &LevelBounds,
    levels: &mut [antt_terms::level::Level],
) -> Option<()> {
    let given = levels.len();
    for (k, least) in bounds.iter().take_while(|it| (it.0.0 as usize) < given) {
        let least = level_at(least, &|p| levels[p.0 as usize].clone())?;
        levels[k.0 as usize].raise_to(&least);
    }
    Some(())
}

/// `l` with `given` put for each parameter. `None`: it is too large to be written.
pub fn level_at(
    l: &antt_terms::level::Level,
    given: &dyn Fn(LevelParam) -> antt_terms::level::Level,
) -> Option<antt_terms::level::Level> {
    let (number, summands) = l.summands();
    let mut all = antt_terms::level::Level::constant(u32::try_from(number).ok()?);
    for &(p, n) in summands {
        all.raise_to(&given(p).plus(u32::try_from(n).ok()?)?);
    }
    Some(all).filter(antt_terms::level::Level::is_small)
}

/// `l` less the summands that its summand over `p` covers, if `p` is at least `least`. `None`: it has no such summand.
pub fn above_a_bound(
    l: &antt_terms::level::Level,
    p: LevelParam,
    least: &antt_terms::level::Level,
) -> Option<antt_terms::level::Level> {
    let ((number, summands), (floor, under)) = (l.summands(), least.summands());
    let n = summands.iter().find(|it| it.0 == p)?.1;
    let stays = |(q, k): &(LevelParam, u64)| {
        *q == p || !under.iter().any(|it| it.0 == *q && *k <= it.1 + n)
    };
    let kept = Vec::from_iter(summands.iter().copied().filter(stays));
    let number = if number <= floor + n { 0 } else { number };
    antt_terms::level::Level::from_summands(number, &kept)
}

/// Of each of `hints`, the names of a text's binders from the outermost inward: whether a later one has the same name.
fn hidden_by_a_nearer_binder(hints: &[Arc<str>]) -> Vec<bool> {
    let mut nearer = std::collections::BTreeSet::new();
    let mut hidden: Vec<bool> = (hints.iter().rev())
        .map(|hint| !nearer.insert(&**hint))
        .collect();
    hidden.reverse();
    hidden
}

/// [`Variables`] of a scope that is handed over as names ([`Copier::over`]): `keep`, those names, decided ones or hints, and after them
/// those of the telescope's Π binders.
struct AsDecided<'a> {
    keep: &'a [Arc<str>],
    known: ByLevel<'a>,
}

impl Variables for AsDecided<'_> {
    /// (a name that is primed here, away from a name that this term shows, is no longer the written one)
    fn written(&self, level: usize, name: &str) -> bool {
        self.known.written.get(level) == Some(&true) && *self.keep[level] == *name
    }

    fn record(&self, level: usize) -> Option<TypeHead> {
        self.known.records.get(level).copied().flatten()
    }

    fn cannot_be_written(&self, level: usize) -> bool {
        self.known.unwritable.get(level) == Some(&true)
    }

    fn is_an_instance(&self, level: usize) -> bool {
        self.known.instances.get(level) == Some(&true)
    }

    fn is_found_again(&self, it: &Found) -> bool {
        self.known.found_again.contains(it)
    }

    fn faces_bear_on_instances(&self) -> bool {
        self.known.faces_bear
    }

    fn stands_under_a_face(&self, t: TmId) -> bool {
        self.known.under_a_face.contains(&t)
    }

    fn telescope(&self, level: usize) -> Option<Arc<[Position]>> {
        self.known.telescopes.get(level).cloned().flatten()
    }

    fn let_of(&self, part: &PartOf) -> Option<usize> {
        (self.known.parts.iter().rfind(|it| it.1 == *part)).map(|it| it.0 as usize)
    }
}

/// For [`Held::over`] and [`TypeHead::Whole`]: the type's variables are none of the scope's, and nothing is known of them.
pub const NOTHING_KNOWN: usize = usize::MAX / 2;

/// [`Copier::holding`]: a term that is copied, and the type that it is held against.
#[derive(Clone, Copy, Debug)]
pub struct Held {
    pub term: TmId,
    pub against: TmId,
    /// How many variables of the scope `against` stands over, counted from the outermost. It may be more than `term` does: a goal's record reads each type back in the whole
    /// context, and keeps a value over the variables before its own line.
    pub over: usize,
}

/// The type that antt checks a term against ([`Walk::read_by`]), with the declared telescope from one of its positions on, if the term is read by one: a
/// definition's body, a field's value, or a part of one that antt reads so. Any other term is read by none: `positions` is empty.
#[derive(Clone)]
struct ReadBy {
    positions: Arc<[Position]>,
    /// the position at which the term stands; past the last one, the term stands under the whole telescope
    at: usize,
    /// the type from that position on, if it is known
    ty: Option<Known>,
}

impl ReadBy {
    /// The name of the position, if it is an implicit one.
    fn implicit(&self) -> Option<&ImplicitName> {
        match self.positions.get(self.at) {
            Some(Position::Implicit { name, .. }) => Some(name),
            _ => None,
        }
    }

    /// A term that is read by no telescope, and is checked against `ty`.
    fn against(ty: Known) -> Box<ReadBy> {
        Box::new(ReadBy {
            positions: [].into(),
            at: 0,
            ty: Some(ty),
        })
    }

    /// From the next position on: for the body of a λ that stands at this one, which has the type `body` ([`Walk::under_a_binder`]'s answer about
    /// `ty`). `None` once nothing more is known.
    fn under_the_binder(mut self: Box<Self>, body: Option<Known>) -> Option<Box<ReadBy>> {
        self.at += 1;
        self.ty = body;
        (self.at < self.positions.len() || self.ty.is_some()).then_some(self)
    }
}

/// One copy under way.
struct Walk<'c, 'g> {
    /// the definitions that the `let`s at the root bind ([`Binding`]), of how many of them the walk is in the body, and the next of those `let`s
    bound: &'c [Instance],
    lets_entered: usize,
    next_let: Option<TmId>,
    /// Whether it may have written a field that no text can write where the copy is shown. In a definition that those `let`s bind, a field of which the declared types tell nothing counts too.
    private_field: bool,
    /// [`crate::show::Term`]'s `marked_fields`
    marked_fields: Vec<(NodeId, u32, Ref)>,
    /// [`crate::show::Term::has_a_field_of_no_known_record`]
    untold_field: bool,
    /// the definitions that were copied in a mark, each once
    marked: Vec<Instance>,
    of: &'c Copier<'g>,
    ts: &'g Terms,
    floor: usize,
    /// where the names of the term's scope end, and those of the binders that the term itself opens begin
    scope: usize,
    /// how many more Π binders, each met with no other binder open, join the scope
    /// ([`Copier::term_over_a_telescope`]'s `context`)
    telescope: u32,
    /// the term that is entered next stands under this many Πs of the root's own chain of codomains and under nothing else, where the copy is
    /// a signature's ([`Copier::term_of_a_signature`])
    position: Option<usize>,
    /// The declared type that antt checks the term against which is entered next, and the telescope by which it reads it, if it reads it by one
    /// ([`Copier::term_read_by_a_signature`], [`Self::argument_read_by`]). A caller of
    /// [`Self::go`] that knows them sets it, and `go` takes it. (Boxed: `go`'s frame is paid once for each level of a term.)
    read_by: Option<Box<ReadBy>>,
    /// The term that is entered next, if it stands directly under a λ and is that binder's annotation as the surface language's elaborator keeps it
    /// ([`Self::keeps_an_annotation`]). [`Self::run`] sets it, for the length of that one call of [`Self::go`].
    annotates: Option<TmId>,
    /// the term that is copied, if it is held against no type: a name that is shown so stands for the item ([`Self::with_its_implicit_bound`])
    alone: Option<TmId>,
    /// [`crate::show::Term`]'s `implicit_binders`
    implicit_binders: Vec<(NodeId, ImplicitName)>,
    /// how many binders in `⦃ ⦄` of λs and Πs are open
    instances_bound: usize,
    /// how many faces are open that speak of a variable of the scope ([`Self::under_the_face`])
    faces_on_the_scope: usize,
    /// [`Copier::term_over_a_telescope`]'s; for a scope that is the context itself, more than it has variables
    leading: usize,
    /// where the names that the copy was given end: every binder from there on is one that the text itself shows
    given: usize,
    /// of those binders, the open ones that show their types (a Π's, a record type's, a `let`'s), bind a dimension or a cofibration, or
    /// are a λ's that stands where the text fixes its type ([`Self::fixed`]), by position, ascending
    typed: Vec<usize>,
    /// how many labels of record types are open: under one, every variable is asked whether it is hidden
    under_labels: usize,
    /// which of a record type's two copies the walk stands in, if in one ([`Node::Parted`]). The record types within are copied alike: else each level of a nest would be copied twice over.
    copying_for: Option<crate::show::Syntax>,
    /// By position, the variables that this walk or an earlier one wrote where a label left them no name. A shown call can name a variable that does not occur in the term, so only a walk
    /// finds it. The term is then walked again, and the label gives up its binder ([`Self::binders_apart`]).
    marked_under_a_label: &'c mut Vec<usize>,
    /// Of those binders, the open ones whose type is known, each with that type, by position, ascending. The type is the one that the binder shows, or, for a
    /// λ's, the domain of the type that the λ is checked against ([`ReadBy::ty`]).
    types: Vec<(usize, Known)>,
    /// how often `types` or `at_ends` has gained or lost an entry
    types_moved: u64,
    /// The open `let`s of the term, each with its value, by position, ascending: a type may name one.
    defined: Vec<(usize, Closed)>,
    /// The dimension variables that are an end of the interval where the walk stands, under the faces around it, each by its position among the names: `true` for 1. What stands
    /// at the face `i = 0` is held against the system's type at `i = 0`.
    at_ends: Vec<(usize, bool)>,
    /// the pairs of dimension variables that the faces around the walk set equal, each variable by its position among the names
    equal_dimensions: Vec<(usize, usize)>,
    /// the cells of every [`known::Env`] of this walk
    put_in: std::cell::RefCell<Vec<known::PutIn>>,
    /// [`Self::met_under`]'s last answer, with the number of names that it was asked about
    last_met: std::cell::Cell<(usize, known::Env)>,
    /// what [`Self::type_of`] has answered
    followed: std::cell::RefCell<Followed>,
    /// what [`Self::levels_behind`] has found: by the definition, how many arguments it is applied to and how deep the look may still go, which
    /// of its own level parameters stand bare at a rigid place of its body
    bare_behind: std::cell::RefCell<BareBehind>,
    /// [`Walk::asked`], [`Walk::unwritable`]
    asked: ByItem<std::rc::Rc<Asked>>,
    unwritable: ByItem<bool>,
    /// [`Self::used_for`]
    used_by_lines: ByItem<Vec<Used>>,
    /// [`Copier::term_under`]'s
    hidden: &'c [Arc<str>],
    /// [`Copier::term_under`]'s
    written: Written<'c>,
    /// the whole of what is shown as one mark is being copied ([`Self::folded`])
    in_a_fold: bool,
    /// the application that is being copied as the second part of a [`Node::Sibling`]
    whole_of: Option<TmId>,
    root: TmId,
    /// for [`Self::own_levels_behind_a_line`]: the node, the name in it, and how many levels that has
    with_levels_of_its_own: Vec<(NodeId, NodeId, usize, Used)>,
    nodes: Vec<Node>,
    /// the places in `nodes` of those that are [`always_shown`], in order
    always_shown: Vec<usize>,
    /// what the nodes refer to, if that is asked for ([`Copier::term_under_with_referents`])
    referents: Option<Vec<(NodeId, Referent)>>,
    /// how many more bytes may be counted before the copy stops. A node that writes something has put at least what is counted for it ([`Self::add`])
    /// into [`crate::show::layout`]'s text, so once the display's bytes are counted,
    /// that text is cut already. (What stands in an implicit argument that is left out is not counted, though the argument's own node is: [`Self::left_out`].)
    left: Option<usize>,
    /// per `Pi` node met: whether its codomain mentions its variable, decided for a whole spine at once
    pi_uses: crate::hashed::Map<TmId, bool>,
    /// per positional record type met: which of its fields a later field's type mentions, decided for a whole chain of pairs at once
    times_uses: crate::print::FieldsUsed,
    /// what is remembered of nodes' free indices, for the questions that are asked again of nested parts
    free: crate::print::FreeIndices,
    /// while the function part of an application is copied: that part, and what the outermost application of the spine
    /// found ([`Walk::implicits`])
    spine: Option<(TmId, std::rc::Rc<[Marked]>)>,
    /// the number in the [`Site`]s of the spine that [`Walk::implicits_of`] was last asked about
    last_spine: Cell<u64>,
    /// the [`Site`] of an argument in `⦃ ⦄` and what it calls, by its spine and position
    instance_at: std::cell::RefCell<crate::hashed::Map<Site, (Site, Option<DefId>)>>,
    /// the levels of the data type that [`Walk::shape`] found last, if they are the place's
    levels_met: Cell<Option<LevelArgs>>,
    /// what is being copied is an argument of such an item ([`Walk::heads_apart`])
    of_an_item_apart: bool,
    /// that of `spine`
    spine_in_hand: u64,
    for_a_trial: ForATrial,
    /// the nodes of which [`crate::show::Syntax::Surface`] leaves something out (`show::Term`'s `quiet`); sorted once the walk ends
    quiet: Vec<NodeId>,
    /// `show::Term`'s `own_names`; sorted at the end
    by_their_own_names: Vec<(NodeId, Ref)>,
    /// [`crate::show::Term`]'s `elims`
    elims: Vec<(NodeId, Arc<crate::show::ElimShape>)>,
    /// [`crate::show::Term`]'s `lets`
    lets: Vec<(NodeId, Arc<str>)>,
    /// [`Term::stands_in_a_face`]'s nodes, in order
    in_faces: Vec<NodeId>,
    /// [`Self::note_a_value_before_a_dot`]
    values: Vec<NodeId>,
    /// [`crate::show::Term`]'s `of_the_context`
    of_the_context: Vec<(NodeId, u32)>,
    /// [`Self::note_what_is_lent_behind`]
    lent_behind: Vec<Arc<str>>,
    /// [`crate::show::Term`]'s `behind_prim`
    behind_prim: Vec<(NodeId, bool)>,
    /// [`crate::show::Term`]'s `wider_faces`
    wider_faces: Vec<(NodeId, NodeId)>,
    /// the eliminators that are being copied and are to be written as an `elim`: the application that reaches the scrutinee, and its shape
    elims_open: Vec<(TmId, Arc<crate::show::ElimShape>)>,
    /// of those, the λs with which a case's method begins, each with how many of its binders the case's pattern names, and whether the text
    /// fixes the method's type ([`Self::open_an_elim`]): [`Self::run`] takes its entry
    case_binders: Vec<(TmId, usize, bool)>,
    /// the variables copied so far whose names do not say which they are ([`Walk::says_which`]), in the order of their nodes
    vague: Vec<Vague>,
    /// the applications of operators that are written in operator form (`show::Term`'s `infix`), in the order of their nodes
    infix: Vec<(NodeId, crate::show::Operator)>,
    /// the name parts of those operators
    parts: Vec<Arc<str>>,
    /// the projections that are written by an opened name (`show::Term`'s `opened`), and the blocks' own operators ([`Opened`], with no labels), in
    /// the order of their nodes
    opened: Vec<(NodeId, Opened)>,
    /// how many more definitions may be unfolded ([`UNFOLDINGS`])
    unfoldings_left: u32,
    /// what is being copied is the type that is written beside what a `tcoe` moves, or a part of it ([`Self::tcoe`])
    beside_a_tcoe: bool,
    /// the `X p̄` in the line of the `tcoe` that is being copied: antt reads it as stopping before its indices, so it needs no λ ([`Self::with_its_implicit_bound`])
    family_of_a_tcoe: Option<TmId>,
    /// The term that is copied next stands where antt checks it against a type, and the text fixes that type. Whoever
    /// calls [`Self::go`] sets it, and `go` takes it: a λ's binder then counts as one that shows its type, and a λ's body and a
    /// tuple's components stand in such a place in their turn. A call may leave an implicit argument to it ([`Self::told_by_its_place`]). Every other form drops it.
    fixed: bool,
    /// The term that is copied next stands where antt synthesizes its type and checks it against none: what a field is projected from, a
    /// path that is applied to dimensions, the `v` of a `vproj`, the scrutinee of an `elim`. Whoever calls [`Self::go`] sets it, and `go` takes it: what is
    /// copied there in the place of a name must be a term whose text fixes its type ([`Self::meant`]).
    synthesized: bool,
    /// The field whose name the text has right after the term that is copied next. A projection sets it, and `go` takes it ([`Copier::knowing_the_parents`]).
    projected: Option<Name>,
    /// what [`Copier::unfolding_what_cannot_be_named`]'s question was answered, by the term that it was asked about
    stands_for: std::cell::RefCell<crate::hashed::Map<TmId, Option<TmId>>>,
    /// [`Copier::showing_calls`]'s question, if it is asked in this walk. The walk reaches it by this field alone: so a walk in which it is not
    /// asked is, in all that it can do, the walk of a copier that was never given the question
    calls: Option<&'c Calls<'g>>,
    /// an eliminator was copied as a call
    call_read: bool,
    /// [`Copier::supposing_use_lines`]'s question, if this walk asks it, and whether it has said yes
    supposed: Option<&'c (Supposed<'g>, SupposedLevels<'g>, SupposedApplied<'g>)>,
    used: std::cell::Cell<bool>,
    /// each such call that is stuck on a variable or a definition, or on a field or an application of one, and mentions no variable that the term itself binds; its
    /// head; and the argument that the function matches on
    calls_read: Vec<[NodeId; 3]>,
    /// the nodes that [`Self::named_or_written_out`] has made for functions
    local_functions: Vec<(TmId, Local)>,
    /// what [`Self::weigh`] has found, by the term
    weighed: crate::hashed::Map<TmId, Weight>,
    /// In a capped copy: how many more nodes the copies of the implicit arguments that are left out may have ([`Self::left_out`]). As many at first as the display has bytes,
    /// and [`LEFT_OUT_ROOM`] at the most.
    spare: usize,
    /// An implicit argument that is left out is being copied. What stands in it was weighed with it.
    in_what_is_left_out: bool,
    /// the walk is in a part that the surface's text may leave out, which is known only once it is copied
    perhaps_left_out: bool,
    /// what [`Walk::fields_fix_its_type`] was answered, by the value, and by how many names and typed binders stood around it
    values_that_tell: std::cell::RefCell<crate::hashed::Map<(TmId, usize, usize), bool>>,
    /// what [`Under::Binders`] numbers; what a comparison adds goes when it ends, and what `comes_to` holds stays
    binders: std::cell::RefCell<Vec<Binders>>,
    /// what is left of [`REDUCED`]
    may_reduce: Cell<u32>,
    /// [`Self::comes_to`] of each opened name, in their order
    comes_to: std::cell::OnceCell<Vec<Option<ComesTo>>>,
    /// The term that is copied next is the whole, or, of what stands so, a Π's result, a field of a Σ or record type, a `let`'s body. There a data or record type says how a proof begins, and keeps its name.
    begins: bool,
    /// what [`Self::as_an_opened_field`] has just made: it is not unfolded again
    stays_a_field: Option<TmId>,
    /// the value behind an opened name is being copied, which is not written
    behind_a_name: bool,
}

/// The most nodes that the copies of the implicit arguments that are left out have among them in one capped copy ([`Walk::spare`]): as many as a message has bytes. They are
/// written only by whoever writes a term in full, which is done in messages, and at the place where a text is cut. A goal's record has sixteen times the room for its text:
/// to fill as much with nodes that a whole text never writes took most of the time of printing a nest.
const LEFT_OUT_ROOM: usize = 4_096;

/// What [`Walk::weigh`] finds of a term.
#[derive(Clone, Copy)]
struct Weight {
    /// How many nodes its tree has: a part that stands at several places counts at each. (It stops counting at `usize::MAX`.)
    tree: usize,
    /// something stands in it whose copy is always written ([`always_shown`]): a metavariable, a level's too
    always_shown: bool,
}

/// What stands at the head of a variable's type, or the whole type, as a caller tells it ([`Variables::record`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeHead {
    /// a declared record: the type is an instance of it
    Record(RecordId),
    /// A definition, and how many arguments it is applied to. It may be a shorthand for a record type: the copier looks, if it reads definitions
    /// ([`Copier::reading_definitions`]), and each look is the caller's to note.
    Definition(DefId, usize),
    /// The whole type: for a function, a path, a tuple or a subtype, whose head tells nothing, and for a definition's call or a record's instance, whose arguments tell more. A goal's record tells it,
    /// having read the type back for the variable's line; a message tells what it has at hand. The number says over how many of the scope's first variables it stands, or is [`NOTHING_KNOWN`]. With it the type of what the variable is applied to, and of what comes of that, is known:
    /// `h (λ C X. C.id {X = X})`, `(g n).id {X = x}`.
    Whole(TmId, usize),
}

/// Through how many fields, one projected from the other, [`Walk::component_meant`] follows a value to what it is projected from; and through
/// how many shorthands [`Walk::levels_within`] follows a type to its levels.
const FIELDS_DEEP: usize = 8;

/// What it may cost to compare a subtype's cofibration and its faces' by what they mean ([`Walk::the_faces_cover_and_lie_within`]): for either of the two, the
/// clauses of its disjunctive normal form times the nodes of the other. A conjunction of disjunctions has exponentially many clauses. A hundred faces of one
/// equation each cost some 40,000.
const COFIBRATION_WORK: u64 = 1 << 18;

/// A cofibration as the kernel's formula ([`Walk::formula`]).
struct Formula {
    is: CofF,
    /// how many atoms and connectives were read
    nodes: u64,
    /// at most how many clauses its disjunctive normal form has
    clauses: u64,
}

impl Formula {
    /// The conjunction of this and `other` if `and`, else their disjunction.
    fn joined(self, and: bool, other: Formula) -> Formula {
        let (join, clauses): (fn(CofF, CofF) -> CofF, u64) = match and {
            true => (CofF::and, self.clauses.saturating_mul(other.clauses)),
            false => (CofF::or, self.clauses.saturating_add(other.clauses)),
        };
        Formula {
            is: join(self.is, other.is),
            nodes: self.nodes.saturating_add(other.nodes).saturating_add(1),
            clauses,
        }
    }
}

/// What stands below the `∧`s of the cofibration `phi`, the last first. A formula may be a graph: a conjunction that is shared is gone through once, at its last place.
pub fn conjuncts(ts: &Terms, phi: TmId) -> Vec<TmId> {
    let (mut left, mut all) = (vec![phi], Vec::new());
    let mut met = crate::hashed::Set::<TmId>::default();
    while let Some(part) = left.pop() {
        match ts.get(part) {
            Tm::CofAnd(a, b) if met.insert(part) => left.extend([a, b]),
            Tm::CofAnd(..) => {}
            _ => all.push(part),
        }
    }
    all
}

/// [`Walk::bare_behind`].
type BareBehind = crate::hashed::Map<(DefId, usize, usize), Box<[bool]>>;

/// What [`Walk::type_of`] has answered, by the term. An answer hangs on the term, on how many binders are open, and on what is known of their types
/// ([`Walk::types`]) and of the dimensions among them ([`Walk::at_ends`]). So the answers are kept while the last two stay as they are, and are dropped at the first question that finds either changed.
/// (A node may be shared between two places of a term, under other binders.)
#[derive(Default)]
struct Followed {
    /// how many binders were open
    open: usize,
    /// [`Walk::types_moved`] then
    moved: u64,
    types: crate::hashed::Map<TmId, Option<Known>>,
}

/// [`Copier::for_the_text_of_a_data_declaration`]
pub type DeclaredHere<'g> = Box<dyn Fn(antt_terms::syntax::DataId) -> bool + 'g>;

/// Whether `body` is `λ A a b. (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]`, which the prelude's `Path` unfolds to. (What a caller answers
/// [`Copier::knowing_what_hides_the_prelude`] by: a `Path` with that body, no implicit position and a level parameter for its type's level ([`takes_a_type_at_any_level`])
/// reads as the prelude's.)
pub fn is_the_type_of_paths(ts: &Terms, body: TmId) -> bool {
    let mut t = body;
    for _ in 0..3 {
        let Tm::Lam(_, b) = ts.get(t) else {
            return false;
        };
        t = b;
    }
    let is = |t: TmId, i: u32| matches!(ts.get(t), Tm::Var(x) if x.0 == i);
    // (under `A`, `a`, `b` and the dimension)
    ts.ext_parts(t).is_some_and(|(binders, a, sys)| {
        binders.len() == 1
            && is(a, 3)
            && (ts.as_path_boundary(sys)).is_some_and(|(a0, a1)| is(a0, 2) && is(a1, 1))
    })
}

/// Whether `ty`, the declared type of a definition with `level_params` level parameters, begins `(A : Type ℓ) → …`, with `ℓ` the definition's one level parameter, as the prelude's
/// `Path` does. (A `Path` at a fixed level, `(A : Type 0) → …`, has the same body, and takes no type of another level: so it does not read as the prelude's.)
pub fn takes_a_type_at_any_level(ts: &Terms, level_params: u32, ty: TmId) -> bool {
    use antt_terms::level::{Level, LevelParam};
    let Tm::Pi(_, domain, _) = ts.get(ty) else {
        return false;
    };
    level_params == 1
        && matches!(ts.get(domain), Tm::Type(l) if ts.get_level(l) == Level::param(LevelParam(0), 0))
}

/// The declared record or the definition at the head of the type `a`, as it is written, under its arguments. (What a caller answers
/// [`Variables::record`] by, of a variable whose type it holds as a term.)
pub fn record_head(ts: &Terms, mut a: TmId) -> Option<TypeHead> {
    let mut given = 0;
    while let Tm::App(f, _) = ts.get(a) {
        (a, given) = (f, given + 1);
    }
    match ts.get(a) {
        Tm::RecordTy(record, _) => Some(TypeHead::Record(record)),
        Tm::Def(d, _) => Some(TypeHead::Definition(d, given)),
        _ => None,
    }
}

/// Whether `node` is always written: it keeps an implicit argument that holds it from being left out, any argument that holds it from
/// telling a level, and a head's level group that holds it in place. A metavariable, a level's too, of which a message's legend
/// speaks (a level is copied as its text, in which a level metavariable's name, `?ℓ0`, has a `?`); and the mark that the copy was
/// cut short there. One exception: a path constructor's level arguments and parameters are left out even where they hold a metavariable
/// ([`Walk::note_a_path_constructors_parameters`]).
fn always_shown(node: &Node) -> bool {
    let open_in = |ls: &[crate::show::Level]| ls.iter().any(|l| l.contains('?'));
    match node {
        Node::Meta(_) | Node::Cut => true,
        Node::Type(l) => l.contains('?'),
        Node::Def(_, ls)
        | Node::PathCon(_, ls)
        | Node::DataTy(_, ls)
        | Node::RecordTy(_, ls)
        | Node::Elim(_, ls) => open_in(ls),
        _ => false,
    }
}

/// Whether the nodes `a` and `b` are of one kind and name one thing, their children and the names of their binders apart.
pub fn of_one_kind(ts: &Terms, a: TmId, b: TmId) -> bool {
    let levels = |k: LevelArgs, l: LevelArgs| {
        k.len() == l.len() && (0..k.len()).all(|i| ts.level_arg_id(k, i) == ts.level_arg_id(l, i))
    };
    match (ts.get(a), ts.get(b)) {
        (Tm::Var(i), Tm::Var(j)) => i == j,
        (Tm::Meta(m), Tm::Meta(n)) => m == n,
        (Tm::Type(l), Tm::Type(m)) => l == m,
        (Tm::CofSym(p), Tm::CofSym(q)) => p == q,
        (Tm::Def(c, k), Tm::Def(d, l)) => c == d && levels(k, l),
        (Tm::Con(c, _), Tm::Con(d, _)) => c == d,
        (Tm::PathCon(c, k), Tm::PathCon(d, l)) => c == d && levels(k, l),
        (Tm::DataTy(s, k), Tm::DataTy(t, l)) | (Tm::Elim(s, k), Tm::Elim(t, l)) => {
            s == t && levels(k, l)
        }
        (Tm::RecordTy(r, k), Tm::RecordTy(s, l)) => r == s && levels(k, l),
        (Tm::Proj(_, f), Tm::Proj(_, g)) => f == g,
        (Tm::Lit(k), Tm::Lit(l)) => k == l,
        (Tm::RecTy(f), Tm::RecTy(g)) | (Tm::Rec(f), Tm::Rec(g)) => {
            f.len() == g.len() && (0..f.len()).all(|k| ts.field(f, k).0 == ts.field(g, k).0)
        }
        (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
    }
}

/// The head of `t`, which stands `beneath` so many binders, and its arguments as [`Walk::by_a_line`] takes them.
fn spine(ts: &Terms, (mut t, beneath): (TmId, u32)) -> (TmId, Vec<Option<(TmId, u32)>>) {
    let mut given = Vec::new();
    while let Tm::App(f, u) = ts.get(t) {
        given.push(Some((u, beneath)));
        t = f;
    }
    given.reverse();
    (t, given)
}

/// A test like [`written_alike`].
type Alike<'t> = dyn FnMut((TmId, u32), TmId) -> bool + 't;

/// [`Walk::meant`]'s `at`.
type InView<'n> = Option<(&'n Names, u32)>;

/// Whether `a`, put under `below` more binders, and `b` are one term, node for node, but for the names of binders. No more than [`ARGUMENTS_LOOKED_AT`] times sixteen pairs are compared.
fn written_alike(ts: &Terms, (a, below): (TmId, u32), b: TmId) -> bool {
    let (mut todo, mut room) = (vec![((a, 0), b)], ARGUMENTS_LOOKED_AT * 16);
    while let Some(((a, under), b)) = todo.pop() {
        let alike = match (ts.get(a), ts.get(b)) {
            _ if a == b && below == 0 => continue,
            (Tm::Var(i), Tm::Var(j)) => i.0 + if i.0 < under { 0 } else { below } == j.0,
            _ => of_one_kind(ts, a, b),
        };
        let (of_a, of_b) = (ts.children_under(a), ts.children_under(b));
        let bind_alike = (of_a.iter().map(|it| it.1)).eq(of_b.iter().map(|it| it.1));
        if !alike || !bind_alike || room == 0 {
            return false;
        }
        room -= 1;
        let both = of_a.into_iter().zip(of_b);
        todo.extend(both.map(|((a, more), (b, _))| ((a, under + more), b)));
    }
    true
}

/// Marks in `told` the level parameter that `l` is, if it is one and nothing more.
fn mark_bare(l: &antt_terms::level::Level, told: &mut [bool]) {
    for (i, t) in told.iter_mut().enumerate() {
        *t |= *l == antt_terms::level::Level::param(antt_terms::level::LevelParam(i as u32), 0);
    }
}

/// Of one argument of a spine: `None` at an explicit position; at an implicit one its name, and whether the arguments beside
/// it tell it.
pub type Marked = Option<(ImplicitName, bool)>;

/// [`Marked`] of each of the first `arguments` arguments of a spine. `telescope`: the head's positions, from the first argument's on. `types`: the positions' declared types, as far as
/// they are known, each a term over the positions before it. `tells`: whether the text of the argument at a position fixes that argument's type.
///
/// An implicit argument is told, and so left out of a print, if a position that determines it ([`Told`]) has an argument that tells. antt reads from left to right, so what is written before
/// that argument and depends on the implicit one must be able to wait (`can_wait`). And the position's type must name no later implicit argument that only a still later position tells,
/// since the two might wait for each other. One in `⦃ ⦄` is told if `looked_up` says so, and not otherwise.
pub fn implicits_told(
    ts: &Terms,
    telescope: &[Position],
    types: &[TmId],
    arguments: usize,
    [tells, can_wait, looked_up]: [&dyn Fn(usize) -> bool; 3],
) -> Vec<Marked> {
    // From the last position to the first: whether one is left out hangs on which of the later ones are.
    let (mut marked, mut told_at): (Vec<Marked>, _) = (vec![None; arguments], vec![0; arguments]);
    for k in (0..arguments).rev() {
        let Some(Position::Implicit { name, told_by }) = telescope.get(k) else {
            continue;
        };
        let waits_for_another = |i: usize| {
            let names =
                |m: usize| (types.get(i)).is_none_or(|a| occurs(ts, *a, (i - m - 1) as u32));
            (k + 1..i).any(|m| told_at[m] > i && names(m))
        };
        let tells_it = |i: &usize| {
            let explicit = matches!(telescope.get(*i), Some(Position::Explicit));
            explicit && told_by.is_by(i - k) && !waits_for_another(*i) && tells(*i)
        };
        // (`open`: this position, and each later one whose type depends on an open one)
        let comes_in_time = |j: &usize| {
            let mut open = vec![k];
            (k + 1..*j).all(|i| {
                let names = |a: &TmId| open.iter().any(|o| occurs(ts, *a, (i - o - 1) as u32));
                let left_out = matches!(&marked[i], Some((it, true)) if !it.instance);
                if left_out || !types.get(i).is_none_or(names) {
                    return true;
                }
                open.push(i);
                matches!(marked[i], Some((_, true))) || can_wait(i)
            })
        };
        let told = match name.instance {
            true => looked_up(k),
            false => {
                let at = (k + 1..arguments).find(tells_it).filter(comes_in_time);
                told_at[k] = at.unwrap_or(0);
                told_at[k] > 0
            }
        };
        marked[k] = Some((name.clone(), told));
    }
    marked
}

/// The types of the binders with which `declared` begins (a sealed constant's: under its seal).
pub fn domains(ts: &Terms, declared: Option<TmId>) -> Vec<TmId> {
    let mut types = Vec::new();
    let mut rest = declared.map(|ty| match ts.get(ty) {
        Tm::SubTy(a, _, _) => a,
        _ => ty,
    });
    while let Some(Tm::Pi(_, a, b)) = rest.map(|ty| ts.get(ty)) {
        types.push(a);
        rest = Some(b);
    }
    types
}

/// `ask`, with its answers for the numbers below `n` kept.
fn asked_once(n: usize, ask: impl Fn(usize) -> bool) -> impl Fn(usize) -> bool {
    let answers = vec![std::cell::OnceCell::new(); n];
    move |j| *answers[j].get_or_init(|| ask(j))
}

/// A label fills the first position of its name before the next explicit argument. So an implicit argument is written if a later one of that name, before that explicit argument, is.
/// `a_proof`: the argument at a position is the proof of a face, which is never written.
fn written_before_a_namesake(marked: &mut [Marked], a_proof: &dyn Fn(usize) -> bool) {
    for k in (0..marked.len()).rev() {
        let (before, after) = marked.split_at_mut(k + 1);
        if let Some((name, told)) = &mut before[k] {
            let run = (k + 1..).zip(&*after).filter(|(j, _)| !a_proof(*j));
            let mut run = run.map_while(|(_, it)| it.as_ref());
            *told &= !run.any(|(later, told)| later == name && !told);
        }
    }
}

/// Whether the position `j` is explicit and its declared type is the position `k` itself. Not under a face: where that never holds, nothing is read.
fn is_the_type_of(
    ts: &Terms,
    (telescope, types): (&[Position], &[TmId]),
    k: usize,
    j: usize,
) -> bool {
    matches!(telescope.get(j), Some(Position::Explicit))
        && matches!(types.get(j).map(|a| ts.get(*a)), Some(Tm::Var(i)) if i.0 as usize == j - k - 1)
        && !(types[..j].iter()).any(|a| matches!(ts.get(*a), Tm::PrfType(_)))
}

/// A variable whose name does not say which it is ([`Walk::vague`]).
struct Vague {
    node: usize,
    /// its place among the names, if a binder in view answers to it
    place: Option<usize>,
    /// it is no variable of the scope and no binder of the text that shows its type
    untyped: bool,
    /// [`crate::show::Syntax::Surface`] writes it ([`Walk::not_written`])
    written: bool,
}

impl Walk<'_, '_> {
    fn add(&mut self, node: Node) -> NodeId {
        let id = NodeId(u32::try_from(self.nodes.len()).expect("a term of fewer than 2^32 nodes"));
        // (a name may be the empty string, and then a bare use of it writes nothing)
        let writes = match &node {
            Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => !r.name.is_empty(),
            Node::Def(Item::Known(r), _) | Node::PathCon(Item::Known(r), _) => !r.name.is_empty(),
            Node::Con(Item::Known(r), args) => !r.name.is_empty() || !args.is_empty(),
            Node::Lit(text) | Node::TooLong(text) => !text.is_empty(),
            // (written out, the zero is a bare use of its name)
            Node::Numeral(digits, items) => {
                &**digits != "0" || !matches!(&items[0], Item::Known(r) if r.name.is_empty())
            }
            Node::Cut | Node::Uncopied | Node::Sibling(..) => false,
            _ => true,
        };
        // (a literal is written whole, in every syntax: it has put as many bytes into the text as it is long)
        // (Of an item's name half is counted, to leave room for what is copied and not written after all; one byte where that is to be expected.)
        let wrote = match &node {
            Node::Lit(text) => text.len(),
            _ if self.in_what_is_left_out || self.perhaps_left_out => 1,
            Node::Def(Item::Known(r), _) | Node::Con(Item::Known(r), _) => 1 + r.text().len() / 2,
            Node::DataTy(r, _) | Node::RecordTy(r, _) => 1 + r.text().len() / 2,
            _ => 1,
        };
        (self.always_shown).extend(always_shown(&node).then_some(self.nodes.len()));
        self.nodes.push(node);
        if let (Some(left), true) = (&mut self.left, writes) {
            *left = left.saturating_sub(wrote);
        }
        id
    }

    /// The places of the nodes from `first` on and before `end` that are [`always_shown`].
    fn always_shown_between(&self, first: usize, end: usize) -> &[usize] {
        let before = |place: usize| self.always_shown.partition_point(|it| *it < place);
        &self.always_shown[before(first)..before(end)]
    }

    /// Whether no node from `first` on is [`always_shown`].
    fn none_always_shown_since(&self, first: usize) -> bool {
        self.always_shown.last().is_none_or(|it| *it < first)
    }

    fn fresh(&self, taken: &mut Names, x: Name) -> Arc<str> {
        self.fresh_like(taken, self.ts.name_str(x))
    }

    /// A name like `base` for a binder: one that nothing taken uses ([`Names::fresh`]), and that is no part of an operator's name where the text is
    /// shown ([`Copier::knowing_the_parts_of_operators`]), nor of a variable's in view that is an operator.
    fn fresh_like(&self, taken: &mut Names, base: Arc<str>) -> Arc<str> {
        self.fresh_but(taken, base, &|_| false)
    }

    /// Whether a variable in view is itself an operator, `◌x◌`, and `name` one of its parts: under it `x` is read as the part. Asked only where the
    /// parts of operators count at all.
    fn is_a_part_of_a_variable(&self, names: &Names, name: &str) -> bool {
        self.of.parts_named.is_some()
            && (names.holed_from(self.floor))
                .any(|v| crate::atoms::alternates(v) && crate::atoms::atoms(v).any(|p| p == name))
    }

    /// [`Self::fresh_like`], and none of which `refused` says yes.
    fn fresh_but(
        &self,
        names: &mut Names,
        base: Arc<str>,
        refused: &dyn Fn(&str) -> bool,
    ) -> Arc<str> {
        let refused = |name: &str| {
            refused(name)
                || (self.of.parts_named.as_ref()).is_some_and(|part| part(name))
                || (self.lent()).any(|o| o.name.split_once('.').is_some_and(|it| it.0 == name))
        };
        // (Only in surface text, which is where `parts_named` is set: a name of antt's own making, `h.@elim`, would be refused.)
        let base = match self.of.parts_named.is_some() && base.contains('.') {
            true => "f".into(),
            false => base,
        };
        let mut passed_over = Vec::new();
        let name = loop {
            let name = names.fresh(base.clone());
            if !refused(&name) && !self.is_a_part_of_a_variable(names, &name) {
                break name;
            }
            names.reserve_quiet(&name);
            passed_over.push(name);
        };
        for name in passed_over {
            names.unreserve_quiet(&name);
        }
        name
    }

    /// `t` is the outermost application of a spine. If its head is an eliminator that is applied at least up to its scrutinee, and one can write that
    /// as `elim e as P [ … ]`, its shape is noted in `elims_open`, and the λs that its cases' patterns name in `case_binders`. Over a signature of several sorts that is `as P Q`, with the cases of every sort, or the short form, with one sort's motive and cases alone. Each method
    /// is a λ over its constructor's fields and their hypotheses: [`Self::go`] has seen to that ([`Self::with_what_its_cases_name_bound`]). Not where an implicit field is
    /// recursive and its hypothesis is used: there is no pattern for that. A function of its own, never inlined, as [`Self::implicits`] is.
    ///
    /// A path constructor's method that is a path, and no abstraction over the last of its dimensions, is written applied to them: antt makes such
    /// a method for a case that nobody wrote because a field's type is empty, `λ a. elim a as (λ x. Path B t f) [ ]`. The pattern gives each
    /// such dimension a name that is kept from every binder until the eliminator is copied ([`Self::close_an_elim`]).
    #[inline(never)]
    fn open_an_elim(&mut self, names: &mut Names, t: TmId) -> Option<()> {
        let mut kept = Vec::new();
        let opened = self.open_an_elim_keeping(names, t, &mut kept);
        if opened.is_none() {
            kept.iter().for_each(|x| names.unreserve_quiet(x));
        }
        opened
    }

    /// Gives back `copied`, the copy of what the eliminator's application `t` matches on. Where [`Self::lacks_its_type`] says so, it stands under a typed `let` in the surface's syntax:
    /// `elim (let x : List Bool = [] in x) as …`.
    #[inline(never)]
    fn with_its_type_stated(&mut self, names: &mut Names, t: TmId, copied: NodeId) -> NodeId {
        let ts = self.ts;
        let (mut head, mut spine) = (t, Vec::new());
        while let Tm::App(f, u) = ts.get(head) {
            spine.push(u);
            head = f;
        }
        let (true, Tm::Elim(sort, levels)) = (self.lacks_its_type(spine[0], copied), ts.get(head))
        else {
            return copied;
        };
        let d = self.of.items.data(sort.data).expect("its `elim` is open");
        let parameters = spine.iter().rev().take(d.nparams());
        let indices = (spine[1..=d.sorts[sort.sort as usize].nindices as usize].iter()).rev();
        // (the eliminator's last level is its motives')
        let its_own = 0..levels.len().saturating_sub(1);
        let levels: Vec<_> = its_own.map(|k| ts.level_arg_id(levels, k)).collect();
        let former = ts.add(Tm::DataTy(sort, ts.level_args(&levels)));
        let ty = (parameters.chain(indices)).fold(former, |f, u| ts.add(Tm::App(f, *u)));
        // (not by a type that cannot be pasted: now and then antt finds the parameter all the same, as a `module _` block's variable or a unit record)
        let unwritable = |i: &u32| {
            let position = names.len().saturating_sub(1 + *i as usize);
            (self.floor..self.given).contains(&position)
                && self.written.cannot_be_written(position - self.floor)
        };
        if free_indices(ts, ty).0.iter().any(unwritable) {
            return copied;
        }
        // (It is copied after the value and printed before it. It is not counted in the size cap: its arguments were counted in `t`, where the surface's syntax does not write them.)
        let room = self.left;
        let (x, ty) = (self.fresh_like(names, "x".into()), self.go(names, ty));
        self.left = room;
        let stated = self.add(Node::The(ty, copied, x));
        self.add(Node::Parted(stated, copied))
    }

    /// Whether `copied`, the copy of `u`, is a numeral, a literal, or a constructor's value with a parameter of which its text tells nothing. Levels count only if there is no parameter.
    fn lacks_its_type(&self, u: TmId, copied: NodeId) -> bool {
        let ts = self.ts;
        let (c, args, fields) = match (ts.get(u), &self.nodes[copied.0 as usize]) {
            (_, Node::Lit(_) | Node::Numeral(..)) => return true,
            (Tm::Con(c, args), Node::Con(_, fields)) if args.len() == fields.len() => {
                (c, args, fields)
            }
            _ => return false,
        };
        let Some(d) = self.of.items.data(c.data) else {
            return false;
        };
        let (con, n) = (d.con(c), d.nparams());
        let tells = |k: &usize| !self.tells_nothing(ts.arg(args, *k), fields[*k]);
        let telling: Vec<usize> = (0..args.len()).filter(tells).collect();
        let by_a_field = |p: usize, k: usize| {
            con.kinds[k] != antt_terms::data::FieldKind::Ext
                || occurs(ts, ts.field(con.fields, k).1, (n + k - 1 - p) as u32)
        };
        let by_a_parameter = |p, q| occurs(ts, ts.field(d.params, q).1, (q - 1 - p) as u32);
        let told = |p: usize| {
            telling.iter().any(|k| by_a_field(p, *k)) || (p + 1..n).any(|q| by_a_parameter(p, q))
        };
        !(0..n).all(told) || (n == 0 && d.level_params > 0 && telling.is_empty())
    }

    /// Whether `copied`, the copy of `u`, tells nothing of the type against which it is read: it is made of numerals, literals, records, and constructors of types that have parameters and no
    /// index; or it is left out.
    fn tells_nothing(&self, u: TmId, copied: NodeId) -> bool {
        let (ts, mut todo) = (self.ts, vec![(u, copied)]);
        let open = |c: ConRef| {
            (self.of.items.data(c.data))
                .is_some_and(|d| d.nparams() > 0 && d.sorts[d.con(c).sort as usize].nindices == 0)
        };
        while let Some((u, copied)) = todo.pop() {
            match (ts.get(u), &self.nodes[copied.0 as usize]) {
                (_, Node::Lit(_) | Node::Numeral(..) | Node::Implicit(_, _, true)) => {}
                (_, Node::Implicit(_, copied, false)) => todo.push((u, *copied)),
                (Tm::Rec(its), Node::Rec(fields)) if its.len() == fields.len() => {
                    todo.extend((0..its.len()).map(|k| (ts.field(its, k).1, fields[k].1)));
                }
                (Tm::Con(c, args), Node::Con(_, fields))
                    if args.len() == fields.len() && open(c) =>
                {
                    todo.extend((0..args.len()).map(|k| (ts.arg(args, k), fields[k])));
                }
                _ => return false,
            }
        }
        true
    }

    /// Whether `motive` is `λ x₁ … xₙ. Prim.Unit {κ}`. Which `κ` is not looked at: every motive of one eliminator lands in the same universe, and antt has no
    /// cumulativity, so it is the level that antt would choose again. (No user's record has that name: antt refuses a library or a file named `Prim`.)
    fn is_the_constant_unit(&self, mut motive: TmId, n: usize) -> bool {
        for _ in 0..n {
            let Tm::Lam(_, body) = self.ts.get(motive) else {
                return false;
            };
            motive = body;
        }
        matches!(self.ts.get(motive), Tm::RecordTy(r, _)
            if self.of.items.record(r).is_some_and(|unit| &*unit.name == "Prim.Unit"))
    }

    /// The eliminator of `shape` has been copied: the names that its patterns give to dimensions which no method binds are free again.
    fn close_an_elim(names: &mut Names, shape: &crate::show::ElimShape) {
        for binder in shape.cases.iter().flat_map(|case| &case.binders) {
            if let crate::show::CaseBinder::Applied(x) = binder {
                names.unreserve_quiet(x);
            }
        }
    }

    /// [`Self::open_an_elim`]. `kept`: the names that it has taken so far.
    fn open_an_elim_keeping(
        &mut self,
        names: &mut Names,
        t: TmId,
        kept: &mut Vec<Arc<str>>,
    ) -> Option<()> {
        use crate::show::{CaseBinder, ElimCase, ElimShape};
        self.of.items_named.as_ref()?;
        let ts = self.ts;
        let (mut head, mut spine) = (t, Vec::new());
        while let Tm::App(f, u) = ts.get(head) {
            spine.push((head, u));
            head = f;
        }
        let Tm::Elim(sort, _) = ts.get(head) else {
            return None;
        };
        spine.reverse();
        let d = self.of.items.data(sort.data)?;
        let (parameters, indices) = (
            d.nparams(),
            d.sorts.get(sort.sort as usize)?.nindices as usize,
        );
        // (a motive for each sort of the block, then a method for each constructor of every sort)
        let motives = d.sorts.len();
        let needs = parameters + motives + d.cons.len() + indices + 1;
        if spine.len() < needs {
            return None;
        }
        // A method's type hangs on the parameters and the motives, and a path constructor's also on the methods before it, which are written. The
        // motives are written, and the type of the scrutinee gives the parameters. So where the text fixes every motive and that type, it fixes
        // the types of what a case binds, and the type that the case's body is checked against.
        let scrutinee = spine[needs - 1].1;
        let typed = self.of.by_place
            && self.synthesizes(names, scrutinee)
            && self.fixed_as_a_term(names, scrutinee)
            && (spine[parameters..parameters + motives].iter())
                .all(|(_, motive)| self.fixed_as_a_term(names, *motive));
        let (mut cases, mut binds) = (Vec::with_capacity(d.cons.len()), Vec::new());
        // Whether nothing is computed at the other types of the block: each one's motive is the constant `Prim.Unit`, each of their cases is `record {}`, and
        // no case of this type mentions the hypothesis of a field of another. That is what antt makes of an `elim` with one motive and this type's cases
        // alone, so that shorter form is written.
        let mut alone = motives > 1
            && (spine[parameters..parameters + motives].iter().enumerate()).all(
                |(j, (_, motive))| {
                    j == sort.sort as usize
                        || self.is_the_constant_unit(*motive, d.sorts[j].nindices as usize + 1)
                },
            );
        // (methods stand in the order of the constructors' declaration)
        for (k, con) in d.cons.iter().enumerate() {
            let c = ConRef {
                data: sort.data,
                con: k as u32,
            };
            let positions = (self.of.telescopes.as_ref()).and_then(|of| of(Referent::Con(c)));
            // (the second: which of them are hypotheses of fields of another type of the block)
            let (mut binders, mut of_another_type) = (Vec::new(), Vec::new());
            for (f, kind) in con.kinds.iter().enumerate() {
                let implicit = match positions.as_ref().and_then(|p| p.get(f)) {
                    Some(Position::Implicit { name, .. }) => Some(name.clone()),
                    _ => None,
                };
                let hidden = implicit.is_some();
                binders.push((CaseBinder::Field(implicit), hidden));
                if let antt_terms::data::FieldKind::Rec { sort: of, .. } = kind {
                    if *of != sort.sort {
                        of_another_type.push(binders.len());
                    }
                    binders.push((CaseBinder::Hypothesis(false), hidden));
                }
            }
            let fields = binders.len();
            binders.extend((0..con.dims).map(|_| (CaseBinder::Dimension, false)));
            // the method: a λ for each, of the binder's kind
            let method = spine.get(parameters + motives + k)?.1;
            let (mut body, mut at_the_dimensions) = (method, method);
            // what stands directly under each of those λs
            let mut under = Vec::with_capacity(binders.len());
            // how many of them the method binds
            let mut bound = binders.len();
            for (at, (binder, _)) in binders.iter().enumerate() {
                if at == fields {
                    at_the_dimensions = body;
                }
                body = match (binder, ts.get(body)) {
                    (CaseBinder::Dimension, Tm::ExtLam(_, b)) => b,
                    (CaseBinder::Dimension, _) => {
                        bound = at;
                        break;
                    }
                    (_, Tm::Lam(_, b)) => b,
                    // (not met: every method was η-expanded before the walk came here)
                    _ => return None,
                };
                under.push(body);
            }
            if bound > fields {
                binds.push((at_the_dimensions, bound - fields, typed));
            }
            for (binder, _) in &mut binders[bound..] {
                let x = self.fresh_in_a_pattern_like(names, "i".into());
                names.reserve_quiet(&x);
                kept.push(x.clone());
                *binder = CaseBinder::Applied(x);
            }
            // (a case that binds nothing may still begin with λs, whose types the motive gives)
            let begins_with_a_lambda = matches!(
                ts.get(method),
                Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::ExtLam(..)
            );
            if fields > 0 || (typed && binders.is_empty() && begins_with_a_lambda) {
                binds.push((method, fields, typed));
            }
            let n = bound;
            let mut made = Vec::with_capacity(binders.len());
            for (at, (binder, hidden)) in binders.into_iter().enumerate() {
                made.push(match binder {
                    CaseBinder::Hypothesis(_) => {
                        let used = self.free.mentions_the_nearest(ts, under[at]);
                        if used && hidden {
                            return None;
                        }
                        alone &= !used || !of_another_type.contains(&at);
                        CaseBinder::Hypothesis(used)
                    }
                    CaseBinder::Field(Some(x))
                        if x.has_no_name() && self.free.mentions_the_nearest(ts, under[at]) =>
                    {
                        return None;
                    }
                    other => other,
                });
            }
            alone &= con.sort == sort.sort
                || (n == made.len()
                    && matches!(ts.get(body), Tm::Rec(fields) if fields.is_empty()));
            cases.push(ElimCase {
                constructor: self.con(c, names),
                binders: made,
            });
        }
        // (what follows the scrutinee is applied to the `elim`)
        let alone = alone.then(|| {
            let own = |k: &usize| d.cons[*k].sort == sort.sort;
            (sort.sort as usize, (0..d.cons.len()).filter(own).collect())
        });
        let shape = ElimShape {
            parameters,
            motives,
            cases,
            indices,
            alone,
        };
        self.elims_open.push((spine[needs - 1].0, Arc::new(shape)));
        self.case_binders.extend(binds);
        Some(())
    }

    /// Whether `f u` is a metavariable's application to what a text does better without: a variable of the scope that no text can name ([`Variables::cannot_be_written`]); and, in a text
    /// that is pasted back, what is written as a λ, which has no type there, or a term that holds another blank, which nothing there decides. antt reads the whole as the blank alone.
    fn is_left_out_of_a_blanks_arguments(&mut self, names: &Names, f: TmId, u: TmId) -> bool {
        let of_a_blank = |ts: &Terms| {
            let mut head = f;
            while let Tm::App(g, _) = ts.get(head) {
                head = g;
            }
            matches!(ts.get(head), Tm::Meta(m) if m != antt_terms::quote::LEFT_OUT)
        };
        let written_as_a_lambda = || self.with_its_implicit_bound(names.len(), u).is_some();
        match self.ts.get(u) {
            // (asked first: it is seldom so, and the way down to the head is as long as the spine)
            Tm::Var(i) => {
                let unnamed = (names.len().checked_sub(1 + i.0 as usize)).is_some_and(|k| {
                    (self.floor..self.given).contains(&k)
                        && self.written.cannot_be_written(k - self.floor)
                });
                (unnamed || self.of.whole_levels_blank && written_as_a_lambda())
                    && of_a_blank(self.ts)
            }
            argument => {
                self.of.whole_levels_blank
                    && of_a_blank(self.ts)
                    && (matches!(argument, Tm::Lam(..) | Tm::ILam(..) | Tm::ExtLam(..))
                        || written_as_a_lambda()
                        || self.weigh(u).always_shown)
            }
        }
    }

    /// Whether `word`, a name of the prelude that antt writes bare, means something else under `names`: a variable, a label or a
    /// `where`-bound function is spelled so, or an item ([`Copier::knowing_what_hides_the_prelude`]). Or it is read as no name at all: it is
    /// a part of the name of an operator in scope ([`Copier::knowing_the_parts_of_operators`]), or of a variable in view that is one.
    fn is_hidden_from_the_prelude(&self, names: &Names, word: &str) -> bool {
        // (from the floor on stand the variables; before it, names that are kept: for instance of the items which the term mentions)
        names.held_from(word, self.floor) > 0
            || (self.of.hiders.iter().chain(self.hidden)).any(|h| **h == *word)
            || (self.of.hides_the_prelude.as_ref()).is_some_and(|hides| hides(word))
            || (self.of.parts_named.as_ref()).is_some_and(|part| part(word))
            || self.is_a_part_of_a_variable(names, word)
    }

    /// The word of the node that is made next is written behind `Prim`, and that behind `package` if it is hidden too.
    fn goes_behind_prim(&mut self, names: &Names) {
        self.is_behind_prim(names, NodeId(self.nodes.len() as u32));
    }

    /// [`Self::goes_behind_prim`], of `node`.
    fn is_behind_prim(&mut self, names: &Names, node: NodeId) {
        let hidden = names.held_from("Prim", self.floor) > 0
            || (self.of.hiders.iter().chain(self.hidden)).any(|h| &**h == "Prim")
            || (self.of.hides_a_library.as_ref()).is_some_and(|hides| hides("Prim"));
        self.behind_prim.push((node, hidden));
    }

    /// A name for a binder that a case's pattern names: [`Self::fresh`]'s, but none that a pattern reads as an item where the text is shown.
    fn fresh_in_a_pattern(&self, names: &mut Names, x: Name) -> Arc<str> {
        self.fresh_in_a_pattern_like(names, self.ts.name_str(x))
    }

    /// [`Self::fresh_in_a_pattern`] for a binder that has no name yet: one like `base`.
    fn fresh_in_a_pattern_like(&self, names: &mut Names, base: Arc<str>) -> Arc<str> {
        match &self.of.items_named {
            Some(named) => self.fresh_but(names, base, &|name| named(name)),
            None => self.fresh_like(names, base),
        }
    }

    /// Of an eliminator of `shape` whose copy up to its last index is `f`: whether what the surface form leaves out, the levels, the parameters and
    /// the indices, holds nothing that is always shown ([`always_shown`]): a message's legend may speak of a metavariable there. A text that is pasted back leaves one out. (A node's
    /// subterms are made before it, so an argument's nodes are those after the application before it.)
    fn nothing_always_shown_is_left_out(&self, shape: &crate::show::ElimShape, f: NodeId) -> bool {
        // the applications, the last first, each with its argument
        let (mut chain, mut head) = (Vec::new(), f);
        while let Node::App(g, u) = &self.nodes[head.0 as usize] {
            chain.push((head, *u));
            head = *g;
        }
        chain.reverse();
        let always_shown = |node: &Node| match self.of.whole_levels_blank {
            true => matches!(node, Node::Cut),
            false => always_shown(node),
        };
        // (the motives and the methods are written)
        let written = shape.parameters..shape.parameters + shape.motives + shape.cases.len();
        let mut before = head;
        for (k, (app, u)) in chain.into_iter().enumerate() {
            let places = self.always_shown_between(before.0 as usize + 1, u.0 as usize + 1);
            if !written.contains(&k) && places.iter().any(|it| always_shown(&self.nodes[*it])) {
                return false;
            }
            before = app;
        }
        !always_shown(&self.nodes[head.0 as usize])
    }

    /// Whether the argument at the position `at` of `head` is a parameter or an index of an eliminator, or a parameter of a path constructor.
    #[inline(never)]
    fn the_type_may_tell(&self, head: TmId, at: usize) -> bool {
        match self.ts.get(head) {
            Tm::Elim(sort, _) => (self.of.items.data(sort.data)).is_some_and(|d| {
                let indices = d.elim_shared()
                    ..d.elim_shared() + d.sorts[sort.sort as usize].nindices as usize;
                at < d.nparams() || indices.contains(&at)
            }),
            Tm::PathCon(c, _) => (self.of.items.data(c.data)).is_some_and(|d| at < d.nparams()),
            _ => false,
        }
    }

    /// Of each argument of the spine `t`, an application: [`Marked`] ([`Copier::knowing_implicits`]). Empty if the head has no
    /// implicit position. A function of its own, never inlined: [`Self::go`]'s frame is paid once for each level of a term.
    #[inline(never)]
    fn implicits(&self, names: &Names, t: TmId, fixed: bool) -> std::rc::Rc<[Marked]> {
        let ts = self.ts;
        let (mut head, mut args) = (t, Vec::new());
        while let Tm::App(f, u) = ts.get(head) {
            args.push(u);
            head = f;
        }
        args.reverse();
        if let Tm::PathCon(c, _) = ts.get(head) {
            // (the kernel applies one to its type's parameters, then to its fields, then to its dimensions)
            let mut marked = self.fields_marked(names, c, &args, &Cell::new(CALLS_THAT_WAIT));
            let parameters = self.of.items.data(c.data).map_or(0, |d| d.nparams());
            marked.iter_mut().take(parameters).for_each(|it| *it = None);
            return marked.into();
        }
        match self.item_at_the_head(names.len(), head) {
            Some((item, declared, skip)) => {
                let asked = (&|_| false) as &dyn Fn(usize) -> bool;
                let asked = (asked, &Cell::new(CALLS_THAT_WAIT));
                self.implicits_of(names, (item, fixed), declared, skip, &args, asked)
            }
            None => [].into(),
        }
    }

    /// What `head` names, its declared type, and how many positions of its telescope come before the first argument of a spine. `open`: how many names it stands under.
    fn item_at_the_head(&self, open: usize, head: TmId) -> Option<(Referent, Option<TmId>, usize)> {
        Some(match self.ts.get(head) {
            Tm::Def(d, _) => (Referent::Def(d), self.of.items.def(d).map(|def| def.ty), 0),
            Tm::DataTy(s, _) => {
                let sort = (self.of.items.data(s.data)).and_then(|d| d.sorts.get(s.sort as usize));
                (Referent::Sort(s), sort.map(|it| it.formation_ty), 0)
            }
            Tm::RecordTy(r, _) => {
                let record = self.of.items.record(r);
                (Referent::Record(r), record.map(|it| it.formation_ty), 0)
            }
            Tm::Var(i) => {
                // (a local function's position is counted down from the greatest)
                let local = self.local_functions.iter().position(|it| it.0 == head);
                let position = (local.map(|k| usize::MAX - k))
                    .or_else(|| open.checked_sub(1 + i.0 as usize))?;
                (Referent::Variable(position), None, 0)
            }
            Tm::Proj(r, f) => {
                let (record, k, ty, parameters) = self.field_of(open, r, f)?;
                (Referent::Field(record, k), Some(ty), parameters + 1)
            }
            _ => return None,
        })
    }

    fn telescope_of(&self, item: Referent) -> Option<Arc<[Position]>> {
        match item {
            Referent::Variable(at) if let Some(it) = self.local_functions.get(usize::MAX - at) => {
                it.1.1.clone()
            }
            // (a variable's telescope comes from this copy's [`Variables`], and only a variable of the caller's scope has one)
            Referent::Variable(position) => (self.floor..self.given)
                .contains(&position)
                .then(|| self.written.telescope(position - self.floor))
                .flatten(),
            _ => (self.of.telescopes.as_ref()).and_then(|of| of(item)),
        }
    }

    /// `t` η-expanded once, if it is a call that stops just before a `{x}` or a `⦃x⦄`. As it is, antt would fill that argument in, and read another term. Never inlined: [`Self::go`] recurses.
    #[inline(never)]
    fn with_its_implicit_bound(&self, open: usize, t: TmId) -> Option<TmId> {
        let ts = self.ts;
        let (mut head, mut given) = (t, 0usize);
        while let Tm::App(f, _) = ts.get(head) {
            (head, given) = (f, given + 1);
        }
        // (a name that is shown alone stands for the item: a lemma that a tactic tried, say; and antt looks up no index in the line of a `tcoe`)
        if given == 0 && Some(t) == self.alone || Some(t) == self.family_of_a_tcoe {
            return None;
        }
        let (item, next) = match ts.get(head) {
            // (its telescope begins after its data type's parameters)
            Tm::PathCon(c, _) => {
                let parameters = self.of.items.data(c.data)?.nparams();
                (Referent::Con(c), given.checked_sub(parameters)?)
            }
            _ => {
                let (item, _, skip) = self.item_at_the_head(open, head)?;
                (item, skip + given)
            }
        };
        match self.telescope_of(item)?.get(next)? {
            // (a lemma that a tactic's list gives its first arguments is shown alone too, as it was written)
            Position::Implicit { name, .. } if name.instance || Some(t) != self.alone => {
                let variable = Tm::Var(antt_terms::syntax::Ix(0));
                Some(ts.add(Tm::Lam(ts.name("x"), self.under_a_new_binder(t, variable))))
            }
            _ => None,
        }
    }

    /// Whether antt reads `u` only once it knows the type that is expected of it, and waits for that: a literal, or a call that has its type from its place.
    fn waits(&self, names: Option<&Names>, u: TmId, left: &Cell<u32>) -> bool {
        match self.ts.get(u) {
            Tm::Lit(_) => true,
            Tm::Con(c, _) => {
                let data = self.of.items.data(c.data);
                data.is_some_and(|d| unary_shape(d).is_some())
                    && !self.is_shared(c)
                    && !self.states_its_type(c, u)
            }
            _ => self.wants_its_place_within(names, u, left),
        }
    }

    /// Whether `u` is shown as a call with an implicit argument that only its place can tell ([`Self::told_by_its_place`]).
    fn wants_its_place(&self, names: &Names, u: TmId) -> bool {
        self.wants_its_place_within(Some(names), u, &Cell::new(CALLS_THAT_WAIT))
    }

    /// With no `names` an eliminator cannot be read as a call, and may be such a one.
    fn wants_its_place_within(&self, names: Option<&Names>, u: TmId, left: &Cell<u32>) -> bool {
        let (mut head, mut args) = (u, Vec::new());
        while let (true, Tm::App(f, a)) = (self.of.by_place, self.ts.get(head)) {
            args.push(a);
            head = f;
        }
        args.reverse();
        let call = match self.ts.get(head) {
            _ if args.is_empty() => None,
            Tm::Def(d, _) => Some((d, args)),
            Tm::Elim(..) if names.is_none() => return true,
            Tm::Elim(..) => {
                (names.and_then(|names| self.call_meant(names, u))).and_then(|(call, _)| {
                    let here = |arg: &Option<ShownArg>| {
                        Some(arg.as_ref().filter(|arg| arg.beneath == 0)?.body)
                    };
                    Some((call.def, call.args.iter().map(here).collect::<Option<_>>()?))
                })
            }
            _ => None,
        };
        call.is_some_and(|(d, args)| self.told_by_its_place(names, (d, &args), left).is_some())
    }

    /// The implicit position of `d` that is the whole type of the call at `args`, and otherwise only of arguments that wait for it, one at least: the `A` of
    /// `if b then 1 else 0`. Where the text fixes the type that is expected of the call, that tells it.
    fn told_by_its_place(
        &self,
        names: Option<&Names>,
        (d, args): (DefId, &[TmId]),
        left: &Cell<u32>,
    ) -> Option<usize> {
        left.set(left.get().checked_sub(1)?);
        let ts = self.ts;
        let (mut types, mut rest) = (Vec::new(), self.of.items.def(d)?.ty);
        if let Tm::SubTy(a, _, _) = ts.get(rest) {
            rest = a;
        }
        while let (true, Tm::Pi(_, a, b)) = (types.len() < args.len(), ts.get(rest)) {
            types.push(a);
            rest = b;
        }
        let (true, Tm::Var(i)) = (types.len() == args.len(), ts.get(rest)) else {
            return None;
        };
        let k = args.len().checked_sub(1 + i.0 as usize)?;
        let telescope = self.of.telescopes.as_ref()?(Referent::Def(d))?;
        let mut of_it = (k + 1..args.len())
            .filter(|j| occurs(ts, types[*j], (j - k - 1) as u32))
            .peekable();
        let waits =
            |j| is_the_type_of(ts, (&telescope, &types), k, j) && self.waits(names, args[j], left);
        (matches!(telescope.get(k), Some(Position::Implicit { name, .. }) if !name.instance)
            && of_it.peek().is_some()
            && of_it.all(waits))
        .then_some(k)
    }

    /// [`Self::implicits`] of a spine whose head is `item`, of the type `declared`, and whose arguments are `args`. `skip`: how many positions
    /// of the telescope come before the first of them. `mute`: which of them are asked nothing, and so tell nothing. `left`: how many more constructors' values may be looked into.
    fn implicits_of(
        &self,
        names: &Names,
        (item, fixed): (Referent, bool),
        declared: Option<TmId>,
        skip: usize,
        args: &[TmId],
        (mute, left): (&dyn Fn(usize) -> bool, &Cell<u32>),
    ) -> std::rc::Rc<[Marked]> {
        let ts = self.ts;
        let Some(telescope) = self.telescope_of(item) else {
            return [].into();
        };
        let telescope = telescope.get(skip..).unwrap_or(&[]);
        let types = domains(ts, declared);
        let of = |j: usize| types.get(j).copied();
        // (a call's arguments were unfolded already, by [`Self::with_its_arguments_as_shown`]; a constructor's fields were not)
        let fields = matches!(item, Referent::ConOfParameters(_));
        // (a recursive call's unwritten argument is read off the patterns, unless a variable or a call forces it)
        let in_hand = matches!(item, Referent::Variable(_));
        let has_fields = |u| matches!(ts.get(u), Tm::Con(c, _) if !self.states_its_type(c, u));
        let tells = asked_once(args.len(), |j| {
            !mute(j)
                && (!fields || self.is_shown_as_it_is(names, args[j]))
                && !(in_hand && has_fields(args[j]))
                && self.tells_within(names, args[j], of(j), left)
        });
        let looked_up = |j: usize| !mute(j) && self.is_looked_up(names, args[j], of(j));
        let can_wait = |j: usize| !mute(j) && self.can_wait(names, args[j]);
        let asked: [&dyn Fn(usize) -> bool; 3] = [&tells, &can_wait, &looked_up];
        let mut marked = implicits_told(ts, telescope, &types, args.len(), asked);
        if let (true, Referent::Def(d)) = (fixed && !(0..args.len()).any(mute), item)
            && let Some(k) =
                self.told_by_its_place(Some(names), (d, args), &Cell::new(CALLS_THAT_WAIT))
            && let Some((_, told)) = &mut marked[k]
        {
            *told = true;
        }
        if let Some(reader) = self.of.reader.filter(|_| self.of.notes_sites.get()) {
            let mut spine = std::hash::DefaultHasher::new();
            (item, Vec::from_iter(args.iter().map(|u| reader.number(*u)))).hash(&mut spine);
            let spine = spine.finish();
            self.last_spine.set(spine);
            let writes = self.of.in_braces.borrow();
            for (mark, k) in marked.iter_mut().zip(0..) {
                if let Some((x, told)) = mark.as_mut().filter(|_| !mute(k as usize)) {
                    let mut site = (spine, k);
                    if x.instance {
                        site = (reader.number(args[k as usize]), AN_INSTANCE);
                        let mut head = args[k as usize];
                        while let Tm::App(f, _) = ts.get(head) {
                            head = f;
                        }
                        let head = if let Tm::Def(d, _) = ts.get(head) {
                            Some(d)
                        } else {
                            None
                        };
                        (self.instance_at.borrow_mut()).insert((spine, k), (site, head));
                    }
                    *told = match (&*writes, x.instance) {
                        (Writes(Braces::These(these), _), false) => !these.contains(&site),
                        (Writes(_, Some(these)), true) => *told || !these.contains(&site),
                        (Writes(Braces::All, _), false) => false,
                        _ => *told,
                    };
                }
            }
        }
        // (`record {}` is the one element of its type, and antt puts it in by itself)
        for (mark, u) in marked.iter_mut().zip(args) {
            if let (Some((_, told)), Tm::Rec(fields)) = (mark, ts.get(*u)) {
                *told |= fields.is_empty();
            }
        }
        written_before_a_namesake(&mut marked, &|k| ts.get(args[k]) == Tm::Prf);
        marked.into()
    }

    /// Whether `u`, at a position in `⦃ ⦄` of the declared type `a`, is left out: the look-up finds it again, or it is an instance variable that no text can name. That one is
    /// found again too, or the text is refused. A cubical subtype counts as its base. (A head that is a variable has no declared type.)
    fn is_looked_up(&self, names: &Names, mut u: TmId, a: Option<TmId>) -> bool {
        while let Tm::InS(it) | Tm::OutS(it) = self.ts.get(u) {
            u = it;
        }
        let found = |it| {
            self.written.is_found_again(&it)
                && (self.faces_on_the_scope == 0 || !self.written.faces_bear_on_instances())
                && !self.binds_an_instance_around()
        };
        let left_out = match self.ts.get(u) {
            Tm::Var(i) => (names.len().checked_sub(1 + i.0 as usize))
                .filter(|k| (self.floor..self.given).contains(k))
                .map(|k| k - self.floor)
                .is_some_and(|level| {
                    self.written.is_an_instance(level)
                        && (self.written.cannot_be_written(level)
                            || found((Vec::new(), Referent::Variable(level))))
                }),
            Tm::Def(d, _) => found((Vec::new(), Referent::Def(d))),
            Tm::App(..) => (self.calls_over_an_instance(names, u))
                .is_some_and(|it| found((Vec::new(), it.1)) && found(it)),
            _ => false,
        };
        if !left_out {
            return false;
        }
        let Some(mut a) = a else {
            return true;
        };
        let mut shorthands = 0;
        loop {
            a = match self.ts.get(a) {
                Tm::Pi(_, _, rest) | Tm::Lam(_, rest) | Tm::App(rest, _) => rest,
                Tm::SubTy(rest, ..) => rest,
                Tm::RecordTy(..) | Tm::DataTy(..) | Tm::Ext(..) => return true,
                Tm::Def(d, _) if shorthands < FIELDS_DEEP => {
                    shorthands += 1;
                    match (self.of.definitions.as_ref()).and_then(|read| read(d, Part::Body)) {
                        Some(body) => body,
                        None => return false,
                    }
                }
                _ => return false,
            };
        }
    }

    /// If `u` is a call with all its arguments, and its first instance argument is such a call again, a definition or a variable of the scope: the definitions called, the outermost first, and that last definition or variable.
    fn calls_over_an_instance(&self, names: &Names, mut u: TmId) -> Option<Found> {
        let mut calls = Vec::new();
        loop {
            let mut arguments = Vec::new();
            while let Tm::App(f, x) = self.ts.get(u) {
                arguments.push(x);
                u = f;
            }
            match (self.ts.get(u), arguments.len()) {
                (Tm::Def(d, _), 0) => return Some((calls, Referent::Def(d))),
                (Tm::Var(i), 0) => {
                    let k = names.len().checked_sub(1 + i.0 as usize)?;
                    let level = k.checked_sub(self.floor).filter(|_| k < self.given)?;
                    return Some((calls, Referent::Variable(level)));
                }
                (Tm::Def(d, _), given) => {
                    let all = self.telescope_of(Referent::Def(d))?;
                    let instance = |it: &Position| matches!(it, Position::Implicit { name, .. } if name.instance);
                    (all.len() == given).then_some(())?;
                    u = arguments[given - 1 - all.iter().position(instance)?];
                    calls.push(d);
                }
                _ => return None,
            }
        }
    }

    /// The copy of `t`, which stands under the face `phi` (or `phi = 0`), a term under `open` names. If the face names a variable of the scope, instances' types can change under it,
    /// so what a look-up finds may be another.
    #[inline(never)]
    fn under_the_face(&mut self, names: &mut Names, (phi, open): (TmId, usize), t: TmId) -> NodeId {
        // (an index past all names counts too)
        let of_the_scope = |i: &u32| open.checked_sub(1 + *i as usize) < Some(self.given);
        let counts = usize::from(free_indices(self.ts, phi).0.iter().any(of_the_scope));
        self.faces_on_the_scope += counts;
        let copy = self.go(names, t);
        self.faces_on_the_scope -= counts;
        copy
    }

    /// Whether the walk may stand under a `⦃x⦄` that the term itself binds: the look-up has one more candidate there.
    fn binds_an_instance_around(&self) -> bool {
        let cases = self.elims_open.iter().flat_map(|(_, shape)| &shape.cases);
        self.instances_bound > 0
            || cases
                .flat_map(|case| &case.binders)
                .any(|it| matches!(it, crate::show::CaseBinder::Field(Some(name)) if name.instance))
    }

    /// [`Marked`] of `args`, which are for the parameters of `c`'s type and then for its fields. The parameters' entries are placeholders and are not read. In the text of its own declaration
    /// a constructor stands in a face, which wants each implicit field given: there only a look-up leaves one out.
    fn fields_marked(
        &self,
        names: &Names,
        c: ConRef,
        args: &[TmId],
        left: &Cell<u32>,
    ) -> Vec<Marked> {
        let Some(d) = self.of.items.data(c.data) else {
            return Vec::new();
        };
        let (con, parameters) = (d.con(c), d.nparams());
        let declared = con.path.as_ref().map_or(con.ctor_ty, |it| it.fn_ty);
        let asked = (&|j| j < parameters) as &dyn Fn(usize) -> bool;
        let item = (Referent::ConOfParameters(c), false);
        let mut marked =
            (self.implicits_of(names, item, Some(declared), 0, args, (asked, left))).to_vec();
        if (self.of.declared_here.as_ref()).is_some_and(|own| own(c.data)) {
            (marked.iter_mut().flatten()).for_each(|(name, told)| *told &= name.instance);
        }
        marked
    }

    /// [`Self::fields_marked`] of a point constructor's value, which holds its `fields` alone, and the number of parameters. `Prf` holds their places.
    fn value_marked(
        &self,
        names: &Names,
        (c, fields): (ConRef, Args),
        left: &Cell<u32>,
    ) -> (Vec<Marked>, usize) {
        let parameters = self.of.items.data(c.data).map_or(0, |d| d.nparams());
        let args = [
            vec![self.ts.add(Tm::Prf); parameters],
            self.ts.arg_vec(fields),
        ]
        .concat();
        (self.fields_marked(names, c, &args, left), parameters)
    }

    /// The field `f` of the declared record `record`: its number, and its declared type, a term under the record's parameters and its
    /// earlier fields.
    fn field_in(&self, record: RecordId, f: Name) -> Option<(u32, TmId)> {
        let fields = self.of.items.record(record)?.fields;
        let k = (0..fields.len()).find(|k| self.ts.field(fields, *k).0 == f)?;
        // (The question is asked for the look that it notes: what is printed now hangs on the record's declaration.)
        _ = (self.of.telescopes.as_ref()?)(Referent::Field(record, k as u32));
        Some((k as u32, self.ts.field(fields, k).1))
    }

    /// Whether antt reads `r.g` as `r.m.g`: the declared types tell which declared record `r` is of, that record opens `m`, and has
    /// no field `g` ([`Copier::knowing_the_parents`]).
    fn is_looked_through(&self, names: &Names, r: TmId, m: Name, g: Name) -> bool {
        let looked = || {
            let through = self.of.looks_through.as_ref()?;
            let record = self.record_at(self.type_of(names, r)?)?;
            let fields = self.of.items.record(record)?.fields;
            let label = |k: usize| self.ts.field(fields, k).0;
            let at = (0..fields.len()).position(|k| label(k) == m)?;
            Some(
                through(record, at, &self.ts.name_str(g))
                    && (0..fields.len()).all(|k| label(k) != g),
            )
        };
        looked().unwrap_or(false)
    }

    /// Of `r.f`, where the declared types tell which declared record `r` is of ([`Self::type_of`]): that record; the field's number in it; the
    /// field's declared type; and how many parameters the record has.
    fn field_of(&self, open: usize, r: TmId, f: Name) -> Option<(RecordId, u32, TmId, usize)> {
        let record = self.record_at(self.type_under(open, r)?)?;
        let (k, ty) = self.field_in(record, f)?;
        Some((record, k, ty, self.of.items.record(record)?.nparams()))
    }

    /// How antt reads the value of the field `f` in `literal`, a record literal or a tuple of the type `ty`: by the field's own telescope, for a declared
    /// record. For a record type written out in place, such as a tuple's: by no telescope, only against the field's type.
    fn field_read_by(
        &self,
        names: &Names,
        ty: Known,
        literal: Fields,
        f: Name,
    ) -> Option<Box<ReadBy>> {
        let ts = self.ts;
        let earlier = |g: Name| {
            let mut fields = (0..literal.len()).map(|i| ts.field(literal, i));
            fields
                .find(|(h, _)| *h == g)
                .map(|(_, v)| self.met(names, v))
        };
        let (ty, of) = self.field_at(ty, f, &earlier)?;
        let Some((record, k)) = of else {
            return Some(ReadBy::against(ty));
        };
        let positions = (self.of.telescopes.as_ref()?)(Referent::Field(record, k));
        Some(Box::new(ReadBy {
            positions: positions.unwrap_or_else(|| [].into()),
            // (the telescope is that of the projection function `R.f`, which takes the record's parameters and the record first)
            at: self.of.items.record(record)?.nparams() + 1,
            ty: Some(ty),
        }))
    }

    /// `t` η-expanded once, if it stands at an implicit position of `by` and is no λ. antt binds a variable there whatever the text has, and
    /// holds the text against the codomain: so `t` as it is would be read at the wrong type. `None` also where the declared type is not known
    /// that far. (The new binder is a plain λ: antt admits no declaration with an implicit dimension, cofibration or proof of a face.)
    fn bound_where_antt_binds(&self, by: &ReadBy, t: TmId) -> Option<TmId> {
        let ts = self.ts;
        if self.has_a_hypothesis_before_an_implicit_position(by, t) {
            // (each face of the system has the hypothesis as it reads there, so `⊤` stands for it in front of them all)
            let body = self.under_a_new_binder(t, Tm::Prf);
            return Some(ts.add(Tm::LamP(ts.add(Tm::CofTop), body)));
        }
        by.implicit()?;
        // (a binder's annotation that is kept is no part of the text's body: the λ, if there is one, stands under it)
        if self.annotates == Some(t)
            || matches!(
                ts.get(t),
                Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..)
            )
        {
            return None;
        }
        let Shape::Pi(x, _, _) = self.shape(by.ty?)? else {
            return None;
        };
        let variable = Tm::Var(antt_terms::syntax::Ix(0));
        Some(ts.add(Tm::Lam(x, self.under_a_new_binder(t, variable))))
    }

    /// Whether `t` is a system in whose faces only hypotheses `[φ]`, one or more, stand before an implicit position of `by`. No text writes their binders, and behind a single one antt binds
    /// that position in front of the system.
    fn has_a_hypothesis_before_an_implicit_position(&self, by: &ReadBy, t: TmId) -> bool {
        let ts = self.ts;
        let mut todo = vec![(t, by.at)];
        while let Some((part, at)) = todo.pop() {
            match ts.get(part) {
                Tm::Sys(run) => todo.extend(ts.arg_vec(run).chunks(2).map(|it| (it[1], at))),
                Tm::LamP(_, body) if part != t => todo.push((body, at + 1)),
                _ if matches!(by.positions.get(at), Some(Position::Implicit { .. })) => {
                    return at > by.at;
                }
                _ => {}
            }
        }
        false
    }

    /// `t` under one binder more, applied to `bound`, which stands for what that binds. antt reads no system that is applied, so the application goes into the faces.
    fn under_a_new_binder(&self, t: TmId, bound: Tm) -> TmId {
        if self.of.stack.exhausted() {
            stack_exhausted(self.of.stack);
        }
        let ts = self.ts;
        match ts.get(t) {
            Tm::Lam(_, body) | Tm::LamP(_, body) => body,
            Tm::Sys(run) => {
                let face = |it: &[TmId]| {
                    let value = self.under_a_new_binder(it[1], bound);
                    [self.under_more_binders(it[0], 1), value]
                };
                let faces: Vec<TmId> = ts.arg_vec(run).chunks(2).flat_map(face).collect();
                ts.add(Tm::Sys(ts.args(&faces)))
            }
            _ => ts.add(Tm::App(self.under_more_binders(t, 1), ts.add(bound))),
        }
    }

    /// `t` as it stands under `by` more binders, none of which it mentions. The answer shares what `t` shares, and the work is linear in `t` as a graph: a term that is
    /// shown may be far larger as a tree, and `Terms::shift` walks the tree.
    fn under_more_binders(&self, t: TmId, by: u32) -> TmId {
        let moved: Result<TmId, std::convert::Infallible> = (self.ts)
            .rebuild_free_vars(t, &mut |ts, _, i, under| {
                Ok(ts.add(Tm::Var(antt_terms::syntax::Ix(i + by + under))))
            });
        let Ok(moved) = moved;
        moved
    }

    /// `t` η-expanded, if it is an eliminator with nothing to eliminate: `λ x. elim … x`, with whatever else it is not applied to bound before `x`. The surface
    /// language has no text for an eliminator that eliminates nothing, and an `elim [ … ]` in a text is read as this λ. An eliminator at its parameters, motives and methods is
    /// what a function that recurses two constructors down hands to `Y.rec_below` (matches §11.7), and what a call of `Y.below` unfolds to. One that lacks
    /// more comes from core text or a Rust caller. Never inlined: [`Self::go`] recurses.
    #[inline(never)]
    fn with_what_it_eliminates_bound(&self, t: TmId) -> Option<TmId> {
        let ts = self.ts;
        let (mut head, mut given) = (t, 0);
        while let Tm::App(f, _) = ts.get(head) {
            (head, given) = (f, given + 1);
        }
        let Tm::Elim(sort, _) = ts.get(head) else {
            return None;
        };
        let d = self.of.items.data(sort.data)?;
        let indices = d.sorts.get(sort.sort as usize)?.nindices as usize;
        // (the parameters, a motive for each sort of the block, a method for each constructor of every sort, the indices, and what is eliminated)
        let needs = d.nparams() + d.sorts.len() + d.cons.len() + indices + 1;
        let missing =
            u32::try_from(needs.checked_sub(given).filter(|missing| *missing > 0)?).ok()?;
        let mut long = self.under_more_binders(t, missing);
        for k in (0..missing).rev() {
            long = ts.add(Tm::App(long, ts.add(Tm::Var(antt_terms::syntax::Ix(k)))));
        }
        let x = ts.name("x");
        for _ in 0..missing {
            long = ts.add(Tm::Lam(x, long));
        }
        Some(long)
    }

    /// `let x : T = e in (elim x as M [ … ]) ū` as `(elim e as M [ … ]) ū`: what is eliminated put back in its place. That `let` is what antt makes of an `elim e [ … ]` with no motive
    /// (matches §12.3), and nobody wrote it. Only where `x` stands nowhere else, so that nothing is copied twice; and where antt synthesizes the type of `e` and the text of `e` fixes
    /// it ([`Self::synthesizes`]), so that the shorter text is read without `T`. That is asked of `e` as it is shown, which is what is put in place: the term that [`Self::go`] would copy for
    /// `e`. Under the `let` antt checks `e` against `T`, so what a name stands for there may be a `let` or a numeral; in the eliminator's place antt must synthesize a type. The two
    /// convert. Never inlined: [`Self::go`] recurses.
    #[inline(never)]
    fn with_what_it_eliminates_in_place(&mut self, names: &Names, t: TmId) -> Option<TmId> {
        let ts = self.ts;
        let Tm::Let(_, _, e, body) = ts.get(t) else {
            return None;
        };
        let (mut head, mut args) = (body, Vec::new());
        while let Tm::App(f, u) = ts.get(head) {
            args.push(u);
            head = f;
        }
        let Tm::Elim(sort, _) = ts.get(head) else {
            return None;
        };
        args.reverse();
        let d = self.of.items.data(sort.data)?;
        let indices = d.sorts.get(sort.sort as usize)?.nindices as usize;
        // (the parameters, a motive for each sort of the block, a method for each constructor of every sort, the indices; then what is eliminated)
        let place = d.nparams() + d.sorts.len() + d.cons.len() + indices;
        let x = Tm::Var(antt_terms::syntax::Ix(0));
        if ts.get(*args.get(place)?) != x
            || (args.iter().enumerate()).any(|(k, u)| k != place && occurs(ts, *u, 0))
        {
            return None;
        }
        // (an unfolding that leads to nothing here is not made, and costs nothing: the `let`'s value is asked about in its own turn)
        let left = self.unfoldings_left;
        // (as [`Self::as_shown`], and after each unfolding a twin's body is folded, as in [`Self::go`])
        let mut e = e;
        let at = Some((names, 0));
        while let Some(meant) = (self.meant(at, e, false)).or_else(|| self.component_meant(e)) {
            e = self.in_place_of(names, meant);
        }
        if !self.synthesizes(names, e) {
            self.unfoldings_left = left;
            return None;
        }
        // (out from under the `let`'s binder, which none of them mentions)
        let out = |u: TmId| {
            let moved: Result<TmId, std::convert::Infallible> = ts
                .rebuild_free_vars(u, &mut |ts, _, i, under| {
                    Ok(ts.add(Tm::Var(antt_terms::syntax::Ix(i - 1 + under))))
                });
            let Ok(moved) = moved;
            moved
        };
        let mut plain = head;
        for (k, u) in args.into_iter().enumerate() {
            let u = if k == place { e } else { out(u) };
            plain = ts.add(Tm::App(plain, u));
        }
        Some(plain)
    }

    /// `t`, an application of an eliminator, with each method η-expanded that is no λ over all its constructor's fields and their hypotheses: `λ n. m` becomes `λ n x. m x`.
    /// `None` if there is none. A case's pattern names them all, so the surface language has no text for the shorter method. antt makes one where clauses match on a
    /// constructor whose field is an index of its type: the field is taken apart first, by an eliminator that is a function of the later fields. It makes another where it
    /// makes a definition of a case: the method is then that definition's bare name, `w2.0`. A new binder is named as that definition's own λ is ([`Self::named_as_its_definition_names_them`]);
    /// failing that it has the field's declared name, and a hypothesis `h`. A path constructor's dimensions are left to [`Self::open_an_elim`]. Never inlined: [`Self::go`] recurses.
    #[inline(never)]
    fn with_what_its_cases_name_bound(&self, t: TmId) -> Option<TmId> {
        let ts = self.ts;
        let (mut head, mut args) = (t, Vec::new());
        while let Tm::App(f, u) = ts.get(head) {
            args.push(u);
            head = f;
        }
        let Tm::Elim(sort, _) = ts.get(head) else {
            return None;
        };
        args.reverse();
        let d = self.of.items.data(sort.data)?;
        let mut another = false;
        // (the methods follow the parameters and a motive for each sort, in the order of the constructors' declaration)
        let methods = args.iter_mut().skip(d.nparams() + d.sorts.len());
        for (con, method) in d.cons.iter().zip(methods) {
            let mut named = Vec::with_capacity(2 * con.kinds.len());
            for (f, kind) in con.kinds.iter().enumerate() {
                named.push(ts.field(con.fields, f).0);
                if let antt_terms::data::FieldKind::Rec { .. } = kind {
                    named.push(ts.name("h"));
                }
            }
            let (mut bound, mut rest) = (0, *method);
            while bound < named.len()
                && let Tm::Lam(x, under) = ts.get(rest)
            {
                named[bound] = x;
                (bound, rest) = (bound + 1, under);
            }
            let missing = (named.len() - bound) as u32;
            if missing == 0 {
                continue;
            }
            another = true;
            self.named_as_its_definition_names_them(rest, &mut named[bound..]);
            let mut long = self.under_more_binders(rest, missing);
            for k in (0..missing).rev() {
                long = ts.add(Tm::App(long, ts.add(Tm::Var(antt_terms::syntax::Ix(k)))));
            }
            *method = (named.into_iter().rev()).fold(long, |body, x| ts.add(Tm::Lam(x, body)));
        }
        another.then(|| args.into_iter().fold(head, |f, u| ts.add(Tm::App(f, u))))
    }

    /// `short` is a method, or what is left of one beneath its λs, that is about to be η-expanded, and `names` are for the new binders. Where `short` is a definition, bare or at arguments, whose
    /// body can be read and goes on with λs after those that the arguments take, each new binder is named as its λ is: `e1 (y → hy) ↦ evenE.@3 y hy`, `evenE.@3` being `λ y hy. hy`. So a case
    /// shows the names that the author gave, and none that is made up here. A name stays as it was where the definition is another module's, where the body cannot be read (an abstract
    /// definition), where the λs run out, and where a λ is named `_`. The names are only a start: each is still kept apart from what is in scope, and from what a pattern would read as an item. Whoever answers
    /// [`Copier::reading_definitions`]'s question notes the look at the body.
    fn named_as_its_definition_names_them(&self, short: TmId, names: &mut [Name]) {
        let ts = self.ts;
        let (mut head, mut given) = (short, 0);
        while let Tm::App(f, _) = ts.get(head) {
            (head, given) = (f, given + 1);
        }
        let Tm::Def(d, _) = ts.get(head) else {
            return;
        };
        // (the reader's own module's alone: so no print comes to hang on the body of another module's definition)
        let home = &self.of.home.prefix;
        if home.is_empty() || !(self.of.items.def(d)).is_some_and(|d| d.name.starts_with(&**home)) {
            return;
        }
        let Some(mut body) = (self.of.definitions.as_ref()).and_then(|read| read(d, Part::Body))
        else {
            return;
        };
        for _ in 0..given {
            let Tm::Lam(_, under) = ts.get(body) else {
                return;
            };
            body = under;
        }
        for name in names {
            let Tm::Lam(x, under) = ts.get(body) else {
                return;
            };
            if &*ts.name_str(x) != "_" {
                *name = x;
            }
            body = under;
        }
    }

    /// [`ReadBy::against`] the type `ty`, a term that stands under `names`, in the text beside what is held against it.
    fn against_the_type(&self, names: &Names, ty: TmId) -> Box<ReadBy> {
        ReadBy::against(Known::Whole(self.met(names, ty)))
    }

    /// The binder that is opened next, at `position`, is of the type `ty` ([`Self::types`]).
    fn note_its_type(&mut self, position: usize, ty: Known) {
        self.types.push((position, ty));
        self.types_moved += 1;
    }

    /// [`Self::note_its_type`] for a binder that shows its type, `a`.
    fn note_the_type_that_it_shows(&mut self, position: usize, a: TmId) {
        self.note_its_type(position, Known::Whole(Closed(a, self.met_under(position))));
    }

    /// [`Self::note_its_type`] for a `let`: the type that it shows, or that of its `value` if the text leaves the type to antt. Never inlined, as [`Self::meant`].
    #[inline(never)]
    fn note_the_type_of_a_let(&mut self, names: &Names, shown: TmId, value: Option<TmId>) {
        match value.and_then(|it| self.type_of(names, it)) {
            Some(ty) => self.note_its_type(names.len(), ty),
            None => self.note_the_type_that_it_shows(names.len(), shown),
        }
    }

    /// The binders from `position` on are closed.
    fn forget_the_types_from(&mut self, position: usize) {
        while (self.types.last()).is_some_and(|(at, _)| *at >= position) {
            self.types.pop();
            self.types_moved += 1;
        }
    }

    /// Whether the name at `position` says which variable it is, and of what type: [`Self::synthesizes`].
    fn says_which(&self, names: &Names, position: usize) -> bool {
        match position >= self.given {
            true => self.typed.binary_search(&position).is_ok() && &*names[position] != "_",
            false => (position.checked_sub(self.floor))
                .is_some_and(|level| self.written.written(level, &names[position])),
        }
    }

    /// The variable whose node is the next that is made does not say which it is.
    fn note_vague(&mut self, place: Option<usize>, untyped: bool) {
        self.vague.push(Vague {
            node: self.nodes.len(),
            place,
            untyped,
            written: true,
        });
    }

    /// [`crate::show::Syntax::Surface`] does not write the nodes from `first` to the last that was made: an implicit argument that is left
    /// out.
    fn not_written(&mut self, first: usize) {
        let from = self.vague.partition_point(|v| v.node < first);
        self.vague[from..]
            .iter_mut()
            .for_each(|v| v.written = false);
    }

    /// [`Self::not_written`] of the nodes from `first` up to `end`, which is not among them.
    fn not_written_between(&mut self, first: usize, end: usize) {
        let from = self.vague.partition_point(|v| v.node < first);
        (self.vague[from..].iter_mut())
            .take_while(|v| v.node < end)
            .for_each(|v| v.written = false);
    }

    /// Whether the nodes from `first` on, an implicit argument that was just copied, write a variable for which the text has no name
    /// ([`Copier::whose_hints_are_the_names_of_a_texts_binders`]).
    fn writes_what_the_text_hides(&self, first: usize) -> bool {
        let hidden = |position: usize| {
            (self.floor..self.given).contains(&position)
                && self.written.cannot_be_written(position - self.floor)
        };
        // (no name of such a scope counts as the written one, so each of its variables is among the vague)
        let from = self.vague.partition_point(|v| v.node < first);
        self.of.hints_are_a_texts
            && !self.of.what_the_text_hides_is_written
            && (self.vague[from..].iter()).any(|v| v.written && v.place.is_some_and(hidden))
    }

    /// The node that is made next is an application to `u`, which was just copied. If `u` is a face's proof, it is not written.
    /// That is asked of the COPY, as [`Self::note_an_operator`] asks it: in a capped copy a cut may stand where
    /// the proof stood, and the two must count the written arguments alike.
    fn a_proof_is_not_written(&mut self, u: NodeId) {
        if matches!(self.nodes[u.0 as usize], Node::Prf) {
            self.the_next_node_is_quiet();
        }
    }

    /// Marks the literal `fs` of the type `ty`, whose node is the next that is made, if it can be written `record r { f = e }`. `fields`: what was copied of it.
    #[inline(never)]
    fn note_an_update(
        &mut self,
        names: &Names,
        ty: Known,
        fs: Fields,
        fields: &[(Arc<str>, NodeId)],
    ) {
        let Some((k, base)) = crate::show::built_from(&self.nodes, fields) else {
            return;
        };
        // (`r` has no text of its own if the field is written by an opened name, or if `r`'s label is left out, as in `x.f` for `x.p.f`)
        let mut later = (self.quiet.iter().rev()).take_while(|id| **id >= base);
        if let Tm::Proj(r, _) = self.ts.get(self.ts.field(fs, k).1)
            && (self.opened.binary_search_by_key(&fields[k].1, |it| it.0)).is_err()
            && later.all(|id| *id != base)
            && (self.type_of(names, r)).is_some_and(|its| self.one_record_type(ty, its))
        {
            self.the_next_node_is_quiet();
        }
    }

    /// Whether `body`, which was made last, prints as a system that belongs to a later face. (antt binds a `{_ : A}` that comes first in front of a system, and reads
    /// `[ ]` under the faces with which the type begins. The marks of the nodes on the way were pushed last, so they are in order.)
    fn is_a_system_under_a_face(&self, body: NodeId) -> bool {
        let mut marks = self.quiet.iter().rev().peekable();
        let mut quiet = |id| {
            while marks.next_if(|it| **it > id).is_some() {}
            marks.peek() == Some(&&id)
        };
        let (mut at, mut under, mut past, mut behind) = (body, false, false, false);
        loop {
            (at, under, past, behind) = match self.nodes[at.0 as usize] {
                Node::LamP(_, it) if quiet(at) => (it, true, past, past),
                Node::InS(it) => (it, under, true, behind),
                Node::Lam(_, it) if at != body && quiet(at) => (it, under, true, behind),
                Node::Sys(ref rows) => return behind || under && !rows.is_empty(),
                ref other => return matches!(other, Node::LamP(..)),
            };
        }
    }

    /// The node that is made next is one of which [`crate::show::Syntax::Surface`] leaves something out (`show::Term`'s `quiet`).
    fn the_next_node_is_quiet(&mut self) {
        self.quiet.push(NodeId(self.nodes.len() as u32));
    }

    /// Of a part of the term that was just copied, the nodes `first..=last`, under `names`: whether the text fixes each variable that is
    /// free in it, and that variable's type. A variable that is written must say which it is ([`Self::says_which`]). One that stands
    /// only in what is not written (the whole part, if it is not `printed`; [`Self::not_written`]) has no name that is read: the rest
    /// of the text fixes what is not written, and a variable of the scope has its type from the context. A binder of the text
    /// itself must show its type either way: a λ's has it from where the λ stands.
    fn plain(&self, names: &Names, first: usize, last: usize, printed: bool) -> bool {
        let from = self.vague.partition_point(|v| v.node < first);
        !(self.vague[from..].iter())
            .take_while(|v| v.node <= last)
            // (a variable that the part itself binds is typed by the head that its binder is an argument of)
            .filter(|v| v.place.is_none_or(|place| place < names.len()))
            .any(|v| v.untyped || (printed && v.written))
    }

    /// Whether the text fixes `u`, a term that is not copied yet: no metavariable stands in it, a level's neither (what [`always_shown`] asks of a
    /// copy), and each variable that is free in it says which it is ([`Self::says_which`]).
    fn fixed_as_a_term(&self, names: &Names, u: TmId) -> bool {
        let open = |ls: LevelArgs| self.levels(ls).iter().any(|l| l.contains('?'));
        let always_shown = |tm: Tm| match tm {
            Tm::Meta(_) => true,
            Tm::Type(l) => self.level(&self.ts.get_level(l)).contains('?'),
            Tm::Def(_, ls)
            | Tm::PathCon(_, ls)
            | Tm::DataTy(_, ls)
            | Tm::RecordTy(_, ls)
            | Tm::Elim(_, ls) => open(ls),
            _ => false,
        };
        !holds(self.ts, u, &always_shown)
            && (free_indices(self.ts, u).0.iter()).all(|i| {
                (names.len().checked_sub(1 + *i as usize))
                    .is_some_and(|position| self.says_which(names, position))
            })
    }

    /// Whether `u` is a form that antt only checks and whose parts [`Self::fixed`] bears on: a λ of any kind, a record value or tuple, or
    /// a `box`, which is written as a pair.
    fn is_only_checked(&self, u: TmId) -> bool {
        matches!(
            self.ts.get(u),
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::ExtLam(..) | Tm::Rec(..) | Tm::Box(..)
        )
    }

    /// [`Self::is_only_checked`], or [`Self::wants_its_place`].
    fn goes_by_its_place(&self, names: &Names, u: TmId) -> bool {
        self.is_only_checked(u) || self.wants_its_place(names, u)
    }

    /// Whether the text fixes all that has been copied from the node `from` on: it holds nothing that is always shown
    /// ([`always_shown`]) and is plain ([`Self::plain`]). In a copy that is not [`Copier::typing_a_lambda_by_its_place`]'s the answer is no.
    fn fixed_since(&self, names: &Names, from: usize) -> bool {
        self.of.by_place
            && (self.nodes.len().checked_sub(1)).is_none_or(|last| {
                last < from
                    || (self.none_always_shown_since(from) && self.plain(names, from, last, true))
            })
    }

    /// For `u`, an argument of `f`: the type that antt checks it against, which is the domain of the type of `f` ([`Self::type_of`]). Asked only of a form that is read
    /// by its type, or holds such a form: a λ of any kind, a record literal or a tuple, a constructor with fields or of the blocks around, an `in_s`, a `let`. By that type the records of a λ's variables
    /// are found, as those of a definition's own λs are, and the record of a literal. Its telescope is empty: only a declaration's own telescope has
    /// implicit binders. Never inlined, as [`Self::checked_where_the_text_fixes_the_type`].
    #[inline(never)]
    fn argument_read_by(&self, names: &Names, f: TmId, u: TmId) -> Option<Box<ReadBy>> {
        self.read_by_the_domain(u, || self.type_of(names, f))
    }

    /// [`Self::argument_read_by`], where `of` gives the type of the function that `u` is an argument of. It is asked only if `u` is read by its type.
    #[inline(never)]
    fn read_by_the_domain(
        &self,
        u: TmId,
        of: impl FnOnce() -> Option<Known>,
    ) -> Option<Box<ReadBy>> {
        let read_by_its_type = match self.ts.get(u) {
            Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) | Tm::LamP(..) | Tm::ExtLam(..) => true,
            Tm::Rec(..) | Tm::InS(..) | Tm::Let(..) => true,
            Tm::Con(c, fields) => !fields.is_empty() || self.is_of_the_blocks(c),
            _ => false,
        };
        if !read_by_its_type {
            return None;
        }
        match self.shape(of()?)? {
            Shape::Pi(_, domain, _) => Some(ReadBy::against(Known::Whole(domain))),
            _ => None,
        }
    }

    /// Whether `u`, the explicit argument that is copied next, stands where the text fixes the type that it is checked against
    /// ([`Self::fixed`]). `head` is the head of its spine, and what has been copied of the spine begins at the node `from`. The
    /// head's text fixes the head's type, and the text fixes the arguments before `u`: so it fixes the type of the position. None of that
    /// rests on `u` itself. A λ tells its head no implicit argument, but that a λ over dimensions tells what its body tells, and a body that
    /// tells does not go by its place ([`Self::tells`]). A λ may tell a level ([`Self::levels_told`], (3)), but only one that the types of its
    /// binders do not need. A function of its own, never inlined: [`Self::go`]'s frame is paid once
    /// for each level of a term.
    #[inline(never)]
    fn checked_where_the_text_fixes_the_type(
        &self,
        names: &Names,
        u: TmId,
        head: TmId,
        from: usize,
    ) -> bool {
        self.goes_by_its_place(names, u)
            && self.synthesizes(names, head)
            && self.fixed_since(names, from)
    }

    /// Whether `u` is a term whose type antt synthesizes and whose text fixes that type: a variable or a global, be it applied,
    /// projected from, or (a path) applied to dimensions; a universe; an ascription; a constructor of a data type with no parameter,
    /// level parameter or index ([`Self::states_its_type`]). Of the variables: a binder on `typed`, so a
    /// term's λ's only by [`Self::fixed`] and a case's only by [`Self::open_an_elim`]; or a variable of the scope of which the caller says yes ([`Variables::written`]): one
    /// that is printed by the very name that the reader writes it by, or that the goal's record lists. The name of any other is the
    /// display's own: another text about the same context may give it to something else.
    fn synthesizes(&self, names: &Names, u: TmId) -> bool {
        self.synthesizes_under(names, 0, u)
    }

    /// [`Self::synthesizes`] of a `u` that stands under `names` and then under `dimensions` binders of dimensions.
    fn synthesizes_under(&self, names: &Names, dimensions: usize, u: TmId) -> bool {
        let ts = self.ts;
        let mut head = u;
        loop {
            head = match ts.get(head) {
                Tm::Proj(..) if dimensions == 0 && self.named_part(names, head).is_some() => {
                    return true;
                }
                Tm::App(f, _) | Tm::Proj(f, _) => f,
                // (its type is the family of the path's type at those dimensions)
                Tm::ExtApp(args) => ts.arg(args, 0),
                _ => break,
            };
        }
        match ts.get(head) {
            Tm::Var(_) if self.local_functions.iter().any(|it| it.0 == head) => true,
            // (a head that is one of those dimensions tells nothing)
            Tm::Var(i) => ((names.len() + dimensions).checked_sub(1 + i.0 as usize))
                .is_some_and(|position| position < names.len() && self.says_which(names, position)),
            Tm::Def(..) | Tm::DataTy(..) | Tm::RecordTy(..) => true,
            // (what is copied as a definition's call is read as one)
            // (under dimensions the names are not those that the call would be copied under: it is asked nothing)
            Tm::Elim(..) => {
                dimensions == 0
                    && (self.call_meant(names, u).is_some()
                        || self.local_call_meant(names, u).is_some())
            }
            // (a Π or a record type is left aside: its universe hangs on the types of what it mentions)
            Tm::Type(_) | Tm::The(..) => head == u,
            Tm::Con(c, _) => head == u && self.states_its_type(c, u),
            _ => false,
        }
    }

    /// The variable that is written for `t`, a part of a variable of the scope for which the text has no name: `m` for `x.0` under `λ (m, r). …`.
    #[inline(never)]
    fn named_part(&self, names: &Names, t: TmId) -> Option<Tm> {
        let unnamed = |l| self.floor + l < self.given && self.written.cannot_be_written(l);
        let part = as_a_part(self.ts, (t, names.len() - self.floor), unnamed)?;
        let level = self.written.let_of(&part)?;
        let at = self.floor + level;
        let named = at < self.given
            && !self.written.cannot_be_written(level)
            && self.written.written(level, &names[at]);
        named.then(|| Tm::Var(antt_terms::syntax::Ix((names.len() - 1 - at) as u32)))
    }

    /// Whether the text of `u`, which the constructor `c` heads, fixes the type of `u`: the data type has no parameter, no level parameter
    /// and no index, and no other data type has a constructor of that name, unless `c` has a path ([`Self::path_past_its_type`]). That is the case in which antt-refiner
    /// gives a constructor's application a type of its own (`con.rs`): the two tests change together. A closed number is
    /// excepted: it is copied as a numeral ([`Self::successors`]), which antt reads at the type that is expected.
    fn states_its_type(&self, c: ConRef, u: TmId) -> bool {
        let Some(d) = self.of.items.data(c.data) else {
            return false;
        };
        let indices = (d.cons.get(c.con as usize)).and_then(|con| d.sorts.get(con.sort as usize));
        // (a shared name may be written bare, and then the expected type chooses: [`Self::go`])
        if d.nparams() != 0
            || d.level_params != 0
            || indices.is_none_or(|sort| sort.nindices != 0)
            || self.is_shared(c) && self.path_past_its_type(c).is_none()
        {
            return false;
        }
        let Some((zero, suc)) = unary_shape(d) else {
            return true;
        };
        let mut under = u;
        loop {
            match self.ts.get(under) {
                Tm::Con(k, args) if k.con == suc && args.len() == 1 => under = self.ts.arg(args, 0),
                Tm::Con(k, args) => return !(k.con == zero && args.is_empty()),
                _ => return true,
            }
        }
    }

    /// Whether the text of `u`, an argument at a position of the `declared` type, fixes the type of `u`: [`Self::synthesizes`]; or `u` is a
    /// function of dimensions, `λ (i : 𝕀). b`, the declared type is a function type of as many, and `b` is such a term. antt checks a
    /// λ and synthesizes no type for it. But here the declared type says that a function of a dimension is wanted, the sort of
    /// such a binder is all its type, and antt holds the type that it synthesizes for `b` against the rest. Not a call that
    /// is to have its type from its place ([`Self::wants_its_place`]), nor a constant that is left blank ([`Self::is_left_blank`]). Or [`Self::fields_fix_its_type`].
    fn tells(&self, names: &Names, u: TmId, declared: Option<TmId>) -> bool {
        self.tells_within(names, u, declared, &Cell::new(CALLS_THAT_WAIT))
    }

    /// Whether `u` is a constructor's value whose fields tell each parameter and level of its type, as a call's arguments tell its implicit ones: `x ∷ xs`, not `[]`. A shared name counts
    /// only if `declared` names the data type. Inside the blocks that declare the type antt takes the constructor at their variables (antt-refiner's `con.rs`: the two change together).
    fn fields_fix_its_type(
        &self,
        names: &Names,
        u: TmId,
        declared: Option<TmId>,
        left: &Cell<u32>,
    ) -> bool {
        let ts = self.ts;
        let Tm::Con(c, fields) = ts.get(u) else {
            return false;
        };
        let Some(d) = self.of.items.data(c.data) else {
            return false;
        };
        let (con, head) = (d.con(c), declared.map(|ty| ts.get(spine(ts, (ty, 0)).0)));
        // ([`Self::states_its_type`] handles these)
        let plain = d.nparams() == 0 && d.level_params + d.sorts[con.sort as usize].nindices == 0;
        if plain
            || self.is_shared(c) && !matches!(head, Some(Tm::DataTy(..)))
            || self.is_of_the_blocks(c)
        {
            return false;
        }
        // (each value of a nest is asked about by those around it)
        let key = (u, names.len(), self.typed.len());
        let known = self.values_that_tell.borrow().get(&key).copied();
        if known.is_some() || left.get() == 0 {
            return known == Some(true);
        }
        left.set(left.get() - 1);
        let tells = self.fields_tell(names, (c, fields), left).is_some();
        self.values_that_tell.borrow_mut().insert(key, tells);
        tells
    }

    fn fields_tell(
        &self,
        names: &Names,
        (c, fields): (ConRef, Args),
        left: &Cell<u32>,
    ) -> Option<()> {
        let (ts, d) = (self.ts, self.of.items.data(c.data)?);
        let con = d.con(c);
        let (marked, parameters) = self.value_marked(names, (c, fields), left);
        let told = |it: &Marked| matches!(it, Some((_, true)));
        marked.get(..parameters)?.iter().all(told).then_some(())?;
        let mut levels = vec![false; d.level_params as usize];
        for (j, a) in domains(ts, Some(con.ctor_ty)).into_iter().enumerate() {
            let tells =
                |u| self.is_shown_as_it_is(names, u) && self.tells_within(names, u, Some(a), left);
            if levels.contains(&false)
                && (j < parameters
                    || marked.get(j) == Some(&None) && tells(ts.arg(fields, j - parameters)))
            {
                self.levels_in(a, &mut levels);
            }
        }
        (!levels.contains(&false)).then_some(())
    }

    /// Whether `u` is printed as itself, not as what it unfolds to ([`Self::as_shown`]).
    fn is_shown_as_it_is(&self, names: &Names, mut u: TmId) -> bool {
        let mut beneath = 0;
        while let Tm::ILam(_, b) = self.ts.get(u) {
            (u, beneath) = (b, beneath + 1);
        }
        while self.would_mean(Some((names, beneath)), u).is_none() {
            let Tm::Proj(of, _) = self.ts.get(u) else {
                return true;
            };
            u = of;
        }
        false
    }

    /// Whether antt reads `u` the same if it learns the type of its place only later. Not if the print may hold an `elim` or a record update under a binder, a constructor inside the
    /// blocks that declare its type, a call of a function that is being defined, or a name that the print unfolds; nor if `u` is too large to look through.
    fn can_wait(&self, names: &Names, u: TmId) -> bool {
        let (ts, mut todo, mut room) = (self.ts, vec![(u, 0)], ARGUMENTS_LOOKED_AT);
        // (more than what `show::built_from` writes as an update)
        let kept = |(label, v)| matches!(ts.get(v), Tm::Proj(_, f) if f == label);
        let reads_at_once = |u| match ts.get(u) {
            Tm::Rec(fs) => (0..fs.len()).filter(|k| kept(ts.field(fs, *k))).count() > 1,
            it => matches!(it, Tm::Elim(..)),
        };
        while let Some((u, beneath)) = todo.pop() {
            if room == 0
                || beneath > 0 && reads_at_once(u)
                || matches!(self.item_at_the_head(names.len() + beneath as usize, u), Some((it @ Referent::Variable(_), ..)) if self.telescope_of(it).is_some())
                || matches!(ts.get(u), Tm::Con(c, _) | Tm::PathCon(c, _) if self.is_of_the_blocks(c))
