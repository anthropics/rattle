// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the session knows of a module's names beside the kernel ([`Table`], [`Global`]), what a group may see of it ([`seen`]), and the data of reports: goals, hovers, errors.
//! The rules are `antt_refiner`'s; [`shows`] and [`forms`] put what it finds into words. None of it is trusted for typing; the table and [`seen`] are trusted
//! for the cache and for the list of axioms.

pub mod around;
pub(crate) mod by_number;
mod call_words;
pub mod decl;
pub mod derived;
pub mod determined;
pub mod error;
pub mod forms;
pub(crate) mod hand;
mod idmap;
pub mod meta;
pub mod modules;
pub(crate) mod parts;
pub mod reached;
pub(crate) mod read_again;
pub mod refused;
pub(crate) mod scan;
pub mod seen;
mod shared_parts;
pub(crate) mod shown_as_variables;
pub(crate) mod shown_calls;
pub(crate) mod shown_helpers;
mod spans;
pub(crate) use parts::Common;
pub use spans::Spans;
mod surface;
pub(crate) use call_words::what_the_set_stands_for;
pub(crate) mod shows;
pub mod termmap;
pub(crate) mod twin;
pub(crate) mod unfold;

pub(crate) mod written_out;

use crate::hash::{Map, Set};
use std::rc::Rc;

use antt_terms::Globals;
use antt_terms::syntax::{ConRef, DataId, DefId, Name, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::value::Lvl;
use antt_text::refusal::Refusal;

use crate::ast::{self, BinderId, GlobalId, ImplicitBinder, TmRef};
use crate::message::Part;
use crate::scope::{GlobalKind, Site};
use crate::span::Span;
use crate::token::TokIx;
use error::ElabError;

// ------------------------------------------------------------------------ the global table

/// An implicit skeleton with §4.11's verdicts and the name messages use for its head, of a head that is not a global
/// (`r.f`'s field, an earlier field met as a variable).
pub(crate) type NamedSkeleton = (
    Vec<Option<ImplicitBinder>>,
    Vec<Option<determined::How>>,
    String,
);

/// What an admitted surface name is, beyond what the kernel knows of it (spec §1.2 "the global
/// table"): its kernel identity, its level parameters' names, which positions of its signature
/// telescope are implicit and under what names, and where it was declared.
#[derive(Clone, Debug)]
pub struct Global {
    pub name: String,
    pub kind: GlobalKind,
    pub site: Site,
    /// what the kernel admitted for it, or `Unadmitted`: fixed when the row is filled, but that a row
    /// whose item the kernel withdraws becomes `Unadmitted` ([`Table::unadmit_since`], which makes
    /// `Table::data_dir` anew). No row becomes admitted after it is filled
    pub kernel: KernelRef,
    pub level_names: Vec<String>,
    /// [`ast::Ast::levels_at_least`] of its declaration
    pub level_bounds: antt_text::copy::LevelBounds,
    /// the leading Π-binders of the declared type, in order, `Some` for an implicit one —
    /// the skeleton implicit arguments are matched against by name and brackets (spec §4.11)
    pub telescope: std::sync::Arc<[Option<ImplicitBinder>]>,
    /// per position of `telescope`: how an implicit one is determined (spec §4.11; `None` if it is not, and at
    /// explicit and instance positions). A
    /// constructor's row holds only what tells, for its fields and then its type's parameters, and may be shorter
    pub determined: Vec<Option<determined::How>>,
    /// the `module _` blocks it was declared in (spec §4.12): their parameters lead its
    /// `telescope` and their level parameters its `level_names`; empty at the top level
    pub module: ModulePrefix,
    /// for a row that stands for nothing in the kernel (one that the kernel did not admit, a `ruleset`, a tactic): the
    /// kernel-name prefix of the module that declared it (`Data.Nat.`; `None` for a file that is no module), under which
    /// the kernel would have named it. The cache's name for the row begins with it ([`Table::stable_name`]). `None` in
    /// an admitted row, whose name for the cache is made from the kernel's.
    pub home: Option<std::sync::Arc<str>>,
    /// for a `ruleset`: its members in the order written; empty in every other row
    pub set: Members,
    /// for a definition: it is marked `unfoldable` where it is declared, so whoever can name it may unfold it. Any other
    /// abstract definition is unfolded in its own module and the modules below it alone
    pub unfoldable: bool,
    /// for a name that a text declares: its declaration is not marked `pub`, so only its own module and the modules below it can write the
    /// name. `false` in every other row.
    /// [`seen::Seen::copier`] goes by it: it unfolds a private shorthand, and writes any other private item as a mark
    pub private: bool,
    /// for a definition: it is declared with `axiom`. To the kernel, and so to the hashes of its interface and its body, an
    /// axiom and a declaration with holes that stands in by its signature are alike: this is what tells them apart for the cache
    pub axiom: bool,
    /// for a definition: it is marked `pattern`
    pub pattern: bool,
    /// for a definition: it is marked `instance`
    pub instance: bool,
    /// for a field with an `open` line under it: the names that the line lists; empty for `*`, and in every other row
    pub lends: Vec<Listed>,
}

impl Global {
    pub(crate) fn opens_by(&self) -> Option<DefId> {
        crate::incr::row::Row::of(self).opens_by()
    }

    /// A public row with so many explicit arguments, no level parameter and no mark.
    pub(crate) fn bare(
        name: &str,
        (kind, kernel): (GlobalKind, KernelRef),
        site: Site,
        arguments: usize,
    ) -> Global {
        Global {
            name: name.to_string(),
            kind,
            site,
            kernel,
            level_names: Vec::new(),
            level_bounds: Default::default(),
            telescope: vec![None; arguments].into(),
            determined: Vec::new(),
            module: ModulePrefix::default(),
            home: None,
            set: Default::default(),
            unfoldable: false,
            private: false,
            axiom: false,
            pattern: false,
            instance: false,
            lends: Vec::new(),
        }
    }
}

/// A name in the list of a record's `open` line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Listed {
    pub name: String,
    /// the labels that lead to what it names, from the opened field
    pub way: Vec<String>,
    /// the fixity that the record's body declares for it
    pub fixity: Option<crate::ast::Fixity>,
}

/// One member of a `ruleset`: a lemma, a constructor, a definition to open, or another set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SetEntry {
    pub member: GlobalId,
    /// marked `←`: the equation is taken right to left
    pub back: bool,
    /// what the member's name passes in the set's own file
    pub passes: ast::Passes,
}

/// A set's members. Those of a cached module's set that lie in other modules are looked up when a text takes the set ([`Table::looks_up_the_members`]).
#[derive(Clone, Debug, Default)]
pub struct Members(Vec<SetEntry>, Option<std::sync::Arc<Later>>);

#[derive(Debug)]
pub(crate) struct Later {
    /// of each entry that has no row yet: its place, its stable name, and [`antt_formats::rows::Member::home`]
    names: Vec<(usize, String, usize)>,
    found: std::sync::OnceLock<Vec<SetEntry>>,
    /// [`Common::row_missed`]
    missed: std::sync::Arc<std::sync::atomic::AtomicBool>,
}

impl Members {
    pub(crate) fn and_later(
        all: Vec<SetEntry>,
        names: Vec<(usize, String, usize)>,
        missed: &std::sync::Arc<std::sync::atomic::AtomicBool>,
    ) -> Members {
        let later = |names| Later {
            names,
            found: Default::default(),
            missed: missed.clone(),
        };
        let names = Some(names).filter(|it| !it.is_empty());
        Members(all, names.map(|it| later(it).into()))
    }

    /// `Err`: the names of those that have not been looked up.
    pub(crate) fn if_found(&self) -> Result<&[SetEntry], &Later> {
        match self.1.as_deref() {
            Some(later) => later.found.get().map(|it| &it[..]).ok_or(later),
            None => Ok(&self.0),
        }
    }
}

impl From<Vec<SetEntry>> for Members {
    fn from(all: Vec<SetEntry>) -> Members {
        Members(all, None)
    }
}

/// Of a set that nobody has taken: none, and the check is to start over.
impl std::ops::Deref for Members {
    type Target = [SetEntry];
    fn deref(&self) -> &[SetEntry] {
        self.if_found().unwrap_or_else(|later| {
            (later.missed).store(true, std::sync::atomic::Ordering::Relaxed);
            &[]
        })
    }
}

/// The symbols that a body stands under, and, once asked, all that they entail.
#[derive(Clone, Debug, Default)]
pub(crate) struct LineSymbols(std::sync::Arc<(Vec<DefId>, std::sync::OnceLock<Set<DefId>>)>);

impl LineSymbols {
    /// These symbols and those that they entail, worked out at the first call and kept: later calls don't run `bound`, which pushes the symbols in a symbol's bound.
    fn with_what_they_entail(&self, bound: impl Fn(DefId, &mut Vec<DefId>)) -> &Set<DefId> {
        self.0.1.get_or_init(|| {
            let (mut todo, mut all) = (self.0.0.clone(), Set::default());
            while let Some(symbol) = todo.pop() {
                if all.insert(symbol) {
                    bound(symbol, &mut todo);
                }
            }
            all
        })
    }
}

impl FromIterator<DefId> for LineSymbols {
    fn from_iter<I: IntoIterator<Item = DefId>>(symbols: I) -> Self {
        LineSymbols((Vec::from_iter(symbols), Default::default()).into())
    }
}

impl std::ops::Deref for LineSymbols {
    type Target = [DefId];
    fn deref(&self) -> &[DefId] {
        &self.0.0
    }
}

/// Whether the module whose items' kernel names begin with `own_prefix` (`lib.M.`) is the one that declares the item with
/// the kernel name `definition`, declared as `declared_as`, or stands below it: there any `unfolding` line may name a
/// definition, and any text may name a record's private field. Both prefixes end in a dot, so whole segments are compared.
pub(crate) fn at_home(definition: &str, declared_as: &str, own_prefix: &str) -> bool {
    // what the names of the items of its module begin with: its kernel name less its own
    (definition.strip_suffix(declared_as)).is_some_and(|home| {
        home == own_prefix || (!home.is_empty() && own_prefix.starts_with(home))
    })
}

/// A row's name without the named blocks around its declaration: `f` of `X.f`, and `R.f` of the field `X.R.f`.
pub(crate) fn in_its_block(name: &str, kind: GlobalKind) -> &str {
    let bare = antt_text::names::bare;
    match (kind, name.rsplit_once('.')) {
        (GlobalKind::Field { .. }, Some((record, _))) => &name[record.len() - bare(record).len()..],
        _ => bare(name),
    }
}

/// What is told of the enabled native extensions: [`seen::native_ops`], [`seen::native_proof_fields`].
#[derive(Clone, Copy)]
pub(crate) struct Natives<'n> {
    pub ops: &'n [DefId],
    pub proof_fields: &'n [(DataId, u32, u32)],
}

/// How many terms or values are looked at to find what one stuck call of a native operation waits for (`session/words/asked.rs`).
/// (Such calls share arguments, so a walk with no bound could take time exponential in their depth.)
pub(crate) const NATIVE_ARGUMENTS: usize = 1 << 10;

/// An item's name as a sentence states it ([`shows::Elab::said`]), ready to stand between backticks. It has been through [`crate::names::shown`], and may begin
/// with `package.`, which that would escape. So it is no `str`, and `shown` does not take it. Whoever makes a `String` of it keeps that from `shown`
/// themselves.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct Said(String, bool);

impl Said {
    /// `text`, which is ready to stand between backticks.
    pub fn ready(text: String) -> Said {
        Said(text, false)
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Whether it is a mark, `‹out of reach home.A.x›`: no text can name the item at the place, so nothing can be written with it.
    pub fn is_a_mark(&self) -> bool {
        self.1
    }
}

impl std::fmt::Display for Said {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// A symbol's name read back: what `symbol` begins with, and the definitions. `None` if it is not so written.
pub(crate) fn symbol_members(symbol: &str) -> Option<(&str, Vec<&str>)> {
    antt_text::names::symbol_parts(symbol)
}

/// `Υ d₁ ∧ … ∧ Υ dₙ`, or `None` when `guard` is empty.
pub(crate) fn symbols(ts: &Terms, guard: &[DefId]) -> Option<TmId> {
    (guard.iter().map(|d| ts.add(Tm::CofSym(*d)))).reduce(|phi, psi| ts.add(Tm::CofAnd(phi, psi)))
}

/// [`symbols`] read back. `None` if `phi` is no such conjunction.
pub(crate) fn symbols_of(ts: &Terms, mut phi: TmId) -> Option<Vec<DefId>> {
    let mut found = Vec::new();
    loop {
        let (rest, last) = match ts.get(phi) {
            Tm::CofAnd(rest, last) => (Some(rest), last),
            _ => (None, phi),
        };
        let Tm::CofSym(d) = ts.get(last) else {
            return None;
        };
        found.push(d);
        let Some(rest) = rest else { break };
        phi = rest;
    }
    found.reverse();
    Some(found)
}

/// `t` without the hypotheses `[ Υ f ] →` among its first `binders` Πs, and their places. They say what is unfolded where a blank stands, and no text can write them.
fn without_the_unfoldings(
    ts: &Terms,
    stack: antt_terms::StackBudget,
    mut t: TmId,
    binders: u32,
) -> (TmId, Vec<u32>) {
    let mut telescope = Vec::new();
    while let (true, Tm::Pi(x, domain, rest)) = ((telescope.len() as u32) < binders, ts.get(t)) {
        telescope.push((x, domain));
        t = rest;
    }
    let (uncounted, mut gone) = (&mut termmap::Uncounted::in_a_task(stack), Vec::new());
    for (k, (x, domain)) in telescope.into_iter().enumerate().rev() {
        t = match ts.get(domain) {
            Tm::PrfType(phi) if symbols_of(ts, phi).is_some() => {
                gone.insert(0, k as u32);
                termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, under, i| {
                    let outer = i.0.checked_sub(under)?.checked_sub(1);
                    let variable = |i| Tm::Var(antt_terms::syntax::Ix(i + under));
                    Some(ts.add(outer.map_or(Tm::Prf, variable)))
                })
            }
            _ => ts.add(Tm::Pi(x, domain, t)),
        };
    }
    (t, gone)
}

/// An [`Info`]'s place, what stands there, and whether its kind is [`InfoKind::Name`].
pub(crate) type Entered = (Span, About, bool);

/// The anonymous modules a name was declared under, outermost first, with how many level
/// parameters and parameters they contribute to its signature between them (spec §4.12). A use
/// from inside those same blocks applies the name to the blocks' own variables; from outside,
/// the name has its full type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModulePrefix {
    /// per block, outermost first: its identity — the file and the block within it (block
    /// numbers restart per file, and an imported module's names share this table) —, how many
    /// level parameters and how many parameters it declares
    pub blocks: std::sync::Arc<[(BlockId, u32, u32)]>,
}

/// What hides an item of the module wherever a text of one declaration is shown, beside the variables of the text's
/// context. It is the same for every text of the declaration, whenever it is printed, but for what [`shows::Cx::place`] adds.
#[derive(Clone, Debug, Default)]
pub(crate) struct Place {
    /// [`shows::Elab::where_names`], and what [`shows::Cx::place`] adds
    pub where_names: std::sync::Arc<[std::sync::Arc<str>]>,
    /// [`shows::Elab::declared`]
    pub declared: std::sync::Arc<[std::sync::Arc<str>]>,
    /// the `module _` blocks that the declaration stands in ([`shows::Elab::modules`]): there the bare name of an item that was
    /// declared under some of them means the item at the blocks' own variables
    pub blocks: ModulePrefix,
    /// [`shows::Elab::level_bounds`]
    pub level_bounds: antt_text::copy::LevelBounds,
    /// [`shows::Elab::opened`]
    pub opened: std::sync::Arc<[crate::scope::OpenedHere]>,
    /// [`shows::Elab::body_symbols`]. Not the same for every text of the declaration: empty until the body is begun
    pub symbols: LineSymbols,
    /// [`shows::Elab::bodies_read`]
    pub read: BodiesRead,
    /// Of a normal form that is shown: the calls that stand for parts of it ([`crate::values::calls::WrittenCalls`]). Empty for every other text.
    pub written: std::sync::Arc<[antt_text::readback::WrittenCall]>,
    /// Of a text of a goal's record, or of what a refusal's side computes to, while it is printed: [`ContextNames::variables`] ([`Self::of_a_goal`]). Empty for every other text, and in every `Place`
    /// that a task hands on: a `Place` counts as holding no term (`crate::evacuate`).
    pub variables: (u32, std::sync::Arc<[(u32, TmId)]>),
    /// Of the same texts as `variables`: [`ContextNames::unnameable`].
    pub unnameable: std::sync::Arc<[(u32, TmId)]>,
    /// Of the same texts: [`ContextNames::helpers`].
    pub helpers: std::sync::Arc<[shown_helpers::Helper]>,
    /// By which numbers the task's metavariables are shown ([`shows::meta::MetaCxt::numbers`]).
    pub metas: antt_text::print::MetaNumbers,
    /// Of a hover's type: whatever can be shown unfolded is, however long the text comes out ([`seen::Unfolded`]). Not set for any other text.
    pub untried: bool,
    /// What is shown goes into a goal or a refusal, under which the `use` lines that it supposes are listed ([`Supposed`]).
    pub supposes: bool,
    /// No call is printed by an opened name. For two readings of a type that are held against each other.
    pub calls_stay: bool,
    /// [`shows::Elab::named_bare`]
    pub named_bare: Option<std::sync::Arc<NamedBare>>,
}

/// What a text names that writes no whole path to an item of its blocks; whether it has an `unfolding` line; and the definitions in the terms that are told of it.
pub(crate) type NamedBare = (Vec<GlobalId>, bool, Vec<DefId>);

impl Place {
    /// This place, for the texts of the goal's record whose context is `names`.
    pub(crate) fn of_a_goal(&self, names: &ContextNames) -> Place {
        let (over, variables) = &names.variables;
        Place {
            variables: (*over, variables[..].into()),
            unnameable: names.unnameable[..].into(),
            helpers: names.helpers[..].into(),
            ..self.clone()
        }
    }
}

/// How many variables a context has, and those of them that a text there can name and whose line shows a type, the outermost first: each by its level,
/// with that type, a term over the whole context. Among them an argument of a shown call that nothing tells is chosen (`shown_calls::Index::fill`).
pub(crate) type ContextVariables = (u32, Vec<(u32, TmId)>);

/// The definitions whose bodies a task's evaluation has looked through so far (`antt_terms::trace::ReadKind::Body`). Its copies share one list,
/// which grows while the task runs.
///
/// A stuck eliminator is shown as the call of such a definition alone (`shown_calls`): an eliminator that a function was compiled to comes into
/// a term by that function's unfolding. So what is shown hangs on nothing but the term and reads that the group's record lists anyway. A
/// function that the task has not unfolded, be it a twin of the one that it has, declared tomorrow or held by the session for another
/// module's sake, changes no text.
#[derive(Clone, Default)]
pub(crate) struct BodiesRead(std::sync::Arc<std::sync::Mutex<(usize, crate::hash::Set<DefId>)>>);

impl std::fmt::Debug for BodiesRead {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "the bodies read so far")
    }
}

impl BodiesRead {
    fn list(&self) -> std::sync::MutexGuard<'_, (usize, crate::hash::Set<DefId>)> {
        self.0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Takes in what `trace`, the trace of the task whose list this is, has got since the last call. (A trace only grows.)
    pub(crate) fn note(&self, trace: &antt_terms::trace::Trace) {
        let mut list = self.list();
        let from = list.0;
        for read in &trace.reads[from..] {
            if let (antt_terms::trace::ReadKind::Body, antt_terms::globals::ItemRef::Def(d)) =
                (read.kind, read.item())
            {
                list.1.insert(d);
            }
        }
        list.0 = trace.reads.len();
    }

    /// A list of its own that holds what this one holds now, and what `trace`, another task's, holds.
    pub(crate) fn and(&self, trace: &antt_terms::trace::Trace) -> BodiesRead {
        let both = self.and_what_comes();
        both.note(trace);
        both
    }

    /// A list for another task, which begins with what this one holds now.
    fn and_what_comes(&self) -> BodiesRead {
        let held = (0, self.list().1.clone());
        BodiesRead(std::sync::Arc::new(std::sync::Mutex::new(held)))
    }

    pub(crate) fn holds(&self, d: DefId) -> bool {
        self.list().1.contains(&d)
    }
}

/// One `module _` block of one file of the session.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct BlockId {
    pub file: crate::scope::FileId,
    pub module: crate::scope::ModuleId,
}

impl ModulePrefix {
    pub(crate) fn take(&self, passes: &ast::Passes) -> bool {
        Self::first_takes(&self.blocks, passes)
    }

    pub(crate) fn first_takes(blocks: &[(BlockId, u32, u32)], passes: &ast::Passes) -> bool {
        let given = passes.levels().len();
        given > 0 && Self::lines_may_give(blocks).any(|it| it.0 as usize == given)
    }

    pub(crate) fn lines_may_give(
        blocks: &[(BlockId, u32, u32)],
    ) -> impl Iterator<Item = (u32, u32)> {
        antt_tree::rows::Block::lines_may_give(blocks.iter().map(crate::trees::rows::block))
    }

    /// How many level parameters the file's `module` line has, if it is among the blocks.
    pub(crate) fn levels_of_the_line(&self) -> u32 {
        let line = |it: &&(BlockId, u32, u32)| it.0.module == crate::scope::ModuleId::OF_THE_LINE;
        self.blocks.first().filter(line).map_or(0, |it| it.1)
    }

    /// How many parameters the blocks declare between them.
    pub fn params(&self) -> u32 {
        self.blocks.iter().map(|b| b.2).sum()
    }
}

/// Whether `head` is an operator that `text`, an application's source text, applies in operator form
/// (`a ∈ s`): its name is an operator's and the text nowhere spells that name with its holes
/// (`◌∈◌`, as an application by name does, qualified or projected, unless the field was
/// renamed on opening). Braces cannot be written inside that form. A test on the text, so it
/// errs where an operand spells the name (the note is dropped) and where the head is applied by
/// a name it was renamed to on import (the note is added); s5 §5.10 lists both.
pub(crate) fn in_operator_form(head: &str, text: &str) -> bool {
    let name = head.rsplit('.').next().unwrap_or(head);
    crate::fixity::is_operator_name(name) && !text.contains(name)
}

/// Whether `text`, an application's source text, projects the field of the projection function
/// `head` (`R.f`) by writing `.f`; an opened field is applied under a name of its own instead.
pub(crate) fn writes_the_projection(head: &str, text: &str) -> bool {
    let field = head.rsplit('.').next().unwrap_or(head);
    let dotted = format!(".{field}");
    if text.contains(&format!(".«{field}»")) {
        return true;
    }
    // (`.map` itself, not the start of `.mapped`)
    text.match_indices(&dotted).any(|(i, _)| {
        !text[i + dotted.len()..]
            .chars()
            .next()
            .is_some_and(|c| c.is_alphanumeric() || matches!(c, '_' | '◌' | '\'' | '·' | '-'))
    })
}

/// The kernel object behind a surface global.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub enum KernelRef {
    Def(DefId),
    /// a definition that is opaque, or whose body unfolds one that is (spec §4.14): the kernel's SEALED
    /// constant `c : A [ψ ↦ u]`. A mention of the name is the reference `c`, which the kernel reads as `out_s` of
    /// the constant (`docs/kernel/sealed.md`): it is `u`, the definition's body, where `ψ` is assumed, and stuck elsewhere
    Sealed(DefId),
    Sort(SortRef),
    Con(ConRef),
    Record(RecordId),
    /// a record field's projection function — the definition `R.f` written as a name denotes
    /// (spec §4.9, Appendix B; `.f` on a record value is resolved by name against the value's
    /// type, not through this)
    Field(DefId),
    /// a `ruleset`: nothing in the kernel; its members are in the row ([`Global::set`])
    Set,
    /// a tactic: nothing in the kernel. The number finds its code in the table ([`Table::tactic`])
    Tactic(u32),
    /// declared to the scope checker but not admitted by the kernel (it had holes or an error):
    /// a dependent of it cannot be elaborated
    Unadmitted,
    /// a definition, record or field of a cached module whose kernel item has not entered the session yet (`crate::by_need`). The number
    /// finds in the table what the kernel will call the item, and where it lies ([`Table::waiting`])
    Waiting(u32),
}

impl KernelRef {
    /// The kernel item as a map's key; a field's projection function, and a sealed constant, as the definition that it is. `None` if
    /// the row stands for no item.
    fn key(self) -> Option<(u8, u32, u32)> {
        match self {
            KernelRef::Def(d) | KernelRef::Field(d) | KernelRef::Sealed(d) => Some((0, d.0, 0)),
            KernelRef::Sort(s) => Some((1, s.data.0, s.sort)),
            KernelRef::Con(c) => Some((2, c.data.0, c.con)),
            KernelRef::Record(r) => Some((3, r.0, 0)),
            KernelRef::Set
            | KernelRef::Tactic(_)
            | KernelRef::Unadmitted
            | KernelRef::Waiting(_) => None,
        }
    }
}

/// For each place, and each name declared there: the last ADMITTED row's kernel object (`Unadmitted`
/// if there is none), and whether a refused row stands there ([`Table::kernel_by_place`]). (Rows are kept by name as well as by place, because a
/// host can fill a whole module at one place.)
pub(crate) struct ByPlace(Map<Span, Map<String, (KernelRef, bool)>>);

impl ByPlace {
    fn of_rows<'t>(rows: impl Iterator<Item = &'t Global>) -> ByPlace {
        let mut at: Map<Span, Map<String, (KernelRef, bool)>> = Map::default();
        for g in rows {
            let here = at.entry(g.site.span).or_default();
            if !here.contains_key(&g.name) {
                here.insert(g.name.clone(), (g.kernel, false));
            }
            let (admitted, refused) = here.get_mut(&g.name).expect("it has just been put there");
            match g.kernel {
                KernelRef::Unadmitted => *refused = true,
                held => *admitted = held,
            }
        }
        ByPlace(at)
    }

    /// What the kernel holds for the report of `name` at `place`; `stands`: it is admitted, or
    /// admitted by its signature alone.
    ///
    /// Generated names may share an anchor, and there the name tells two declarations apart. A
    /// front end chooses its places, and can also declare one name twice at one place. A report
    /// that stands gets the last admitted row of its name there: a refused row does not hide it.
    /// One that does not stand gets that row only if no refused row, which would be its own, stands
    /// there. (A rejected data type whose type the kernel holds has one row, an admitted one.) Of
    /// two admitted rows the later answers: right for a later group's report, wrong for the earlier
    /// one's. So two declarations of one name are to have a place each.
    pub(crate) fn of(&self, place: Span, name: &str, stands: bool) -> Option<KernelRef> {
        let (admitted, refused) = *self.0.get(&place)?.get(name)?;
        Some(if stands || !refused {
            admitted
        } else {
            KernelRef::Unadmitted
        })
    }
}

/// Whether sort number `sort` of `decl` has a constructor that was declared as `name`.
fn has_a_constructor_named(decl: &antt_terms::data::DataDecl, sort: u32, name: &str) -> bool {
    (decl.cons.iter()).any(|c| c.sort == sort && c.name.rsplit('.').next() == Some(name))
}

/// [`shows::Elab::underived`]'s two families of reason.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnderivedWhy {
    /// the signature qualifies; its generated definitions were refused when it was declared (that
    /// declaration's own error says which and why): whoever wants one rests on that declaration
    Refused,
    /// nothing of that kind is derived for a signature of its shape
    Shape,
}

/// The code behind the tactics' rows, each with what stands for that code in the cache ([`Table::enter_tactic`]).
#[derive(Default)]
struct Tactics(crate::appended::Appended<(std::sync::Arc<dyn crate::tactic::Tactic>, String)>);

impl std::fmt::Debug for Tactics {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} tactic(s)", self.0.len())
    }
}

/// The session's table of globals, indexed by the scope checker's [`GlobalId`], as one thread has it: what all threads share ([`Shared`], whose fields it
/// derefs to), and what is this thread's alone.
#[allow(
    clippy::disallowed_fields,
    reason = "the table's own code: the impls that #[derive] writes"
)]
#[derive(Debug, Default)]
pub struct Table {
    shared: std::sync::Arc<Shared>,
    pub(crate) common: std::sync::Arc<Common>,
    /// [`Table::came_since`]
    log: parts::Log,
    /// how many rows [`Table::kernel_by_place`] and [`Table::kernel_by_place_since`] have walked, for a test of what a host's session costs
    #[cfg(test)]
    pub(crate) rows_walked_by_place: std::cell::Cell<u64>,
    /// while a module of an import graph is elaborated: how its definitions are numbered ([`Table::number_the_next`])
    numbers: std::cell::Cell<Option<Numbers>>,
    /// while a top-level group runs ([`Table::begin_a_run`]): the items that it asked for and that had not entered; `None` otherwise
    missed: std::cell::RefCell<Option<Vec<(usize, u32)>>>,
    /// a module that is still to be opened, of whose items one may have a name that was looked up: a miss too
    pub(crate) asked_of_the_unopened: std::cell::Cell<Option<usize>>,
    /// the items of which the runs that count have asked how they are written, where files may tell ([`around::Around::told_by_files`])
    pub(crate) asked_around: std::cell::RefCell<std::collections::BTreeSet<String>>,
    /// of the group whose record is judged: the reads that its look-ups make ([`crate::records::ReadKind::Instances`])
    pub(crate) instances_in_scope: Vec<crate::records::Read>,
    /// The holes of the text of the top-level group that is being admitted, in the order of their places ([`crate::scope::Scoped::holes`]): by its rank among them a hole is
    /// numbered, in its goal's id and wherever it is shown. It says nothing of any other declaration
    pub(crate) holes_of_the_group: meta::HolesOfTheText,
    supposed: std::cell::RefCell<Supposing>,
    /// while a trial run of the help with `unfolding` is under way, whose prints get less work (`seen.rs`, `MOST_MEASURED`)
    pub(crate) in_a_trial: std::cell::Cell<bool>,
    /// the module that is being checked, for whatever is printed meanwhile: its own items are written as they
    /// are written inside it. It is the default, no module, while none is being checked
    pub home: antt_text::show::Home,
    /// [`crate::session::CheckOptions::implicits_shown`] holds for that module
    pub(crate) implicits_shown: bool,
    /// While a recorded group is elaborated ([`Table::watch_rows`]): the watch's number. 0 while there is no watch
    watch: std::cell::Cell<u64>,
    /// how many watches have begun
    watches: std::cell::Cell<u64>,
    /// by row: the last watch that it was handed out under, so that a watch lists a row once
    noted: Vec<std::cell::Cell<u64>>,
    is_a_hand: bool,
    /// [`Table::begins_to_load`]
    is_loading: bool,
    /// on a hand: the last of its own definitions that `shown_calls` has read, and what the index has said since of memos and steps
    shown_to_the_hand: std::cell::RefCell<hand::ShownSoFar>,
    /// `noted`, on a hand
    noted_here: std::cell::RefCell<Map<GlobalId, u64>>,
    /// the rows that the watch has stamped
    watched: std::cell::RefCell<Watched>,
    watched_aside: std::cell::RefCell<Watched>,
    /// what [`Table::header_says`] goes by
    header: std::sync::Arc<Header>,
    /// while a group is admitted: the spellings of `header` that the group's own text binds ([`Table::group_binds`])
    header_rebound: Vec<String>,
    /// while a group is admitted: what its own text binds ([`Table::group_binds`]), one entry for each group in hand, the innermost last
    group_bound: Vec<std::sync::Arc<GroupBinds>>,
    /// how many stands have been taken ([`Table::stand`]): what is written now is stamped with it
    now: u32,
    /// where this table stands, if it was put back to a stand ([`Table::stand_at`])
    cut: Option<hand::Cut>,
    /// [`Table::promised_looks`]
    promised_looks: std::cell::RefCell<crate::hash::Set<GlobalId>>,
}

/// What the hands of one [`Table`] share ([`Table::hand`]). It cannot be written while a hand lives.
#[allow(
    clippy::disallowed_fields,
    reason = "the table's own code: the impls that #[derive] writes"
)]
#[derive(Debug, Default)]
pub struct Shared {
    /// the id of the first of `rows`
    first: u32,
    /// whether other parts have been set aside ([`Table::set_aside`])
    is_a_part: bool,
    /// [`Table::for_a_walk`]
    is_a_walks: bool,
    /// [`crate::session::CheckOptions::folds`]
    pub(crate) folds: Option<fn(&str) -> bool>,
    /// [`crate::session::CheckOptions::heads`]
    pub(crate) heads: Option<fn(&str) -> bool>,
    /// [`crate::session::CheckOptions::parts_of_the_goal`]
    pub(crate) parts_of_the_goal: Vec<crate::session::WantedArgument>,
    /// [`crate::session::CheckOptions::types_within`]
    pub(crate) types_within: Option<Span>,
    /// [`crate::session::CheckOptions::computed_types`]
    pub(crate) computed_types: bool,
    /// [`crate::session::CheckOptions::normal_form_of`]
    pub(crate) normal_form_of: Option<crate::session::TermAsked>,
    /// [`crate::session::FaultAt::NoCallShown`]: no eliminator is shown as a call
    #[cfg(test)]
    pub(crate) no_call_shown: bool,
    /// one cell per name, at its [`GlobalId`]: made empty when the name is DECLARED
    /// ([`Table::declare`]), written once when what it denotes is settled ([`Table::fill`]: for an
    /// elaborated group, after elaboration and the kernel), and never written again but by
    /// [`Table::rename`] and [`Table::unadmit_since`]. (Only [`Table::roll_back`] takes a cell away, or
    /// empties one, which is then filled anew.)
    rows: Vec<RowCell>,
    /// per cell of `rows`: what the cache calls the row and the hash of its interface record
    /// ([`Table::stable_name`], [`Table::rhash`]), each worked out when first asked for
    memo: Vec<RowMemo>,
    /// per cell of `rows`: when it was filled and settled, and whether it is promised
    came: Vec<hand::Came>,
    /// how many rows are promised ([`Table::promise`])
    promised: usize,
    /// [`Table::out_of_turn`]
    out_of_turn: Map<DefId, u32>,
    /// those rows, by the kernel's names for them
    promised_names: crate::hash::TextMap<std::sync::Arc<str>, GlobalId>,
    /// the kernel items that came while a stand was held, each with its stamp ([`Table::had_come`])
    came_lately: Map<antt_terms::globals::ItemRef, u32>,
    /// the NAMES of the definitions admitted WITHOUT their body under `--allow-holes`: by kernel id,
    /// the kernel-name prefix of the module that declared each (`None` for the entry file) and its
    /// declared name — for the report's `depends_on_holes`. WHICH definitions have no body is asked
    /// of the kernel. An axiom's name is here too, with or without the flag
    pub assumed: std::collections::BTreeMap<u32, (Option<String>, String)>,
    /// In a session of many modules: whether the module in hand reaches one that has a declaration with holes. `None`: the session holds only what it reaches.
    pub(crate) reaches_a_hole: Option<bool>,
    /// those of `assumed` that are AXIOMS, by kernel id: the kernel does not tell an axiom from a declaration
    /// with holes that stands in by its signature. Written where an axiom is admitted, and where a row that comes from the cache says that it
    /// is one ([`Global::axiom`])
    pub axioms: std::collections::BTreeSet<u32>,
    /// §6.7's derived definitions, per SORT of each data declaration that qualified (by
    /// `(DataId.0, sort index)`; a mutual signature has one entry per sort)
    pub derived: std::collections::BTreeMap<(u32, u32), derived::SortDerived>,
    /// the built-in prelude's ids once it is elaborated (the compiler of matches states its index
    /// equations with its `Id`, matches §7.2); `None` while the prelude itself is checked
    pub prim: Option<crate::session::Prim>,
    /// the entry of each admitted record's each field (its projection function `R.f`), by kernel
    /// record and field index: where `r.f` and a record literal find the field's implicit
    /// skeleton (spec §4.11 — a field's type is a declared telescope)
    pub fields: Map<(antt_terms::syntax::RecordId, u32), GlobalId>,
    /// the kernel signature each admitted data declaration was installed from, by id: the
    /// module's artifact carries it (`antt_text::binary`), since the kernel keeps only what it
    /// derived from it
    pub data_sigs: Map<DataId, antt_terms::data::DataSig>,
    /// whether the signatures of LOADED data declarations are kept there too: for a run that writes some of them again
    /// ([`crate::carried`])
    pub(crate) keeps_loaded_signatures: bool,
    /// [`Table::native_warnings`]
    native_warnings: Vec<crate::session::native_walk::NativeWarning>,
    /// the built-in modules that were loaded from the cache, without the children of those
    pub(crate) built_in_from_cache: Vec<String>,
    /// the whole names of the child modules of the native extensions that the session has enabled
    pub(crate) native_children: Vec<&'static str>,
    /// the directory of the admitted data declarations among the rows
    /// (`crate::directory::DataDir`), kept up to date by [`Table::index_data`]
    pub(crate) data_dir: crate::directory::DataDir,
    /// the ids of the rows in the order they were FILLED, for listing a module's or a group's
    /// own rows ([`Table::entered_since`]) and for whatever takes rows in as they come
    /// (`data_dir`), without assuming that this order is table position
    entered: Vec<GlobalId>,
    /// a number that no other such list of the session has, nor this one once it is cut back
    entered_as: u64,
    /// of the rows that were declared under a `module _` block and that stand for a kernel item: which row stands for
    /// which item, the first that was filled if several do ([`Table::row_in_a_block`]). No other row is left unlisted:
    /// [`Table::roll_back`] takes out the rows that were filled last, so a listed row goes only with every later row
    /// for its item, and [`Table::unadmit_since`] turns every row of an item that the kernel has withdrawn
    in_blocks: Map<(u8, u32, u32), GlobalId>,
    /// Which row stands for which kernel item, the first that was filled, for the printer ([`Table::telescopes`]); kept as
    /// `in_blocks` is. Every such row is listed, also one with no implicit position: that it has none tells in how an application of
    /// the item is printed. A program that loads a library holds tens of thousands of rows, so this is kept small: the
    /// definitions' rows by the definition's number (`u32::MAX`: none), four bytes each, and the few others in a map.
    rows_of_definitions: parts::ByDefinition,
    rows_of_other_items: Map<(u8, u32, u32), GlobalId>,
    /// while a module of an import graph is checked: the first segments of the names of the built-in
    /// modules and of those modules it reaches through its imports that brought the kernel an item
    /// ([`Table::module_named`]); `None` otherwise
    pub reach: Option<reached::Reached>,
    /// while a module of an import graph is elaborated, and for an entry file after its check too: what lies around it, for how an item is written to whose
    /// module no path leads from it ([`Table::out_of_reach`]); `None` otherwise
    pub around: Option<around::Around>,
    /// In a host's entry, where `around` is `None`: the session's modules: those that the entry's import lines loaded and those that it has begun ([`Table::in_an_entry_over`]).
    /// For [`Table::module_of`] alone: nothing is printed or decided by it.
    modules_of_an_entry: Option<std::sync::Arc<around::Nodes>>,
    /// the parts of the names of the operators among `declared_here`'s names
    declared_parts: hand::Since,
    /// the module that is being checked; the names that its `open` lines have brought so far; and the parts of the names of the
    /// operators among them ([`Table::opens_brought`])
    opened: (std::sync::Arc<str>, hand::Since, hand::Since),
    /// the module that is being checked ([`antt_text::show::Home::prefix`]), and the bare names that its groups have declared so far
    /// ([`Table::group_declares`])
    declared_here: (std::sync::Arc<str>, hand::Since),
}

/// What a header says of bare names ([`Table::header_read`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct Header {
    /// the module that it was told of ([`antt_text::show::Home::prefix`])
    of: std::sync::Arc<str>,
    says: HeaderSays,
    /// of its spellings, the first segments of the header's qualifiers, sorted ([`Table::header_qualifiers_read`])
    qualifiers: Vec<String>,
    /// [`crate::scope::Admit::patterns_brought`]
    patterns: Vec<(String, GlobalId)>,
    /// the parts of the names of the operators among those spellings ([`parts_of`])
    parts: std::collections::BTreeSet<String>,
}

pub(crate) type HeaderAside = (std::sync::Arc<Header>, antt_text::show::Home);

/// What a row waits for ([`KernelRef::Waiting`]): an item of a cached module that has not entered the kernel.
#[derive(Clone, Debug)]
pub(crate) struct Waiting {
    pub row: GlobalId,
    /// what the kernel will call it
    pub name: std::sync::Arc<str>,
    /// whether it is a sealed constant ([`KernelRef::Sealed`]); else a plain definition ([`KernelRef::Def`]), a record or a field
    pub sealed: bool,
    /// where it lies: its module, by the loader's number, and its number in the body of the module's checked file (`crate::by_need`)
    pub item: (usize, u32),
}

/// How the definitions of the module that is being elaborated are numbered ([`Table::number_the_next`]).
#[derive(Clone, Copy, Debug)]
struct Numbers {
    /// the numbers of the module's first definition and of its last that has one of its own ([`crate::session::numbered`])
    first: u128,
    last: u128,
    /// how many definitions of the module the kernel holds for good, of those that came before the mark `upto` ([`Table::items_so_far`])
    counted: u128,
    /// (`usize::MAX` on a hand, which counts what it has admitted itself)
    upto: usize,
    /// the place of the top-level group in hand
    place: u32,
}

/// Where a promise's three numbers begin among those of its group: above its body's own definitions.
const PROMISED: u128 = 1 << 31;

/// What a [`Table`] holds of the one module that it is set for: what a reader of that module knows, by which a text is printed for such a reader. Each field is
/// the table's field of that name ([`Table::set_for_no_module`]). A new field of the table that is about one module belongs here too.
pub(crate) struct SetFor {
    home: antt_text::show::Home,
    implicits_shown: bool,
    reach: Option<reached::Reached>,
    around: Option<around::Around>,
    header: std::sync::Arc<Header>,
    declared_here: (std::sync::Arc<str>, hand::Since),
    declared_parts: hand::Since,
    opened: (std::sync::Arc<str>, hand::Since, hand::Since),
}

/// What the text of one group binds ([`Table::group_binds`]). It is put together once for a group: a question about it is asked for each name
/// that the group's report shows, and a group can bind thousands.
#[derive(Debug)]
struct GroupBinds {
    all: Binds,
    /// the parts of the names of the operators among its names ([`parts_of`])
    parts: crate::hash::TextSet<String>,
}

/// What is asked of the header of the module in hand about a word ([`Table::header_says`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OfTheHeader {
    /// A `use` line brings the spelling: as a name, its own or an `as` name, of one item or of several, or as what the names behind a qualifier begin with. Or a group of the
    /// module, the one in hand or one above it, declares it, admitted or not ([`Table::group_declares`]). Not a spelling that the header brings and a binder of the group in hand
    /// hides ([`Table::group_binds`]). So the answer follows from the text of the header, of the group and of the declarations above it. (With one exception: a group further
    /// down that the scope check refuses declares its names as it is refused, and whether it is refused can hang on what other modules hold.)
    Brings,
    /// The same as a pattern reads the word, which looks at no binder of the group. The display asks so too, of a variable that cannot be written at the
    /// place ([`kept_from_an_unwritable_binder`]). Not a word that is only the first segment of a qualifier, which a pattern binds like any word.
    InAPattern,
    /// it is a part of the name of an operator that a `use` line brings, that such a group declares, or that the group in hand binds: `x` under `◌x◌`; or the word of a syntax that a line brings
    APart,
    /// The header's ways, as they stand for the group in hand, hold a start that is so written and stands for one item (`antt_text::show::Start`). They hold none for a qualifier,
    /// a name of several constructors, a ruleset, a tactic, or a word that the module's text takes or the group binds. This also hangs on what the header's modules hold.
    AsOneItem,
    /// A name or an operator's part in the text, or in its scope, is spelled so. The empty word: there is a text.
    AWord,
    /// a declaration or an `open` line somewhere in the text takes the word, which is no operator's name
    Declared,
    /// The word is the first segment of a qualifier and also the name of an item that a `use` line brings. Of `Prim`, also where a group declares that name.
    AsAName,
    /// the module has a child of that name; told of `Prim` alone
    AChild,
    /// the word names a module before a dot: a qualifier's first segment, or a child of the module
    AModule,
    /// A path can begin with it where no variable is called so: it names a module, the module's own library, or a library with which a `use` line begins or from which the
    /// module takes names. (The other dependencies and mounts: [`Table::begins_a_path`].)
    BeginsAPath,
    /// an item's whole name, a space, and the module of the header that passes it on, or nothing ([`Table::passes_on`])
    PassedOn,
    /// an operator's whole name, a space, and the fixity that its module gives it
    AFixity,
    /// [`antt_text::show::Ways::a_block_has`]; `alone` if the word ends in a dot
    InABlock,
}

impl OfTheHeader {
    /// What stands before the word in the name of a recorded read. No spelling begins so, but for the last.
    const WORDS: [(OfTheHeader, &str); 13] = [
        (OfTheHeader::InABlock, "in a block: "),
        (OfTheHeader::InAPattern, "in a pattern: "),
        (OfTheHeader::APart, "a part: "),
        (OfTheHeader::AsOneItem, "as one item: "),
        (OfTheHeader::AWord, "a word: "),
        (OfTheHeader::Declared, "declared: "),
        (OfTheHeader::AsAName, "a name: "),
        (OfTheHeader::AChild, "a child: "),
        (OfTheHeader::AModule, "a module: "),
        (OfTheHeader::BeginsAPath, "begins a path: "),
        (OfTheHeader::PassedOn, "passed on: "),
        (OfTheHeader::AFixity, "a fixity: "),
        (OfTheHeader::Brings, ""),
    ];

    /// The name of the read ([`crate::records::ReadKind::HeaderBrings`]) of this question about `word`.
    pub(crate) fn read_of(self, word: &str) -> String {
        let before = Self::WORDS.iter().find(|it| it.0 == self);
        format!("{}{word}", before.expect("each has its words").1)
    }

    /// The inverse of [`OfTheHeader::read_of`].
    pub(crate) fn asked_by(read: &str) -> (OfTheHeader, &str) {
        let asked = |&(of, before)| Some((of, read.strip_prefix(before)?));
        (Self::WORDS.iter().find_map(asked)).expect("the last fits")
    }
}

/// Whole names, sorted, each with the length of its module's name.
pub type PassedOn = std::sync::Arc<[(Box<str>, usize)]>;

/// What a header says of words ([`crate::scope::Admit::header_brings`]). Each list is sorted.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct HeaderSays {
    pub spellings: Vec<String>,
    /// the questions that the header's text answers yes, each with its word
    pub words: Vec<(OfTheHeader, String)>,
    /// An item's whole name, and the module from which the header takes names and which passes it on. An item is listed once at most. Empty for a host's term.
    pub passed_on: Vec<(String, String)>,
    /// More such items, by the module that passes them on. One counts unless its own module is among `taken_from`.
    pub passed_on_by: Vec<(String, PassedOn)>,
    /// the modules from which the header takes names
    pub taken_from: Vec<String>,
    /// [`antt_text::show::Home::openers`]
    pub openers: Vec<String>,
}

impl HeaderSays {
    pub(crate) fn sort(&mut self) {
        self.spellings.sort();
        self.spellings.dedup();
        self.words.sort();
        self.words.dedup();
        self.passed_on.sort();
        self.taken_from.sort();
        self.openers.sort();
        self.openers.dedup();
    }
}

/// [`Supposed`] of the group in hand: for the goals of each hole, by its place, and for its other prints (`None`).
#[derive(Debug, Default)]
pub(crate) struct Supposing {
    now: Option<(u32, u32)>,
    by_hole: std::collections::BTreeMap<Option<(u32, u32)>, Supposed>,
    /// For all of them, by the item's path: the levels that its line gives to the module (`None`: it gives none), and whether the item was met at others too.
    levels: Vec<(String, Option<String>, bool)>,
    /// Likewise, of an item that has no other way: the levels, and at which byte of the path the module ends that gets them.
    applied: std::collections::BTreeMap<String, (String, usize)>,
}

impl Supposing {
    pub(crate) fn is_of_a_goal(&self) -> bool {
        self.now.is_some()
    }

    pub(crate) fn left_blank(&self, hole: Span) -> bool {
        (self.by_hole.get(&Some((hole.start, hole.end)))).is_some_and(|it| it.left_blank)
    }

    pub(crate) fn now(&mut self) -> &mut Supposed {
        self.by_hole.entry(self.now).or_default()
    }

    pub(crate) fn is_settled(&self, path: &str) -> bool {
        self.levels.iter().any(|it| it.0 == path)
    }

    /// Whether the line that brings `path` gives the levels `met`. The first call settles what it gives: `met` if `wanted`, else none. `None`: there is no such line, or it gives none.
    pub(crate) fn gives(&mut self, path: &str, met: Option<&str>, wanted: bool) -> Option<bool> {
        let name = path.rsplit('.').next().unwrap_or(path);
        self.now().lines.get(name).filter(|it| *it == path)?;
        if !self.is_settled(path) {
            let gives = met.filter(|_| wanted).map(str::to_string);
            self.levels.push((path.to_string(), gives, false));
        }
        let (_, gives, at_others) = self.levels.iter_mut().find(|it| it.0 == path)?;
        let those = gives.as_deref()? == met.unwrap_or_default();
        *at_others |= !those;
        Some(those)
    }

    /// Whether a line `from module {levels} use rest` is supposed from now on. Not if it gives other levels already.
    pub(crate) fn applies(&mut self, (module, rest): (&str, &str), levels: &str) -> bool {
        let (path, gives) = (format!("{module}.{rest}"), (levels.into(), module.len()));
        let free = self.applied.get(&path).is_none_or(|it| *it == gives);
        let takes = free && self.now().takes(&path);
        (self.applied).extend(takes.then_some((path, gives)));
        takes
    }

    /// How many are settled.
    pub(crate) fn settled(&self) -> usize {
        self.levels.len()
    }

    /// Of those that were settled after the first `from`, the lines of items that were met at other levels too give none from now on. Whether there were any: what was printed since is then void.
    pub(crate) fn unsettles(&mut self, from: usize) -> bool {
        let twice = self.levels.iter_mut().skip(from).filter(|it| it.2);
        twice.filter_map(|it| it.1.take()).count() > 0
    }

    /// The lines for the prints of `hole`, one for each module and levels. `hidden`: whether something of the file's hides that library.
    pub(crate) fn lines(
        &mut self,
        hole: Option<Span>,
        hidden: impl Fn(&str) -> bool,
    ) -> Vec<crate::message::Import> {
        let hole = hole.map(|at| (at.start, at.end));
        let of = &self.by_hole.entry(hole).or_default().lines;
        let mut by_module = std::collections::BTreeMap::<_, Vec<String>>::new();
        for (name, path) in of {
            let own = || {
                let levels = self.levels.iter().find(|it| it.0 == *path);
                let levels = levels.and_then(|it| it.1.as_deref());
                (levels, path.len() - name.len() - 1)
            };
            let (levels, ends) =
                (self.applied.get(path)).map_or_else(own, |it| (Some(&*it.0), it.1));
            (by_module.entry((&path[..ends], levels)).or_default()).push(path[ends + 1..].into());
        }
        let line = |((path, levels), names): ((&str, Option<&str>), _)| {
            let library = antt_text::show::first_name(path);
            let behind_package = of.contains_key(library) || hidden(library);
            crate::message::Import::supposed(path, levels, behind_package, names)
        };
        by_module.into_iter().map(line).collect()
    }
}

/// While it lives, what is printed is of a goal ([`Table::printing_a_goal`]).
pub(crate) struct PrintingAGoal<'t>(&'t Table);

impl Drop for PrintingAGoal<'_> {
    fn drop(&mut self) {
        self.0.supposed().now = None;
    }
}

/// The `use` lines that some prints suppose: by the last name that one brings, its path. And the words that a print has used otherwise, which no such line may bring any
/// more. The first print that wants a name has it.
#[derive(Debug, Default)]
pub(crate) struct Supposed {
    lines: std::collections::BTreeMap<String, String>,
    barred: crate::hash::TextSet<String>,
    /// [`crate::report::Goal::left_blank`]
    pub(crate) left_blank: bool,
}

impl Supposed {
    /// Whether a line brings an operator with the part `word`, or, unless `as_a_part`, `word` itself. If none does, none will.
    pub(crate) fn has_or_bars(&mut self, word: &str, as_a_part: bool) -> bool {
        use antt_text::atoms::{atoms, has_a_hole};
        // (a barred word is the part of no operator, and `takes` adds none; a plain line of that word may stand from before)
        if self.barred.contains(word) {
            return !as_a_part && !has_a_hole(word) && self.lines.contains_key(word);
        }
        let brings =
            |name: &String| (has_a_hole(name) || !as_a_part) && atoms(name).any(|it| it == word);
        let has = self.lines.keys().any(brings);
        if !has {
            self.barred.insert(word.to_string());
        }
        has
    }

    /// Whether the last name of `path` may stand for it, from now on.
    pub(crate) fn takes(&mut self, path: &str) -> bool {
        let name = path.rsplit('.').next().unwrap_or(path);
        if let Some(taken) = self.lines.get(name) {
            return taken == path;
        }
        let atoms = antt_text::atoms::atoms;
        let free = atoms(name).all(|part| {
            !self.barred.contains(part) && !self.lines.keys().any(|n| atoms(n).any(|p| p == part))
        });
        if free {
            self.lines.insert(name.into(), path.into());
        }
        free
    }
}

/// What a group's text binds ([`crate::scope::Admit::binds`]).
#[derive(Clone, Debug, Default)]
pub struct Binds {
    pub names: std::collections::BTreeSet<String>,
    /// the words that a pattern writes as a label, `{x = p}`
    pub labels: std::collections::BTreeSet<String>,
    /// it is a record with a line `open f use *`, below which a word that nothing else spells may mean a field of `f`
    pub by_a_star: bool,
    /// the nearest named block around it, `X.Y.`
    pub within: String,
    /// in a text with named blocks: what is covered where it stands ([`antt_text::show::Ways::but_not`])
    pub covered: Option<Vec<String>>,
}

/// The parts of `name`, if it is an operator's name as the reader of operators judges that ([`crate::fixity::is_operator_name`]): `if`, `then` and
/// `else` of `if◌then◌else◌`. None of any other name.
pub(crate) fn parts_of(name: &str) -> impl Iterator<Item = &str> {
    // (asked of every name in scope for every name that is shown: a name that is no operator's is not cut at all)
    let operator = crate::fixity::is_operator_name(name);
    antt_text::atoms::atoms(if operator { name } else { "" })
}

/// The parts of the names of the prelude's operators, `¬◌`, `∥◌∥₁` and `∣◌∣₁`, which are in scope in every text. A test holds the list to the prelude's text
/// (`tests::late_names`).
pub(crate) const PARTS_OF_THE_PRELUDES_OPERATORS: [&str; 5] = ["¬", "∥", "∥₁", "∣", "∣₁"];

/// Hashes to which the cache holds what it keeps: they cover the names of bound variables.
#[derive(Debug)]
struct ForTheCache(antt_text::digest::Digests);

impl Default for ForTheCache {
    fn default() -> ForTheCache {
        ForTheCache(antt_text::digest::Digests::with_bound_names())
    }
}

/// The bit of a watch's number that says it is set aside ([`Table::with_the_watch_set_aside`]).
const ASIDE: u64 = 1 << 63;

/// Row ids in the order in which a watch first saw the rows, each with the place in antt's own code
/// (file, line, column of the call) that asked. (A row taken back and entered again stands twice.)
pub(crate) type Watched = Vec<(u32, &'static std::panic::Location<'static>)>;

/// A cell of the [`Table`]: empty, or a name's row.
pub(crate) type RowCell = std::sync::OnceLock<Global>;

/// What the cache asks of a row again and again, kept once it has been worked out.
#[derive(Debug, Default)]
struct RowMemo {
    name: std::sync::OnceLock<std::sync::Arc<str>>,
    rhash: std::sync::OnceLock<antt_text::hash::Digest>,
}

/// A row that has been declared and is still to be filled: [`Table::fill`] takes it, so no row is
/// filled twice. (The compiler warns only of one thrown away where [`Table::declare`] is called.
/// One that is kept and then dropped leaves its cell empty: whoever keeps tokens checks that none is
/// left, as the session's `admit` does.)
#[must_use = "a declared row must be filled (Table::fill): reading it while it is empty panics"]
#[derive(Debug)]
pub struct Unfilled(GlobalId);

impl Unfilled {
    /// The id the name has from now on.
    pub fn id(&self) -> GlobalId {
        self.0
    }
}

/// Where a [`Table`] stood at one moment ([`Table::mark`]): [`Table::entered_since`] lists the rows
/// filled after it, [`Table::roll_back`] undoes what was done to the rows after it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowMark {
    rows: usize,
    entered: usize,
}

impl RowMark {
    /// How many rows the table held at the mark: the position of the first row pushed after it.
    pub fn rows(self) -> usize {
        self.rows
    }
}

#[allow(clippy::disallowed_fields, reason = "the table's own code")]
impl Table {
    /// Bring [`Shared::data_dir`] up to date with the rows. Call it after entering rows that may
    /// be sorts or constructors and before the next definition is compiled: to ask for the directory
    /// of a table whose directory is behind is a panic (`crate::directory::TableData::new`). The session calls it as each group's
    /// admission begins. It goes by the rows
    /// FILLED since it last ran, so a cell that is declared and still empty is nothing to it.
    pub fn index_data(&mut self, globals: &Globals) {
        let all: &mut Shared = self;
        all.data_dir
            .catch_up((all.first, &all.rows), &all.entered, globals);
    }

    /// Undo what was done to the rows since `mark`: every cell made since is taken away, and every
    /// cell made BEFORE it and filled since is emptied again and handed back, oldest fill first.
    /// For rows entered since [`Table::index_data`] last ran (a cache record's, taken out again when
    /// its install fails), never ones `data_dir` covers. A mark taken after `mark` must not be used
    /// afterward.
    pub fn roll_back(&mut self, mark: RowMark) -> Vec<Unfilled> {
        assert!(
            mark.entered >= self.data_dir.covered(),
            "internal error: the table is being cut back into rows that the directory of data declarations of the compiler of matches covers; this is a bug in antt, not in the file being checked: please report this"
        );
        let mut emptied = Vec::new();
        let list = self.common.a_list_of_fills();
        (self.entered[mark.entered..].iter()).for_each(|g| self.common.for_the_core.a_row_goes(*g));
        let all: &mut Shared = self;
        let (first, kept) = (all.first, mark.rows - all.first as usize);
        all.entered_as = list;
        for g in all.entered.drain(mark.entered..) {
            let at = (g.0 - first) as usize;
            // (what the row stood for is read before the row goes)
            let item = all.rows[at].get().and_then(|row| row.kernel.key());
            match item {
                Some((0, d, _)) if all.rows_of_definitions.get(d) == Some(g) => {
                    all.rows_of_definitions.forget(d);
                }
                Some(item) if all.rows_of_other_items.get(&item) == Some(&g) => {
                    all.rows_of_other_items.remove(&item);
                }
                _ => {}
            }
            all.promised -= usize::from(std::mem::take(&mut all.came[at]).promised);
            if at < kept {
                (all.rows[at], all.memo[at]) = (RowCell::new(), RowMemo::default());
                emptied.push(Unfilled(g));
            }
        }
        let had = all.rows.len();
        all.rows.truncate(kept);
        all.memo.truncate(kept);
        all.came.truncate(kept);
        let rows = &all.rows;
        let stays = |at: usize| at >= had || rows.get(at).is_some_and(|c| c.get().is_some());
        all.in_blocks
            .retain(|_, g| stays(g.0.wrapping_sub(first) as usize));
        self.noted.truncate(kept);
        (emptied.iter()).for_each(|it: &Unfilled| self.noted[(it.0.0 - first) as usize].set(0));
        emptied
    }

    /// The kernel has withdrawn items (`Globals::end_group`): a row filled since `mark` whose item is
    /// gone stays, under its name and its id, as an unadmitted one of the module `home`, and what the
    /// table keeps by the kernel's ids of those items goes. (Those ids are never issued again.)
    #[expect(
        clippy::disallowed_methods,
        reason = "it asks what the kernel still holds once a group's admission has ended: no group's record rests on the answer"
    )]
    pub fn unadmit_since(
        &mut self,
        mark: RowMark,
        home: &Option<std::sync::Arc<str>>,
        globals: &Globals,
    ) {
        let mut taken = false;
        for k in mark.entered..self.entered.len() {
            let g = self.entered[k];
            let held = match self.get(g).kernel {
                KernelRef::Unadmitted | KernelRef::Set | KernelRef::Tactic(_) => true,
                KernelRef::Waiting(_) => unreachable!("a load that is undone so is a whole one"),
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
                    globals.def(d).is_some()
                }
                KernelRef::Sort(s) => globals.data(s.data).is_some(),
                KernelRef::Con(c) => globals.data(c.data).is_some(),
                KernelRef::Record(r) => globals.record(r).is_some(),
            };
            if !held {
                let row = self.row_mut(g);
                let was = std::mem::replace(&mut row.kernel, KernelRef::Unadmitted);
                row.home = home.clone();
                row.axiom = false;
                self.stands_no_more_for(g, was);
                taken = true;
            }
        }
        // (also where no row was turned: the rows of a record that did not enter are rolled back by
        // then, and what they had written here is not)
        (self.assumed).retain(|d, _| globals.def(antt_terms::syntax::DefId(*d)).is_some());
        (self.axioms).retain(|d| globals.def(antt_terms::syntax::DefId(*d)).is_some());
        (self.derived).retain(|(x, _), _| globals.data(DataId(*x)).is_some());
        self.fields.retain(|(r, _), _| globals.record(*r).is_some());
        self.data_sigs.retain(|x, _| globals.data(*x).is_some());
        // (the directory is made of the rows and the kernel's declarations alone)
        if taken {
            self.data_dir = Default::default();
            self.index_data(globals);
        }
    }

    /// The row `g` stood for `was`: it is listed under that item no more, and its name and hash are worked out anew.
    fn stands_no_more_for(&mut self, g: GlobalId, was: KernelRef) {
        let at = self.at(g);
        self.common.for_the_core.a_row_goes(g);
        self.memo[at] = RowMemo::default();
        self.noted[at].set(0);
        if let Some(item) = was.key() {
            self.in_blocks.remove(&item);
            match item {
                (0, d, _) => self.rows_of_definitions.forget(d),
                _ => drop(self.rows_of_other_items.remove(&item)),
            }
        }
    }

    /// [`Table::roll_back`] where no cell made before the mark has been filled since. (Tests.)
    #[cfg(test)]
    pub fn truncate_rows(&mut self, mark: RowMark) {
        let emptied = self.roll_back(mark);
        assert!(
            emptied.is_empty(),
            "internal error: the elaborator's table was cut back over the fill of a row that was declared earlier; this is a bug in antt, not in the file being checked: please report this"
        );
    }

    /// Where the table stands now: hand it to [`Table::entered_since`] or [`Table::roll_back`].
    pub fn mark(&self) -> RowMark {
        assert_eq!(
            self.rows.len(),
            self.memo.len(),
            "internal error: the elaborator's table does not hold one memo per row; this is a bug in antt, not in the file being checked: please report this"
        );
        RowMark {
            rows: self.len(),
            entered: self.entered.len(),
        }
    }

    /// How the item of the whole name `whole` is written for a reader of the module that is being checked, where no shorter text for it can be and
    /// no path leads from that module to the item's ([`around::Around::way_to`]). `None`: by its whole name.
    /// Whoever asks keeps the answer in a read (`Recorder::out_of_reach`).
    pub fn out_of_reach(&self, whole: &str) -> Option<antt_text::show::Spelling> {
        (self.kept_by_a_block(whole)).or_else(|| self.around_for(whole)?.way_to(whole))
    }

    /// [`around::Around::as_asked`], of an item that has come: what to give [`Self::out_of_reach`] and its kin, and to keep the answer under.
    #[expect(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "whether an item is a member of a type goes with which item it is, and the type is there before it"
    )]
    pub(crate) fn as_asked<'w>(&self, g: &Globals, whole: &'w str) -> std::borrow::Cow<'w, str> {
        use antt_terms::globals::DataName;
        let a_member = |item: &str| {
            let ((of, name), ts) = (item.rsplit_once('.')?, g.terms());
            Some(match g.lookup_data(of)? {
                DataName::Record(r) => {
                    let all = g.record(r)?.fields;
                    (0..all.len()).any(|k| *ts.name_str(ts.field(all, k).0) == *name)
                }
                DataName::Sort(_) => self.sort_that_derived(g, g.lookup(item)?).is_some(),
            })
        };
        let asked = |it: &around::Around| it.as_asked(whole, |it| a_member(it) == Some(true));
        self.around.as_ref().map_or(whole.into(), asked)
    }

    fn kept_by_a_block(&self, whole: &str) -> Option<antt_text::show::Spelling> {
        (self.home.a_block_keeps(whole)).then(|| antt_text::show::Spelling::OutOfReach([].into()))
    }

    /// Whether the project lets a path of the module that is being checked begin with `word` ([`around::Around::begins_a_path`]). A host's entry knows its mounts alone.
    #[expect(clippy::disallowed_fields, reason = "whoever asks keeps the answer")]
    pub fn begins_a_path(&self, word: &str) -> bool {
        let mounted = || self.home.mounts.first_names().contains(word);
        (self.around.as_ref()).map_or_else(mounted, |it| it.begins_a_path(word))
    }

    #[expect(clippy::disallowed_fields, reason = "its callers say why")]
    fn around_for(&self, whole: &str) -> Option<&around::Around> {
        let around = self.around.as_ref()?;
        if around.files_may_tell(whole) {
            self.asked_around.borrow_mut().insert(whole.to_string());
        }
        Some(around)
    }

    /// The same, for whoever holds a record to the answer. The record may be stale, so this does not count for [`around::Around::told_by_files`].
    #[expect(clippy::disallowed_fields, reason = "a read is held to the answer")]
    pub(crate) fn out_of_reach_again(&self, whole: &str) -> Option<antt_text::show::Spelling> {
        (self.kept_by_a_block(whole)).or_else(|| self.around.as_ref()?.way_to(whole))
    }

    /// The module that declares the item of the whole name `whole`, which the asker holds: one of antt's built-in modules, or [`around::Around::module_of`]. It goes by the name and by which
    /// modules there are. In a host's entry, where `around` is `None`, those are the modules that the entry has loaded or begun ([`Table::in_an_entry_over`]). `None`: no beginning of the name
    /// is a module's name; or antt's built-in texts are being checked, and the table knows of no module.
    #[expect(
        clippy::disallowed_fields,
        reason = "it is a datum of a refusal or a goal, which the report shows with it; no word and no verdict goes by it"
    )]
    pub(crate) fn module_of<'w>(&self, whole: &'w str) -> Option<&'w str> {
        if antt_text::show::first_name(whole) == crate::session::PRIM_MODULE_NAME {
            return crate::session::builtin_module_of(whole, &self.native_children);
        }
        // (never both: an entry that a plug-in fills inside a file's check does not tell the table of its modules)
        match (&self.around, &self.modules_of_an_entry) {
            (Some(around), _) => around.module_of(whole),
            (None, Some(modules)) => modules.module_of(whole, None),
            (None, None) => None,
        }
    }

    /// Called by a host's entry as it is opened: `modules` has a node for each module that its import lines loaded, and the entry adds one for each module as it begins it.
    pub(crate) fn in_an_entry_over(&mut self, modules: std::sync::Arc<around::Nodes>) {
        self.modules_of_an_entry = Some(modules);
    }

    /// What lies around `module`, whose imports are `imports`, for its print. `None`: this is no host's entry.
    pub(crate) fn around_an_entry<'m>(
        &self,
        module: &str,
        imports: impl Iterator<Item = &'m str>,
    ) -> Option<around::Around> {
        let nodes = std::sync::Arc::clone(self.modules_of_an_entry.as_ref()?);
        let first = imports.filter_map(|import| nodes.of(import)).collect();
        Some(around::Around::new(module, None, first, nodes))
    }

    /// The way to the item `whole`, if it ends in a row of which a host's table says [`crate::passes::Row::gives_its_levels`]: a `use` line can give the levels to that row's module.
    /// It is for the lines that a print supposes, and no verdict goes by it. With no such row no way is looked for.
    #[expect(clippy::disallowed_fields, reason = "its caller says why")]
    pub(crate) fn way_that_gives_its_levels(&self, whole: &str) -> Option<std::sync::Arc<str>> {
        let holders = self.around.as_ref()?.give_its_levels(whole);
        (!holders.is_empty()).then_some(())?;
        let antt_text::show::Spelling::Through(way) = self.around_for(whole)?.way_to(whole)? else {
            return None;
        };
        let holder = way.rsplit_once('.')?.0;
        holders.iter().any(|it| it == holder).then_some(way)
    }

    /// Of an item that [`Self::out_of_reach`] says is written through another module: [`around::Around::passed_on_by`].
    /// It words a refusal, and no verdict goes by it.
    pub(crate) fn passed_on_by(&self, whole: &str) -> Option<String> {
        self.around_for(whole)?.passed_on_by(whole)
    }

    /// Whether `name` is a module's for the display: some kernel item's name begins `name.`, and it is
    /// an item of a module that the one being checked reaches ([`Shared::reach`]). A session also holds
    /// modules that this one does not import, and which of them it holds by now depends on the
    /// order, and on the process, in which a library's modules are checked; none of their items can
    /// be printed here. (Where no import graph says what is reached, every item the session holds
    /// counts: `Globals::name_heads_an_item`.)
    pub fn module_named(&self, globals: &Globals, name: &str) -> bool {
        match &self.reach {
            Some(reach) => reach.contains(name),
            #[expect(
                clippy::disallowed_methods,
                reason = "the raw question, asked of a qualifier of the header, whose answer becomes a read of the checked file"
            )]
            None => globals.name_heads_an_item(name),
        }
    }

    /// The header of the module that is being checked has been read ([`crate::scope::Admit::header_brings`]).
    ///
    /// The name of a syntax that stands behind a word is among its spellings, `quote {◌}`. Its word counts as a part of an operator's name does:
    /// no binder can be spelled so.
    pub fn header_read(&mut self, says: HeaderSays) {
        let word =
            |s: &String| crate::plugin::shape(s).and_then(|shape| shape.word.map(str::to_string));
        self.home.openers = says.openers.as_slice().into();
        self.header = std::sync::Arc::new(Header {
            of: self.home.prefix.clone(),
            parts: (says.spellings.iter())
                .flat_map(|s| parts_of(s).map(str::to_string).chain(word(s)))
                .collect(),
            says,
            ..Header::default()
        });
    }

    /// The text has named blocks. (A constructor of theirs may share its name with those of the header.)
    pub(crate) fn has_blocks(&mut self, all: &[crate::cst::InABlock]) {
        let dot = |block| if block { "." } else { "" };
        let own = (all.iter()).map(|(_, it, of)| (format!("{it}{}", dot(of.0)), of.1, of.2));
        let brought = self.header.says.spellings.iter();
        let names = own.chain(brought.map(|it| (it.clone(), false, false)));
        self.home.ways.among_blocks(names.collect());
    }

    pub(crate) fn stands_in(&mut self, place: &Binds) {
        self.home.ways.stand_in(&place.within);
        if let Some(covered) = &place.covered {
            let covered = covered.iter().map(|it| it.as_str().into()).collect();
            self.home.ways = std::mem::take(&mut self.home.ways).but_not(covered);
        }
    }

    /// Whether `module` is the whole name of a named block of another module.
    #[expect(
        clippy::disallowed_fields,
        reason = "whoever writes a name behind it lists that with its answer (Recorder::written)"
    )]
    pub(crate) fn is_a_block(&self, module: &str) -> bool {
        (self.around.as_ref()).is_some_and(|it| it.block_in(module) > 0)
    }

    /// The table is about to be told of another header for a while. [`Table::header_back`] takes what this gives.
    pub(crate) fn header_aside(&mut self) -> HeaderAside {
        (self.header.clone(), self.home.clone())
    }

    pub(crate) fn header_back(&mut self, was: HeaderAside) {
        (self.header, self.home) = was;
    }

    /// Removes from `home.ways` each way that begins with a name that a group of this module has declared, since some sentences of a message call the module's own item by that name.
    #[expect(
        clippy::disallowed_methods,
        reason = "whoever writes a name by these ways lists that with its answer (Recorder::written)"
    )]
    pub(crate) fn declarations_come_first(&mut self) {
        self.home.ways = self.home.ways.less(&|first| self.declares_by_now(first));
    }

    /// Whether a group of this module has declared `name`.
    pub(crate) fn declares_by_now(&self, name: &str) -> bool {
        let (of, declared) = &self.declared_here;
        *of == self.home.prefix && self.has_by_now(declared, name)
    }

    /// Notes the fixities that a module's table gives its operators, for a print that supposes a `use` line.
    #[expect(
        clippy::disallowed_fields,
        reason = "it copies what the table holds; whoever goes by a copy lists that (OfTheHeader::AFixity)"
    )]
    pub(crate) fn table_made(&mut self, made: &crate::scope::ModuleExports) {
        let tables = std::iter::once(made).chain(made.blocks().map(|it| &**it.0));
        let rows = tables.flat_map(|t| t.names.not_on_a_shelf().iter().map(|it| (&t.module, it)));
        for (module, row) in rows.filter(|it| antt_text::atoms::has_a_hole(&it.1.spelling)) {
            let fixity = row.fixity.map(crate::ast::Fixity::for_the_printer);
            let all = self.common.fixities.write();
            (all.unwrap_or_else(std::sync::PoisonError::into_inner))
                .insert(format!("{module}.{}", row.spelling), fixity);
        }
    }

    /// The fixity that its module gives the operator of that whole name.
    pub(crate) fn fixity_of(&self, whole: &str) -> Option<antt_text::show::Fixity> {
        let all = self.common.fixities.read();
        *all.unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(whole)?
    }

    pub(crate) fn printing_a_goal(&self, hole: Span) -> PrintingAGoal<'_> {
        self.supposed().now = Some((hole.start, hole.end));
        PrintingAGoal(self)
    }

    pub(crate) fn supposed(&self) -> std::cell::RefMut<'_, Supposing> {
        self.supposed.borrow_mut()
    }

    /// Said right after [`Table::header_read`]: of those spellings, the first segments of the header's qualifiers, sorted
    /// ([`crate::scope::Admit::qualifiers_begin_with`]). As such a segment a word is nothing to a pattern, which binds it as a variable.
    pub fn header_qualifiers_read(&mut self, heads: &[String]) {
        std::sync::Arc::make_mut(&mut self.header).qualifiers = heads.to_vec();
    }

    /// [`crate::scope::Admit::patterns_brought`].
    pub(crate) fn header_patterns_read(&mut self, names: Vec<(String, GlobalId)>) {
        std::sync::Arc::make_mut(&mut self.header).patterns = names;
    }

    /// The spellings that the header of the module brings, or an `open` line in force (`opened`), and that a variable `name` hides: its own.
    /// A text's scope checker works this out for itself (`Scoper::note_binder`). This is for a group that a host built.
    pub fn hidden_by_a_variable(&self, name: &str, opened: &dyn Fn(&str) -> bool) -> Vec<String> {
        let (of, spellings) = (&self.header.of, &self.header.says.spellings);
        let brought = |word: &&str| {
            (*of == self.home.prefix
                && (spellings.binary_search_by(|s| s.as_str().cmp(word))).is_ok())
                || opened(word)
        };
        (std::iter::once(name).filter(brought))
            .map(str::to_string)
            .collect()
    }

    /// A group is about to be admitted whose own text binds `all`, whose names hide the spellings `brought` that the header or an
    /// `open` line brings ([`crate::scope::Admit::rebinds`]). Somewhere in it such a spelling means the variable, so while it is
    /// admitted the header counts as not bringing it, but for [`OfTheHeader::InAPattern`]. Gives what [`Table::group_done`] wants.
    pub fn group_binds(&mut self, brought: &[String], all: &Binds) -> (usize, usize) {
        let before = (self.header_rebound.len(), self.group_bound.len());
        self.header_rebound.extend_from_slice(brought);
        self.group_bound.push(std::sync::Arc::new(GroupBinds {
            all: all.clone(),
            parts: (all.names.iter().flat_map(|s| parts_of(s)))
                .map(str::to_string)
                .collect(),
        }));
        before
    }

    /// Whether the group in hand binds `spelling` somewhere in its own text, or a `module _` block around it does ([`Table::group_binds`]). So
    /// the answer follows from the group's text and the blocks' alone.
    pub fn bound_in_the_group(&self, spelling: &str) -> bool {
        self.the_group_binds(|all| all.names.contains(spelling))
    }

    /// Whether `so` holds of what the group in hand binds.
    pub(crate) fn the_group_binds(&self, so: impl Fn(&Binds) -> bool) -> bool {
        (self.group_bound.iter()).any(|group| so(&group.all))
    }

    /// Whether one of the spellings of [`Self::bound_in_the_group`] is an operator's name that has the part `part`: `+` under a variable `◌+◌+◌`. So
    /// the answer follows from the group's text and the blocks' alone.
    fn a_part_bound_in_the_group(&self, part: &str) -> bool {
        (self.group_bound.iter()).any(|group| group.parts.contains(part))
    }

    /// That group has been admitted, or refused.
    pub fn group_done(&mut self, before: (usize, usize)) {
        self.header_rebound.truncate(before.0);
        self.group_bound.truncate(before.1);
    }

    /// Whether `of` holds of `word` in the module that is being checked.
    pub fn header_says(&self, of: OfTheHeader, word: &str) -> bool {
        use OfTheHeader as Of;
        let (header, here) = (&*self.header, self.header.of == self.home.prefix);
        let declared = |among: &hand::Since, word: &str| {
            let of = &self.declared_here.0;
            *of == self.home.prefix && !of.is_empty() && self.has_by_now(among, word)
        };
        let among = |sorted: &[String]| (sorted.binary_search_by(|s| s.as_str().cmp(word))).is_ok();
        let told = |of: Of| {
            let at = (header.says.words).binary_search_by(|it| (it.0, &*it.1).cmp(&(of, word)));
            at.is_ok()
        };
        let two = word.split_once(' ').unwrap_or((word, ""));
        match of {
            Of::Brings | Of::InAPattern => {
                let rebound = || self.header_rebound.iter().any(|s| s == word);
                let only_a_qualifier = || among(&header.qualifiers) && !told(Of::AsAName);
                (here
                    && among(&header.says.spellings)
                    && (!rebound() || (of == Of::InAPattern && !only_a_qualifier())))
                    || declared(&self.declared_here.1, word)
                    || self.home.ways.a_block_has(word, true)
                    || self.home.ways.a_block_takes(word)
            }
            Of::APart => {
                (here && header.parts.contains(word))
                    || declared(&self.declared_parts, word)
                    || self.a_part_bound_in_the_group(word)
            }
            Of::AsOneItem => {
                let brings = |start: &antt_text::show::Start| !start.module && *start.text == *word;
                self.home.ways.starts().any(brings)
            }
            Of::AWord | Of::Declared | Of::AChild => here && told(of),
            Of::AModule => (here && told(of)) || self.home.ways.a_block_has(word, true),
            // (a declaration that is named `Prim` hides the prelude's qualifier as a line's item does)
            Of::AsAName => {
                (here && told(of))
                    || (word == crate::session::PRIM_MODULE_NAME
                        && declared(&self.declared_here.1, word))
            }
            Of::BeginsAPath => {
                antt_text::show::first_name(&self.home.prefix) == word
                    || (here && (told(of) || told(Of::AModule)))
                    || self.home.ways.a_block_has(word, true)
            }
            #[expect(clippy::disallowed_methods, reason = "the table's own code")]
            Of::PassedOn => self.passes_on(two.0) == two.1,
            Of::AFixity => format!("{:?}", self.fixity_of(two.0)) == two.1,
            Of::InABlock => {
                (self.home.ways).a_block_has(word.trim_end_matches('.'), word.ends_with('.'))
            }
        }
    }

    /// The module of the header that passes the item `whole` on ([`HeaderSays::passed_on`]); empty if there is none, or the header in hand is another module's.
    pub(super) fn passes_on(&self, whole: &str) -> &str {
        let all = &self.header.says.passed_on;
        let at = all.binary_search_by(|it| it.0.as_str().cmp(whole)).ok();
        let says = &self.header.says;
        let has = |wholes: &PassedOn| {
            let from = wholes.partition_point(|it| *it.0 < *whole);
            let mut its = wholes[from..].iter().take_while(|it| *it.0 == *whole);
            its.any(|it| {
                (says
                    .taken_from
                    .binary_search_by(|m| (**m).cmp(&whole[..it.1])))
                .is_err()
            })
        };
        let more = says.passed_on_by.iter().filter(|it| has(&it.1));
        let ways = (at.map(|at| &*all[at].1).into_iter()).chain(more.map(|it| &*it.0));
        let best = ways.min_by_key(|it| antt_text::show::Ways::rank(it));
        best.filter(|_| self.header.of == self.home.prefix)
            .unwrap_or("")
    }

    /// A group of the module that is being checked declares these bare names. Said as the group's admission begins, whichever road it then takes,
    /// so that a later question has one answer whether the group is elaborated or taken from its record. (A group that the scope check refuses
    /// says it as it is refused, which can be ahead of groups above it that are still waiting: that errs on the side of a longer print.)
    pub fn group_declares<'n>(&mut self, names: impl Iterator<Item = &'n str>) {
        if self.declared_here.0 != self.home.prefix {
            self.declared_here = (self.home.prefix.clone(), Default::default());
            self.declared_parts = Default::default();
        }
        let (now, all): (_, &mut Shared) = (self.stamp(), self);
        for name in names {
            parts_of(name).for_each(|part| _ = all.declared_parts.gets(part, now));
            all.declared_here.1.gets(name, now);
        }
    }

    /// The spellings under which the module can write a definition marked `pattern` bare, each with that definition: what its header brings, then what its groups have declared so far.
    #[expect(
        clippy::disallowed_methods,
        reason = "for the words of a refusal of a missing case, which no record keeps, and a line only while all that its module reaches is unchanged"
    )]
    pub(crate) fn patterns_by_name(&self, globals: &Globals) -> Vec<(String, GlobalId)> {
        let here = |of: &std::sync::Arc<str>| *of == self.home.prefix;
        let free =
            |it: &&(String, _)| here(&self.header.of) && !self.home.ways.a_block_takes(&it.0);
        let brought = self.header.patterns.iter().filter(free);
        let declared =
            (self.names_by_now(&self.declared_here.1)).filter(|_| here(&self.declared_here.0));
        let own = declared.filter_map(|name| {
            let under = |path: &str| globals.lookup(&format!("{}{path}{name}", self.home.prefix));
            let d = self.home.ways.paths_around().find_map(under)?;
            let g = self.row_of_definition(d)?;
            let bare = || self.home.texts(&globals.def(d)?.name).find(|it| it == name);
            let holds = !self.home.ways.has_blocks() || bare().is_some();
            (holds && self.whether_it_waits_or_not(g).pattern).then(|| (name.clone(), g))
        });
        brought.cloned().chain(own).collect()
    }

    /// `open` lines of the module that is being checked brought these names: the lines above a group, or the group is itself such a line. Kept for a text
    /// that the session prints once the check has ended ([`Table::an_open_line_brought`]). A goal is given the lines in force where it stands.
    pub fn opens_brought<'n>(&mut self, names: impl Iterator<Item = &'n str>) {
        if self.opened.0 != self.home.prefix {
            self.opened = (
                self.home.prefix.clone(),
                Default::default(),
                Default::default(),
            );
        }
        let (now, all): (_, &mut Shared) = (self.stamp(), self);
        for name in names {
            // (the same few names come with every group below their line)
            if all.opened.1.gets(name, now) {
                parts_of(name).for_each(|part| _ = all.opened.2.gets(part, now));
            }
        }
    }

    /// Whether an `open` line of the module brought the name `name`, in whatever block.
    pub fn an_open_line_brought(&self, name: &str) -> bool {
        self.opened.0 == self.home.prefix && self.has_by_now(&self.opened.1, name)
    }

    /// Whether `name` is a part of the name of an operator that such a line brought.
    pub fn an_open_line_brought_the_part(&self, name: &str) -> bool {
        self.opened.0 == self.home.prefix && self.has_by_now(&self.opened.2, name)
    }

    /// Takes out of the table all that it holds of the module that it is set for ([`SetFor`]), and leaves it set for no module. So the table can be set for
    /// another module for a while. [`Table::set_for`] puts back what was taken. Called between groups: what a group in hand binds stays where it is.
    #[expect(
        clippy::disallowed_fields,
        reason = "it moves what the table holds of a module, and reads nothing"
    )]
    pub(crate) fn set_for_no_module(&mut self) -> SetFor {
        SetFor {
            home: std::mem::take(&mut self.home),
            implicits_shown: std::mem::take(&mut self.implicits_shown),
            reach: self.reach.take(),
            around: self.around.take(),
            header: std::mem::take(&mut self.header),
            declared_here: std::mem::take(&mut self.declared_here),
            declared_parts: std::mem::take(&mut self.declared_parts),
            opened: std::mem::take(&mut self.opened),
        }
    }

    /// Sets the table for the module that `module` was taken from ([`Table::set_for_no_module`]). What it held of another module is dropped.
    #[expect(
        clippy::disallowed_fields,
        reason = "it moves what the table holds of a module, and reads nothing"
    )]
    pub(crate) fn set_for(&mut self, module: SetFor) {
        let SetFor {
            home,
            implicits_shown,
            reach,
            around,
            header,
            declared_here,
            declared_parts,
            opened,
        } = module;
        self.home = home;
        self.implicits_shown = implicits_shown;
        self.reach = reach;
        self.around = around;
        self.header = header;
        self.declared_here = declared_here;
        self.declared_parts = declared_parts;
        self.opened = opened;
    }

    /// The rows filled since `mark`, in the order they were filled.
    pub fn entered_since(&self, mark: RowMark) -> &[GlobalId] {
        &self.entered[mark.entered..]
    }

    /// The rows of this part in the order in which they were filled, and a number that stays while that list only grows.
    pub(crate) fn fills(&self) -> (&[GlobalId], u64) {
        (&self.entered, self.entered_as)
    }

    /// Every row that has been filled, in the order in which they were filled; then those that have come off the shelves.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn all_entered(&self) -> impl Iterator<Item = GlobalId> {
        let in_parts = self.parts().flat_map(|part| &part.entered);
        in_parts.chain(self.rows_off_the_shelves()).copied()
    }

    /// How many names have a cell, filled or not.
    pub fn len(&self) -> usize {
        self.first as usize + self.rows.len()
    }

    /// Declare a name: it gets its id, an empty cell here, and its entry in the scope checker's
    /// table, which is all that scoping reads of it. The two tables stay index-aligned.
    pub fn declare(
        &mut self,
        scope: &mut crate::scope::GlobalTable,
        entry: crate::scope::GlobalEntry,
    ) -> Unfilled {
        let g = scope.push(entry);
        self.declare_aligned(g)
    }

    /// [`Table::declare`] for a name whose scope checker's entry already exists: `g`, the id that
    /// entry got, must be this table's next position (it panics otherwise).
    pub fn declare_aligned(&mut self, g: GlobalId) -> Unfilled {
        assert_eq!(
            self.len(),
            g.0 as usize,
            "internal error: the elaborator's table and the scope checker's are out of step; this is a bug in antt, not in the file being checked: please report this"
        );
        self.noted.push(Default::default());
        let all: &mut Shared = self;
        all.rows.push(RowCell::new());
        all.memo.push(RowMemo::default());
        all.came.push(Default::default());
        Unfilled(g)
    }

    /// Write a declared row. It stays, unless [`Table::roll_back`] takes it out again.
    pub fn fill(&mut self, declared: Unfilled, mut row: Global) -> GlobalId {
        let g = declared.0;
        self.common.share(&mut row.telescope);
        crate::hash::fit(&mut row.determined);
        // (rows of one block mostly follow each other, and share its list)
        let last = (self.entered.last()).and_then(|last| self.rows.get(self.at(*last))?.get());
        if let Some(last) = last.filter(|last| last.module == row.module) {
            row.module = last.module.clone();
        }
        self.lists_the_row_of(g, row.kernel, !row.module.blocks.is_empty());
        let at = self.at(g);
        let filled = self.rows[at].set(row);
        assert!(
            filled.is_ok(),
            "internal error: row {} of the elaborator's table was filled twice; this is a bug in antt, not in the file being checked: please report this",
            g.0
        );
        let (now, loaded) = (self.stamp(), self.is_loading);
        let all: &mut Shared = self;
        (all.came[at].filled, all.came[at].loaded) = (now, loaded);
        all.entered.push(g);
        g
    }

    /// The row `g` stands for `kernel` from now on: it is listed under that item, unless an earlier row is (`in_blocks`, if it was declared
    /// `in_a_block`; `rows_of_definitions`; `rows_of_other_items`).
    fn lists_the_row_of(&mut self, g: GlobalId, kernel: KernelRef, in_a_block: bool) {
        let all: &mut Shared = self;
        if let Some(item) = kernel.key().filter(|_| in_a_block) {
            all.in_blocks.entry(item).or_insert(g);
        }
        match kernel.key() {
            Some((0, d, _)) => all.rows_of_definitions.list(d, g),
            Some(item) => {
                all.rows_of_other_items.entry(item).or_insert(g);
            }
            None => {}
        }
    }

    /// Enter the row of a tactic that the module with the kernel-name prefix `home` exports as `name`, and return its id. The
    /// caller has held the shapes to be well made ([`crate::tactic::ill_shaped`]). `identity` stands for the code in the cache: it
    /// is hashed with the row, so a cached verdict of a declaration that calls the tactic holds for as long as it stays the same.
    /// It is empty for antt's own tactics, whose code is the elaborator's, which every key names.
    pub fn enter_tactic(
        &mut self,
        scope: &mut crate::scope::GlobalTable,
        name: &str,
        code: std::sync::Arc<dyn crate::tactic::Tactic>,
        identity: String,
        site: Site,
        home: &str,
    ) -> GlobalId {
        let (options, set) = (code.options(), code.its_own_set());
        let kind = GlobalKind::Tactic(code.shapes(), crate::tactic::Besides { options, set });
        let number = self.common.tactics.0.numbered((code, identity));
        let number = u32::try_from(number).expect("fewer tactics than that");
        self.enter_row(
            scope,
            Global {
                name: name.to_string(),
                kind,
                site,
                kernel: KernelRef::Tactic(number),
                level_names: Vec::new(),
                level_bounds: Default::default(),
                telescope: Default::default(),
                determined: Vec::new(),
                module: ModulePrefix::default(),
                // (so its stable name is `Prim.rw`, say, as the kernel's name of a builtin is `Prim.Fiber`)
                home: Some(home.into()),
                set: Default::default(),
                unfoldable: false,
                private: false,
                axiom: false,
                pattern: false,
                instance: false,
                lends: Vec::new(),
            },
        )
    }

    /// The code behind the tactic's row that holds `number` ([`KernelRef::Tactic`]).
    pub(crate) fn tactic(&self, number: u32) -> &std::sync::Arc<dyn crate::tactic::Tactic> {
        &self
            .common
            .tactics
            .0
            .get(number as usize)
            .expect("entered")
            .0
    }

    /// What stands for that code in the cache ([`Table::enter_tactic`]).
    pub(crate) fn tactic_identity(&self, number: u32) -> &str {
        &self
            .common
            .tactics
            .0
            .get(number as usize)
            .expect("entered")
            .1
    }

    /// Enter one row in both tables, declared and filled at once, and return its id. The scope
    /// checker's entry gets the row's name, kind and site.
    pub fn enter_row(&mut self, scope: &mut crate::scope::GlobalTable, row: Global) -> GlobalId {
        let declared = self.declare(
            scope,
            crate::scope::GlobalEntry {
                name: row.name.clone(),
                kind: row.kind,
                site: row.site,
            },
        );
        self.fill(declared, row)
    }

    /// [`Table::declare_aligned`] and [`Table::fill`] at once.
    pub fn push_aligned(&mut self, g: GlobalId, row: Global) {
        let declared = self.declare_aligned(g);
        self.fill(declared, row);
    }

    /// The row of a name. A row handed out while a recorded group is elaborated is checked against
    /// the group's recorded reads ([`Table::watch_rows`]).
    ///
    /// # Panics
    /// If the row is declared and not yet filled (whoever reads a name's row must come after the
    /// group that declares it), or if no name has that id.
    ///
    /// A row that WAITS for its kernel item ([`KernelRef::Waiting`]) is handed out as it is, and the look is noted as a miss: the group's run that is in
    /// hand counts for nothing, and the check will start over with every module loaded whole ([`Table::begin_a_run`]). Where no group's run is in hand it panics:
    /// whoever needs nothing of the kernel's item there asks [`Table::whether_it_waits_or_not`].
    #[track_caller]
    pub fn get(&self, g: GlobalId) -> &Global {
        let row = self.whether_it_waits_or_not(g);
        if let KernelRef::Waiting(n) = row.kernel {
            self.misses(self.waiting(n).item, std::panic::Location::caller());
        }
        row
    }

    /// The kernel item `item` of a cached module was asked for at `place`, and has not entered.
    fn misses(&self, item: (usize, u32), place: &std::panic::Location<'_>) {
        match &mut *self.missed.borrow_mut() {
            Some(missed) => missed.push(item),
            None => panic!(
                "internal error: `{}` was read at {place} while its kernel item had not been loaded, and outside the run of any group; this is a bug in antt, not in the file being checked: please report this",
                self.by_need().name(item)
            ),
        }
    }

    /// For whoever has looked a definition or a record up in the kernel by its name `whole`, has found neither, and would have gone on to use it: if it is one
    /// of a cached module that has not entered, that is a miss, as a look at a waiting row is ([`Table::get`]).
    #[track_caller]
    pub(crate) fn was_not_found(&self, whole: &str) {
        let item = self.by_need_if_any().and_then(|it| it.named(whole));
        if let Some(item) = item {
            self.misses(item, std::panic::Location::caller());
        }
        if let Some(module) = self.shut_owner(whole) {
            self.asked_of_the_unopened.set(Some(module));
        }
    }

    fn shut_owner(&self, whole: &str) -> Option<usize> {
        let by_need = self.by_need_if_any()?;
        match self.is_a_walks {
            true => by_need.late_owner_for_a_walk(whole),
            false => by_need.late_owner(whole),
        }
    }

    /// The definition `holder`, which was in by its statement, has got the body of the sealed constant `sealed`.
    pub(crate) fn body_came(&mut self, holder: DefId, sealed: DefId) {
        self.common
            .shown_calls_to_write()
            .came
            .push((holder, sealed));
        (self.common.loads).fetch_add(1, std::sync::atomic::Ordering::AcqRel);
    }

    /// Whether there is a kernel item of exactly that name: in the kernel, or among the definitions of cached modules that have not entered it. No miss:
    /// the answer is the one that a session gives which holds them all.
    #[expect(
        clippy::disallowed_methods,
        reason = "the raw question: whoever asks lists it with its answer (Recorder::name_taken), or holds a read to it"
    )]
    pub(crate) fn name_taken(&self, globals: &Globals, name: &str) -> bool {
        // (first: another thread may open the module meanwhile)
        let shut = self.shut_owner(name);
        let taken = self.the_kernel_had(globals, name)
            || (self.by_need_if_any()).is_some_and(|it| it.named(name).is_some());
        if !taken && shut.is_some() {
            self.asked_of_the_unopened.set(shut);
        }
        taken
    }

    /// [`Table::get`], for whoever needs nothing of the kernel's item: a row that waits for it is handed out like any other, and no miss is noted.
    #[track_caller]
    pub fn whether_it_waits_or_not(&self, g: GlobalId) -> &Global {
        self.note(g, std::panic::Location::caller());
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        self.filled(g).unwrap_or_else(|| {
            if (g.0 as usize) < self.len() {
                panic!(
                    "internal error: row {} of the elaborator's table was read before it was filled; this is a bug in antt, not in the file being checked: please report this",
                    g.0
                )
            }
            panic!(
                "internal error: row {} of the elaborator's table was read, and the table has {} rows; this is a bug in antt, not in the file being checked: please report this",
                g.0,
                self.len()
            )
        })
    }

    /// The row of `g` if it is filled; `None` for a declared, empty cell and past the table's end.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn filled(&self, g: GlobalId) -> Option<&Global> {
        let Some(row) = self.rows.get(self.at(g)) else {
            return self.set_aside_as(g);
        };
        let row = row.get()?;
        match self.cut.is_none() && self.promised == 0 {
            true => Some(row),
            false => self.as_it_stood(g, row).inspect(|_| self.looks_at(g)),
        }
    }

    /// The id of the row that stands for `item`, if that was declared under a `module _` block and has not left it. The watch does not see
    /// this look: the caller notes it.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn row_in_a_block(&self, item: KernelRef) -> Option<GlobalId> {
        self.listed_by_now(self.in_a_block(item.key()?)?)
    }

    /// The id of the row that stands for the definition `d`, if it has one. The watch does not see this look: the caller notes it.
    pub fn row_of_definition(&self, d: DefId) -> Option<GlobalId> {
        (self.rows_of_definitions.get(d.0))
            .or_else(|| self.common.rows_of_definitions.get(d.0).map(GlobalId))
            .and_then(|g| self.listed_by_now(g))
    }

    /// Tells `scope`, the scope checker's table, which definitions are derived for the sort `s` ([`crate::scope::GlobalTable::derived_for`]), by this table's entry for it
    /// ([`Shared::derived`]). To be called when the rows of the sort and of its constructors are in, wherever an entry is written. `Some`: the sort's row, and what
    /// `scope` held for it before. `None`: there is no entry, and nothing is told.
    #[expect(
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        reason = "the table's own code: it copies what it holds, and nothing is learned"
    )]
    pub(crate) fn tell_what_is_derived(
        &self,
        scope: &mut crate::scope::GlobalTable,
        s: antt_terms::syntax::SortRef,
    ) -> Option<(GlobalId, Option<Vec<crate::ast::Derived>>)> {
        use crate::ast::Derived;
        use antt_text::copy::Referent;
        let (d, sort) = (
            self.derived_for_sort((s.data.0, s.sort))?,
            self.row_of_item(Referent::Sort(s))?,
        );
        let row = |con: u32| {
            let con = antt_terms::syntax::ConRef { data: s.data, con };
            self.row_of_item(Referent::Con(con))
        };
        let plain = [
            (d.no_confusion, Derived::NoConfusion),
            (d.no_confusion_fn, Derived::NoConfusionFn),
            (d.diag, Derived::Diag),
            (d.below_ty, Derived::BelowTy),
            (d.below, Derived::Below),
            (d.rec, Derived::RecBelow),
            (d.is_set, Derived::IsSet),
            (d.discrete, Derived::Discrete),
        ];
        let tails =
            (d.tails.iter()).flat_map(|(con, tails)| tails.iter().map(|(at, _)| (*con, *at)));
        let all: Vec<Derived> = (plain.into_iter())
            .filter_map(|(definition, which)| definition.map(|_| which))
            .chain(d.ap.keys().filter_map(|con| row(*con).map(Derived::Ap)))
            .chain(tails.filter_map(|(con, at)| Some(Derived::Tail(row(con)?, at as u32))))
            .collect();
        Some((sort, scope.derived_for.insert(sort, all)))
    }

    /// The id of the row that stands for `item`, if it has one; for a field, the row of its projection function `R.f`. The watch does not
    /// see this look: the caller notes it.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn row_of_item(&self, item: antt_text::copy::Referent) -> Option<GlobalId> {
        use antt_text::copy::Referent;
        let other = |item: KernelRef| self.listed_by_now(self.row_of_another_item(item.key()?)?);
        match item {
            Referent::Def(d) => self.row_of_definition(d),
            Referent::Sort(s) => other(KernelRef::Sort(s)),
            Referent::Record(r) => other(KernelRef::Record(r)),
            Referent::Con(c) | Referent::ConOfParameters(c) => other(KernelRef::Con(c)),
            Referent::Field(r, k) => self.listed_by_now(*self.field((r, k))?),
            Referent::Variable(_) => None,
        }
    }

    /// A load on trust has brought `items` of the module `module`: said by [`crate::artifact::take_on_trust`], through which every such load goes, and by nothing else.
    /// (An entry stays when its item is withdrawn: the kernel then holds no item there to ask about.)
    pub(crate) fn took_on_trust(&mut self, module: &str, items: &[antt_terms::globals::ItemRef]) {
        // (a module's groups come one by one, each from its record: those that come in a row make one entry)
        let loads = &self.common.on_trust;
        let last = (self.log.last_load).filter(|n| loads.get(*n).is_some_and(|it| **it == *module));
        let number = last.unwrap_or_else(|| loads.numbered(module.into()));
        self.log.last_load = Some(number);
        for item in items {
            let (kind, id) = parts::kind_and_id(*item);
            self.common.load_that_brought[kind].set(id, number as u32);
        }
    }

    /// What the session warns of in the native extensions that it has enabled, in the order in which they were bound: made when the
    /// session starts, for the whole run, and about no module that the run checks (`docs/native-extensions.md`, "The warning").
    pub fn native_warnings(&self) -> &[crate::session::native_walk::NativeWarning] {
        &self.native_warnings
    }

    /// The session has bound a native extension, and warns of these.
    pub(crate) fn warn_of_an_extension(
        &mut self,
        warnings: impl IntoIterator<Item = crate::session::native_walk::NativeWarning>,
    ) {
        self.native_warnings.extend(warnings);
    }

    /// A reference for the row `waiting.row`, which is about to be entered: its kernel item has not entered the session.
    pub(crate) fn waits(&mut self, waiting: Waiting) -> KernelRef {
        KernelRef::Waiting(self.common.waiting.numbered(parts::Waits::new(waiting)) as u32)
    }

    /// The hash of the row `g`, which waits, is `hash`: its module's checked file says so, among what the module shows ([`Table::rhash`]).
    pub(crate) fn its_hash_is(&self, g: GlobalId, hash: antt_text::hash::Digest) {
        let kept = self.memo_of(g).rhash.set(hash);
        assert!(kept.is_ok(), "said when the row comes, before anybody asks");
    }

    /// The sets among `rows`, and among their members, whose members have not been looked up; and the unopened modules in which these lie.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn sets_that_wait(&self, mut rows: Vec<GlobalId>) -> (Vec<GlobalId>, Vec<usize>) {
        let (mut met, mut sets, mut homes) = (Set::new(), Vec::new(), Vec::new());
        while let Some(g) = rows.pop() {
            let Some(row) = self.filled(g).filter(|it| it.kernel == KernelRef::Set) else {
                continue;
            };
            match row.set.if_found() {
                _ if !met.insert(g) => {}
                Ok(members) => rows.extend(members.iter().map(|it| it.member)),
                Err(later) => {
                    let by_need = self.by_need();
                    homes.extend((later.names.iter()).filter_map(|it| by_need.late_owner(&it.1)));
                    sets.push(g);
                }
            }
        }
        (sets, homes)
    }

    /// Once those modules are open. `Err`: a member is not there, or is not what the set's file says.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn looks_up_the_members(
        &self,
        globals: &Globals,
        sets: &[GlobalId],
        index: &crate::incr::NameIndex,
    ) -> Result<(), crate::by_need::NotEntered> {
        for &set in sets {
            let row = self.whether_it_waits_or_not(set);
            let Err(later) = row.set.if_found() else {
                continue;
            };
            let refused = |why: &str| {
                let why = format!("the set {} lists {why}", row.name);
                let module = row.site.file.0 as usize - 1;
                (module, crate::artifact::Refused::PartWay(why))
            };
            let mut whole = row.clone();
            whole.set.1 = None;
            for (at, name, home) in &later.names {
                let fits = |g: &GlobalId| {
                    crate::artifact::home_of_row(self, *g, name) == *home
                        && crate::artifact::may_be_listed(self, *g)
                };
                whole.set.0[*at].member = (index.get(name).filter(fits))
                    .ok_or_else(|| refused(&format!("{name}, which its module does not have")))?;
            }
            // (so no set reaches itself: its hash would be made of itself)
            (whole.set.iter()).for_each(|it| _ = self.rhash(globals, it.member));
            let now = || crate::incr::row::rhash_of(self, globals, (set, &whole));
            if self.unwatched(now) != self.rhash(globals, set) {
                return Err(refused(
                    "a member that has changed since the set's file was written",
                ));
            }
            _ = later.found.set(whole.set.0);
        }
        Ok(())
    }

    /// The rows that wait, from the number `from` on: each one's number and what it waits for.
    pub(crate) fn waiting_from(&self, from: usize) -> impl Iterator<Item = (u32, &Waiting)> {
        (from as u32..self.waiting_so_far() as u32).map(|n| (n, self.waiting(n)))
    }

    /// How many numbers have been given to rows that wait.
    pub(crate) fn waiting_so_far(&self) -> usize {
        self.common.waiting.len()
    }

    /// What the row that holds [`KernelRef::Waiting`] of `n` waits for, or waited for.
    pub(crate) fn waiting(&self, n: u32) -> &Waiting {
        &self.common.waits(n).it
    }

    /// The run of a top-level group begins: from now on a look at a waiting row is noted ([`Table::get`]).
    pub(crate) fn begin_a_run(&self) {
        *self.missed.borrow_mut() = Some(Vec::new());
    }

    /// The run has ended: the items that it asked for and that had not entered, each once, in their order. If there is one, the run counts for nothing.
    pub(crate) fn end_the_run(&self) -> Vec<(usize, u32)> {
        let mut missed = self.missed.borrow_mut().take().unwrap_or_default();
        missed.sort_unstable();
        missed.dedup();
        missed
    }

    /// [`Table::settle`], of the row of a record or of a field. A record comes before its fields, in one load.
    #[expect(clippy::disallowed_methods, reason = "as for `Table::settle`")]
    fn settle_a_member(&mut self, globals: &Globals, n: u32) -> Result<(), String> {
        use crate::scope::GlobalKind;
        let all = std::sync::Arc::clone(&self.common);
        let waits = all.waits(n);
        let g = waits.it.row;
        let mut copy = Box::new(self.whether_it_waits_or_not(g).clone());
        assert_eq!(copy.kernel, KernelRef::Waiting(n), "a row is settled once");
        let module = (waits.it.name.strip_suffix(&*copy.name)).and_then(|it| it.strip_suffix('.'));
        let module = module.expect("held when the row came");
        // (`row_answers` held the scope name when the row came)
        let owner = match copy.kind {
            GlobalKind::Field { record, .. } => self.whether_it_waits_or_not(record).name.len() + 1,
            _ => 0,
        };
        let row = (&*copy, &copy.name[owner..]);
        let kernel = crate::artifact::member_that_came(globals, self, row, module)?;
        let kind = copy.kind;
        copy.kernel = kernel;
        self.lists_the_row_of(g, kernel, !copy.module.blocks.is_empty());
        let (now, at) = (self.stamp(), self.at(g));
        if at >= self.rows.len() {
            assert!(waits.settled.set((copy, self.this_load())).is_ok());
        } else {
            self.row_mut(g).kernel = kernel;
            self.came[at].settled = Some((n, now));
        }
        if let GlobalKind::Field { record, index, .. } = kind
            && let Some(KernelRef::Record(r)) = self.filled(record).map(|it| it.kernel)
        {
            self.fields.insert((r, index), g);
        }
        (kind != GlobalKind::Record).then(|| self.has_the_hash_that_was_stated(globals, g));
        Ok(())
    }

    /// `Err` if the record for which row `n` waited came without a field. To be asked when all rows of a load are settled.
    #[expect(clippy::disallowed_methods, reason = "as for `Table::settle`")]
    pub(crate) fn came_whole(&self, globals: &Globals, n: u32) -> Result<(), String> {
        let Waiting { row, name, .. } = self.waiting(n);
        let KernelRef::Record(r) = self.whether_it_waits_or_not(*row).kernel else {
            return Ok(());
        };
        let fields = globals.record(r).expect("it has just come in").fields.len() as u32;
        if (0..fields).any(|i| self.field((r, i)).is_none()) {
            return Err(format!("a field of {name} did not come with it"));
        }
        self.has_the_hash_that_was_stated(globals, *row);
        Ok(())
    }

    fn has_the_hash_that_was_stated(&self, globals: &Globals, g: GlobalId) {
        debug_assert_eq!(
            self.memo_of(g).rhash.get().copied(),
            Some(self.unwatched(|| crate::incr::key::rhash(self, globals, g))),
            "the hash that a checked file states for a row is the hash of the row with its item"
        );
    }

    /// The kernel item that the row number `n` of the waiting ones waited for has entered (`d`: the definition, if it is one): the row stands for it from now on. It keeps its
    /// place, its name and its hash, which was the file's word for this very item.
    /// `Err`: the item is not what the row said that it would be.
    #[expect(
        clippy::disallowed_methods,
        reason = "the cache's own code: it holds an item that has just been loaded to the row that stands for it"
    )]
    pub(crate) fn settle(
        &mut self,
        globals: &Globals,
        n: u32,
        d: Option<DefId>,
    ) -> Result<(), String> {
        use antt_terms::globals::DefBody;
        let kind = self.whether_it_waits_or_not(self.waiting(n).row).kind;
        use crate::scope::GlobalKind::{Field, Record};
        let d = d.filter(|_| !matches!(kind, Field { .. } | Record));
        let Some(d) = d else {
            return self.settle_a_member(globals, n);
        };
        let Waiting { row, sealed, .. } = *self.waiting(n);
        let (kernel, def) = (
            match sealed {
                true => KernelRef::Sealed(d),
                false => KernelRef::Def(d),
            },
            globals.def(d).expect("it has just come in"),
        );
        assert_eq!(def.name, self.waiting(n).name, "found by this name");
        let mut anew = (self.at(row) >= self.rows.len())
            .then(|| Box::new(self.set_aside_as(row).expect("filled").clone()));
        let cell = match &mut anew {
            Some(anew) => &mut **anew,
            None => self.row_mut(row),
        };
        assert_eq!(cell.kernel, KernelRef::Waiting(n), "a row is settled once");
        // (what `crate::artifact::enter_tables` asks of a row whose item is there when the row comes)
        if sealed != (def.body == DefBody::Sealed) {
            return Err(format!(
                "the row `{}` and the kernel's item differ on whether it is a sealed constant",
                cell.name
            ));
        }
        if cell.axiom && !def.body.is_assumed() {
            return Err(format!(
                "the row `{}` says that it is an axiom, but the kernel holds a body for it",
                cell.name
            ));
        }
        cell.kernel = kernel;
        let (in_a_block, axiom, name) = (
            !cell.module.blocks.is_empty(),
            cell.axiom,
            cell.name.clone(),
        );
        if def.body.is_assumed() {
            let prefix = def.name.strip_suffix(&*name).map(str::to_string);
            self.assumed.insert(d.0, (prefix, name));
            if axiom {
                self.axioms.insert(d.0);
            }
        }
        self.lists_the_row_of(row, kernel, in_a_block);
        let (now, at) = (self.stamp(), self.at(row));
        match anew {
            Some(anew) => {
                let settled = &self.common.waits(n).settled;
                assert!(settled.set((anew, self.this_load())).is_ok());
            }
            None => self.came[at].settled = Some((n, now)),
        }
        self.has_the_hash_that_was_stated(globals, row);
        Ok(())
    }

    /// From now on the definitions that come into `globals` are those of one module of an import graph, which is elaborated, and `numbering`
    /// has the numbers for them ([`crate::session::numbered`]). `None`: no such module is in hand any more, and whoever admits a definition
    /// has said what number it gets (`Globals::set_unfold_rank`).
    pub(crate) fn number_definitions(
        &self,
        globals: &mut Globals,
        numbering: Option<antt_text::binary::Numbering>,
    ) {
        self.numbers.set(numbering.map(|n| Numbers {
            first: n.first,
            last: n.last,
            counted: 0,
            upto: self.items_so_far(globals),
            place: 0,
        }));
        self.number_the_next(globals);
    }

    /// Tells the kernel the number of the definition that comes next (`antt_terms::globals::Def::unfold_rank`), and returns the numbers from that one
    /// on. It is called before each definition of a module that is elaborated goes to the kernel.
    /// The number has the definition's PLACE behind the module's number: how many definitions of the module the kernel holds by then. An id
    /// that was spent on something refused or withdrawn counts for nothing, and what is withdrawn is what came last, so that is the place
    /// that the definition has in the module's checked file, and the number that it gets where the file is loaded.
    /// `None`, and nothing is told, while no such module is in hand.
    #[expect(
        clippy::disallowed_methods,
        reason = "which of the ids that the module in hand has spent hold a definition: a count"
    )]
    pub(crate) fn number_the_next(
        &self,
        globals: &mut Globals,
    ) -> Option<antt_text::binary::Numbering> {
        let n = self.numbers.get()?;
        let since = match n.upto {
            usize::MAX => globals.tail().len(),
            upto => self.definitions_since(globals, upto),
        };
        let next = n.first + (u128::from(n.place) << 32) + n.counted + since as u128;
        globals.set_unfold_rank(next);
        Some(antt_text::binary::Numbering {
            first: next,
            last: n.last,
            after: next,
        })
    }

    pub(crate) fn numbers_by_place(&self) -> bool {
        self.numbers.get().is_some()
    }

    /// A top-level group begins.
    pub(crate) fn next_place(&self, globals: &Globals) {
        self.go_to_place(globals, self.place() + 1);
    }

    pub(crate) fn place(&self) -> u32 {
        self.numbers.get().map_or(0, |n| n.place)
    }

    pub(crate) fn go_to_place(&self, globals: &Globals, place: u32) {
        let upto = self.items_so_far(globals);
        let there = |n| Numbers {
            counted: 0,
            upto,
            place,
            ..n
        };
        self.numbers.set(self.numbers.get().map(there));
    }

    /// The number of a promise's symbol (0), holder (1) or constant (2).
    pub(crate) fn number_the_promised(&self, globals: &mut Globals, which: u128) {
        let n = self.numbers.get().expect("a module is in hand");
        globals.set_unfold_rank(n.first + (u128::from(n.place) << 32) + PROMISED + which);
    }

    /// On a hand: what it admits is numbered below the promise whose symbol has the number `symbol`, or above it.
    pub(crate) fn number_on_a_hand(&self, globals: &mut Globals, symbol: u128, above: bool) {
        self.numbers.set(Some(Numbers {
            first: symbol - PROMISED,
            last: u128::MAX,
            counted: if above { PROMISED + 3 } else { 0 },
            upto: usize::MAX,
            place: 0,
        }));
        self.number_the_next(globals);
    }

    /// Whether the run in hand has missed an item so far, or a name was looked up in a module that was left unopened.
    pub(crate) fn has_missed(&self) -> bool {
        (self.missed.borrow().as_ref()).is_some_and(|missed| !missed.is_empty())
            || self.asked_of_the_unopened.get().is_some()
    }

    /// What has come into the kernel since [`Table::what_came_stays`] was last called is other modules': it has no place among the definitions of the module in
    /// hand (`crate::by_need::Loader::enter`).
    pub(crate) fn others_came(&self, globals: &Globals) {
        if let Some(mut n) = self.numbers.get() {
            n.upto = self.items_so_far(globals);
            self.numbers.set(Some(n));
        }
    }

    /// What the kernel holds now stays: no group of the kernel's is open. So [`Table::number_the_next`] need not count it again.
    pub(crate) fn what_came_stays(&self, globals: &Globals) {
        if let Some(mut n) = self.numbers.get() {
            n.counted += self.definitions_since(globals, n.upto) as u128;
            n.upto = self.items_so_far(globals);
            self.numbers.set(Some(n));
        }
    }

    /// Of an item that the kernel holds: the module whose load on trust brought it ([`Table::took_on_trust`]); `None` if no such load did.
    pub(crate) fn taken_on_trust_with(&self, item: antt_terms::globals::ItemRef) -> Option<&str> {
        let (kind, id) = parts::kind_and_id(item);
        let number = self.common.load_that_brought[kind].get(id)?;
        self.common.on_trust.get(number as usize).map(|it| &**it)
    }

    /// What a check has LEFT in the table, with no number of this run in it: each entry under a kind and a stable name. It is for a test that holds a session over
    /// the cache to a fresh one (`crates/antt/tests/incremental_oracle.rs`). A group that is installed from its record, and a module that is loaded from its
    /// file, are entered by other code than a group that is elaborated. A later group asks the table, so installing, loading and elaborating must leave the same.
    /// Ask it only when the check has ended: it asks every row's hash, which is then kept ([`Table::rhash`]).
    ///
    /// The table is taken apart with every field named and no `..`: whoever adds a field must say here whether it is held, or why not.
    #[expect(
        clippy::disallowed_methods,
        reason = "the table's own code, asked after the end of a check, by a test"
    )]
    pub fn left_behind(&self, globals: &Globals) -> std::collections::BTreeMap<String, String> {
        use antt_text::copy::Referent;
        let Table {
            shared,
            // NOT HELD YET: the index of functions by cases, which decides how a stuck eliminator is displayed. It is made from the kernel's items, and keeps what it
            // read of a definition that was later withdrawn. By design not the same: which items this run did not check, and what a run by need has not entered.
            // A tactic's code: its row's hash holds the identity that stands for it
            common: _,
            log: _,
            #[cfg(test)]
                rows_walked_by_place: _,
            // of the module in hand: set again for the next. What it gives is in each definition, which the test compares
            numbers: _,
            // of the module, the group or the run in hand: set again for the next
            missed: _,
            asked_of_the_unopened: _,
            asked_around: _,
            instances_in_scope: _,
            holes_of_the_group: _,
            supposed: _,
            in_a_trial: _,
            home: _,
            implicits_shown: _,
            header: _,
            header_rebound: _,
            group_bound: _,
            now: _,
            cut: _,
            promised_looks: _,
            // the bookkeeping of `Table::watch_rows`
            watch: _,
            watches: _,
            noted: _,
            noted_here: _,
            is_a_hand: _,
            is_loading: _,
            shown_to_the_hand: _,
            watched: _,
            watched_aside: _,
        } = self;
        let Shared {
            first: _,
            is_a_part: _,
            is_a_walks: _,
            // (switches and counters of antt-elab's own tests)
            #[cfg(test)]
                no_call_shown: _,
            rows: _,
            // (names and hashes that are worked out from the rows when they are asked for)
            memo: _,
            // (for bodies that are checked on other threads, while they are)
            came: _,
            promised: _,
            promised_names: _,
            out_of_turn: _,
            came_lately: _,
            assumed: _,
            axioms: _,
            // (a sort's entry is in the hash of the sort's row)
            derived: _,
            // the prelude's ids, set before any module is checked
            prim: _,
            fields: _,
            // by design not the same: a loaded declaration's signature is kept only in a run that writes it again. Only what writes saved files reads it
            data_sigs: _,
            // a switch of the run
            keeps_loaded_signatures: _,
            // made when the session starts, from the built-in modules alone
            native_warnings: _,
            // says where the built-in modules came from
            built_in_from_cache: _,
            native_children: _,
            // of the module in hand
            reaches_a_hole: _,
            // NOT HELD: the directory of data declarations. An entry goes by its row and the kernel's declaration alone, which are held, and every road fills rows by
            // `Table::fill`. It is keyed by numbers of the run
            data_dir: _,
            // an option of the session
            folds: _,
            heads: _,
            parts_of_the_goal: _,
            types_within: _,
            computed_types: _,
            normal_form_of: _,
            // NOT HELD: the order in which rows were filled. Across modules it goes by the order of loading; within a module it reaches the checked file, whose bytes
            // the test compares
            entered: _,
            entered_as: _,
            // (these three are asked below, item by item, as their readers ask them)
            in_blocks: _,
            rows_of_definitions: _,
            rows_of_other_items: _,
            // Of the module or the group in hand: each is set again for the next, or asked only under the module's own prefix, so no later module or group sees it.
            // (What is printed after a check reads `around`, `home` and `opened`.)
            reach: _,
            around: _,
            declared_parts: _,
            opened: _,
            declared_here: _,
            // which modules a host's entry has: names alone, and only a datum of a refusal's message goes by them
            modules_of_an_entry: _,
        } = &**shared;
        let mut left: std::collections::BTreeMap<String, Vec<String>> = Default::default();
        let mut put = |kind: &str, name: &str, what: String| {
            left.entry(format!("{kind} {name}")).or_default().push(what);
        };
        let named = |g: GlobalId| self.stable_name(globals, g);
        let def_name = |d: u32| (globals.def(DefId(d))).map_or("?".into(), |d| d.name.to_string());
        for (g, row) in self.rows() {
            let name = named(g);
            put("row", &name, format!("{:?}", self.rhash(globals, g)));
            let item = match row.kernel {
                KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => Referent::Def(d),
                KernelRef::Sort(s) => Referent::Sort(s),
                KernelRef::Con(c) => Referent::Con(c),
                KernelRef::Record(r) => Referent::Record(r),
                KernelRef::Set
                | KernelRef::Tactic(_)
                | KernelRef::Unadmitted
                | KernelRef::Waiting(_) => continue,
            };
            let or_none = |g: Option<GlobalId>| g.map_or("none".into(), |g| named(g).to_string());
            put("printed-by", &name, or_none(self.row_of_item(item)));
            put(
                "in-a-block",
                &name,
                or_none(self.row_in_a_block(row.kernel)),
            );
        }
        for (d, (module, declared)) in self.all_assumed() {
            put("assumed", &def_name(*d), format!("{module:?} {declared}"));
        }
        for (d, _) in self.all_assumed().filter(|(d, _)| self.is_an_axiom(**d)) {
            put("axiom", &def_name(*d), String::new());
        }
        for ((record, k), g) in self.parts().flat_map(|part| part.fields.sorted()) {
            let record = (globals.record(*record)).map_or("?".into(), |r| r.name.to_string());
            put("field", &format!("{record} {k}"), named(*g).to_string());
        }
        // (two rows can have one stable name: which came first is a number of this run)
        (left.into_iter())
            .map(|(key, mut what)| {
                what.sort();
                (key, what.join(" | "))
            })
            .collect()
    }

    /// What a copier is told of the items' implicit positions (`antt_text::copy::Copier::knowing_implicits`). An answer is made from
    /// the item's row when it is asked for (a field's: from the row of its projection function `R.f`). The caller records each look through `note`, which is called whenever the item has a
    /// row, also when the row has no implicit position. A definition that antt derives for every data type (§6.7: `X.NoConfusion` and its kin) has no row. It takes the type's parameters as the type
    /// does, and what follows them is explicit, which is how a text is read (`Elab::derived_skeleton`): so its answer is made from the type's row, which is noted.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn telescopes<'a>(
        &'a self,
        globals: &'a Globals,
        note: impl Fn(GlobalId) + 'a,
    ) -> antt_text::copy::Telescopes<'a> {
        use antt_text::copy::{Position, Referent};
        #[expect(
            clippy::disallowed_methods,
            reason = "the table's own code: the caller records the look at a row through `note`, and records the read of a data type's declaration, which says how many parameters it has (`Seen::telescopes_read`)"
        )]
        let row_and_length = move |item| match (self.row_of_item(item), item) {
            (Some(g), _) => Some((g, usize::MAX)),
            (None, Referent::Def(d)) => {
                let sort = self.sort_that_derived(globals, d)?;
                let parameters = globals.data(sort.data)?.nparams();
                Some((self.row_of_item(Referent::Sort(sort))?, parameters))
            }
            (None, _) => None,
        };
        Box::new(move |item| {
            let (g, length) = row_and_length(item)?;
            note(g);
            let row = self.as_it_is(g)?;
            let telescope = &row.telescope[..length.min(row.telescope.len())];
            let parameters = match item {
                Referent::ConOfParameters(c) => globals.data(c.data)?.nparams(),
                _ if telescope.iter().all(Option::is_none) => return None,
                _ => 0,
            };
            let position = |(k, x): (usize, &Option<ImplicitBinder>)| match x {
                None => Position::Explicit,
                Some(x) => Position::Implicit {
                    name: x.into(),
                    told_by: determined::told_by(row.determined.get(k).copied().flatten()),
                },
            };
            let unnamed = Some(ImplicitBinder::in_braces("_"));
            let parameters = (0..parameters).map(|k| (telescope.len() + k, &unnamed));
            let all = parameters.chain(telescope.iter().enumerate());
            Some(all.map(position).collect())
        })
    }

    /// The data type for which `d` was derived, if it was (§6.7). Such a definition has no row, and takes the parameters
    /// of the `module _` blocks as its data type does (spec §4.12). It is named `X.…` after its data type `X`; a type
    /// that is found by that name is checked to list `d`.
    #[expect(
        clippy::disallowed_methods,
        reason = "a definition's name goes with which item it is, and the data type that is found by it is checked to list the definition: so the answer hangs on `d` alone"
    )]
    fn sort_that_derived(&self, globals: &Globals, d: DefId) -> Option<SortRef> {
        let name = &globals.def(d)?.name;
        name.rmatch_indices('.').find_map(|(dot, _)| {
            let antt_terms::globals::DataName::Sort(s) = globals.lookup_data(&name[..dot])? else {
                return None;
            };
            let entry = self.derived_for_sort((s.data.0, s.sort))?;
            entry.definitions().any(|x| x == d).then_some(s)
        })
    }

    /// The name that a text writes for `d` behind its data type, if `d` was derived for one that has a constructor of `d`'s own name ([`crate::names::given_way`]).
    /// The caller records the read of the type's declaration through `note`.
    #[expect(
        clippy::disallowed_methods,
        reason = "the table's own code: a definition's name goes with which item it is, and the caller records the read of the declaration"
    )]
    pub(crate) fn gave_way(
        &self,
        globals: &Globals,
        d: DefId,
        note: impl FnOnce(DataId),
    ) -> Option<String> {
        let sort = self.sort_that_derived(globals, d)?;
        note(sort.data);
        let decl = globals.data(sort.data)?;
        let (_, plain) = globals.def(d)?.name.rsplit_once('.')?;
        let taken = |name: &str| has_a_constructor_named(decl, sort.sort, name);
        taken(plain).then(|| crate::names::given_way(plain, taken))
    }

    /// The row by which a text names `item`, and the part of `whole`, the item's whole name, that is the whole name of that row's item. An item with a row goes by its own, and
    /// by all of `whole`. A definition that antt derives for a data type (§6.7) has no row, and a text names it behind its type's name, `N.Below`: it goes by the type's row.
    /// `None` for whatever else has no row: no text names it.
    #[expect(
        clippy::disallowed_methods,
        reason = "the table's own code: the data type's name is fixed by which item this is, and whoever looks at the row that is handed out records that"
    )]
    fn row_that_names<'w>(
        &self,
        globals: &Globals,
        item: antt_text::copy::Referent,
        whole: &'w str,
    ) -> Option<(GlobalId, &'w str)> {
        use antt_text::copy::Referent;
        match (self.row_of_item(item), item) {
            (Some(g), _) => Some((g, whole)),
            (None, Referent::Def(d)) => {
                let sort = self.sort_that_derived(globals, d)?;
                let its = &globals.data(sort.data)?.sorts.get(sort.sort as usize)?.name;
                let row = self.row_of_item(Referent::Sort(sort))?;
                Some((row, whole.get(..its.len())?))
            }
            (None, _) => None,
        }
    }

    /// The byte of `whole`, the whole name of `item`, at which the name that a text uses for it begins; what stands before it is its module's name, or its named block's.
    /// It goes by the name in a row ([`Self::row_that_names`]): `None` where there is none. The caller records the look at the row through `note`.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn own_name_begins(
        &self,
        globals: &Globals,
        item: antt_text::copy::Referent,
        whole: &str,
        note: impl FnOnce(GlobalId),
    ) -> Option<u32> {
        let (g, declared) = self.row_that_names(globals, item, whole)?;
        note(g);
        let row = self.as_it_is(g)?;
        let own = in_its_block(&row.name, row.kind);
        let module = declared.strip_suffix(own)?.strip_suffix('.')?;
        Some(module.len() as u32 + 1)
    }

    /// Whether the row by which a text names `item` ([`Self::row_that_names`]) is private to a module that is neither this one nor above it, so that no text of this module can name the item:
    /// what is derived for a private data type is as private as the type. The caller records the look at the row through `note`.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn named_by_a_row_that_is_private_elsewhere(
        &self,
        globals: &Globals,
        item: antt_text::copy::Referent,
        whole: &str,
        note: impl FnOnce(GlobalId),
    ) -> bool {
        let Some((g, declared)) = self.row_that_names(globals, item, whole) else {
            return false;
        };
        note(g);
        let kept = |row: &Global| self.keeps_from_here(declared, &row.name, row.kind);
        (self.as_it_is(g)).is_some_and(|row| row.private && kept(row))
    }

    /// Whether no text here can name the item `whole`, declared as `name` with no `pub`: it is of a module that is neither this one nor above it, or of a named block that is not around the place.
    pub(crate) fn keeps_from_here(&self, whole: &str, name: &str, kind: GlobalKind) -> bool {
        let outside = || self.home.short(whole) == whole || self.home.a_block_keeps(whole);
        !at_home(whole, name, &self.home.prefix)
            || (in_its_block(name, kind).len() < name.len() && outside())
    }

    /// The filled rows with their ids: those that were set aside, those on the shelves, and this part's, each by position.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub fn rows(&self) -> impl Iterator<Item = (GlobalId, &Global)> {
        self.rows_with(None)
    }

    /// Of the shelves, only that of `shelf`, if one is named.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn rows_with(
        &self,
        shelf: Option<crate::scope::FileId>,
    ) -> impl Iterator<Item = (GlobalId, &Global)> {
        let here = ((self.first..).map(GlobalId).zip(&self.rows))
            .filter_map(|(g, cell)| Some((g, self.as_it_stood(g, cell.get()?)?)));
        (self.rows_set_aside().chain(self.rows_on_shelves(shelf))).chain(here)
    }

    /// The rows of `file` by the place of the declared name and that name. A report's span and name
    /// are its declaring name's, so this ties a report to its kernel item ([`ByPlace::of`]).
    ///
    /// FOR antt's OWN TEXT IT CANNOT GIVE THE WRONG ROW. (1) A report that stands does so only at a
    /// declaring token. (2) Tokens do not overlap. (3) Each declares one row. (4) Whatever else antt
    /// itself generates has a row at a ZERO-WIDTH place, or under another file's id, or none. So
    /// whoever gives such a row a place with a width, and the name of the declaration there, breaks
    /// this.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn kernel_by_place(&self, file: crate::scope::FileId) -> ByPlace {
        #[cfg(test)]
        (self.rows_walked_by_place).set(self.rows_walked_by_place.get() + self.rows.len() as u64);
        let rows = self.rows_with(Some(file)).map(|(_, g)| g);
        ByPlace::of_rows(rows.filter(|g| g.site.file == file))
    }

    /// The definitions, data types and records that a text or a host declared among the rows of `file` filled since `mark`, in the order in which they were filled: each row's name, what
    /// kind of declaration it is, and its place. For the reports of a module that has just been loaded from its checked file, which has none of its own for them
    /// ([`Self::kernel_by_place_since`] finds each one's item again). The cost follows the number of those rows, not the size of the table.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn items_declared_since(
        &self,
        file: crate::scope::FileId,
        mark: RowMark,
    ) -> Vec<(String, crate::report::DeclKind, Span)> {
        use crate::report::DeclKind;
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        let since = self.entered_since(mark);
        (since.iter())
            .filter_map(|g| self.as_it_is(*g))
            .filter(|g| g.site.file == file)
            .filter_map(|g| {
                let kind = match g.kernel {
                    KernelRef::Def(_) | KernelRef::Sealed(_) => DeclKind::Definition,
                    KernelRef::Sort(_) => DeclKind::Data,
                    KernelRef::Record(_) => DeclKind::Record,
                    _ => return None,
                };
                Some((g.name.clone(), kind, g.site.span))
            })
            .collect()
    }

    /// Like [`Self::kernel_by_place`], over only the rows of `file` filled since `mark`, in filling order. A row from before the mark does not count, admitted
    /// or refused. The cost follows the number of those rows, not the size of the table.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn kernel_by_place_since(
        &self,
        file: crate::scope::FileId,
        mark: RowMark,
    ) -> ByPlace {
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        let since = self.entered_since(mark);
        #[cfg(test)]
        (self.rows_walked_by_place).set(self.rows_walked_by_place.get() + since.len() as u64);
        let filled = since.iter().filter_map(|g| self.as_it_is(*g));
        ByPlace::of_rows(filled.filter(|g| g.site.file == file))
    }

    /// Correct a filled row's name (a record's field becomes `R.f` once the record is admitted).
    ///
    /// # Panics
    /// If the row is not filled, or if its stable name or its interface hash has been asked for:
    /// both read the name, and are kept. (So does its record's hash, through `fields`, which the
    /// field joins only after this.)
    pub fn rename(&mut self, g: GlobalId, name: String) {
        let memo = self.memo_of(g);
        assert!(
            memo.name.get().is_none() && memo.rhash.get().is_none(),
            "internal error: row {} of the elaborator's table was to be renamed `{name}` after the cache had asked for its name or its interface hash; this is a bug in antt, not in the file being checked: please report this",
            g.0
        );
        self.row_mut(g).name = name;
    }

    /// `passes` as text, with its rows by their stable names.
    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    pub(crate) fn passes_said(&self, globals: &Globals, passes: &ast::Passes) -> String {
        passes.text(&|row| self.stable_name(globals, GlobalId(row)).to_string())
    }

    /// The row's STABLE name, by which cache keys and recorded reads refer to it (ids differ from
    /// run to run; [`crate::incr::row_name`]). It is a function of the row, of its sort's or record's
    /// row, and of the kernel's item, so it is worked out once, for as long as the table lives.
    pub fn stable_name(&self, globals: &Globals, g: GlobalId) -> std::sync::Arc<str> {
        self.looks_at(g);
        let name = &self.memo_of(g).name;
        std::sync::Arc::clone(
            name.get_or_init(|| self.unwatched(|| crate::incr::row_name(self, globals, g))),
        )
    }

    /// Where the hashes of the session's kernel items are kept, each from when it is first asked for
    /// (`antt_text::digest`): for code that is handed this and not the table. They are the CACHE's: they cover the names of
    /// bound variables, which content hashes leave out (`antt_text::digest::Digests::with_bound_names`).
    pub fn digests(&self) -> &antt_text::digest::Digests {
        &self.common.digests.0
    }

    /// The cache's hashes ([`Table::digests`]) of what `globals`, the session that the rows stand for, has published.
    pub fn hashes<'a>(&'a self, globals: &'a Globals) -> antt_text::digest::DigestsOf<'a> {
        self.common.digests.0.of(globals)
    }

    /// Lets several threads make those hashes before they are asked for.
    pub(crate) fn hashes_ahead<'a>(&'a self, globals: &'a Globals) -> antt_text::digest::Ahead<'a> {
        self.common.digests.0.ahead(globals)
    }

    /// The hash of the row's interface record ([`crate::incr::key::rhash`]), worked out once, for as
    /// long as the table lives. WHEN IT MAY BE ASKED: besides the row, the hash reads its sort's,
    /// record's and fields' names, `derived` (of a sort), `fields` (of a record) and the kernel's
    /// item, and an answer given before those are complete would stick. So: once the row's group has ended or its module is
    /// loaded; a sort of the prelude's, whose `derived` is written after all its groups, once the
    /// prelude is done (nothing asks before: the prelude does not record).
    ///
    /// A `ruleset`'s hash reads its members' hashes, and sets nest as deep as a text likes. So those are worked out
    /// first, by a loop with a work list, and the hash itself only looks them up ([`Table::rhash_worked_out`]).
    pub fn rhash(&self, globals: &Globals, g: GlobalId) -> antt_text::hash::Digest {
        self.looks_at(g);
        let known = |x: GlobalId| self.memo_of(x).rhash.get().copied();
        if let Some(kept) = known(g) {
            return kept;
        }
        let mut todo = vec![g];
        let mut opened: crate::hash::Set<GlobalId> = crate::hash::Set::new();
        while let Some(&x) = todo.last() {
            if known(x).is_some() {
                todo.pop();
                continue;
            }
            let members = self.unwatched(|| self.get(x).set.iter().map(|e| e.member));
            let waiting: Vec<GlobalId> = members.filter(|m| known(*m).is_none()).collect();
            if waiting.is_empty() {
                self.its_item_is_in_view(globals, x);
                let rhash = &self.memo_of(x).rhash;
                rhash.get_or_init(|| self.unwatched(|| crate::incr::key::rhash(self, globals, x)));
                todo.pop();
                continue;
            }
            // (A set lists what was declared before it, so no set reaches itself: once its members are worked out, none is waiting.)
            assert!(
                opened.insert(x),
                "internal error: a `ruleset` lists itself, through its members; this is a bug in antt, not in the file being checked: please report this"
            );
            todo.extend(waiting);
        }
        known(g).expect("worked out above")
    }

    /// The row of an instance in scope, which the watch does not see.
    pub(crate) fn instance_in_scope(&self, g: GlobalId) -> &Global {
        self.unwatched(|| self.whether_it_waits_or_not(g))
    }

    /// The hash of a set's member, while the set's own is worked out: [`Table::rhash`] has seen to it.
    pub(crate) fn rhash_worked_out(&self, g: GlobalId) -> antt_text::hash::Digest {
        *(self.memo_of(g).rhash.get())
            .expect("a set's members are hashed before the set: Table::rhash")
    }

    /// The first filled row, in table order, for which `wanted` is true, with its id. The watch notes
    /// it as it notes a row from [`Table::get`]. `wanted` sees every filled row before that one, and
    /// those are not noted: let it look at nothing but what tells the wanted row apart.
    #[track_caller]
    pub fn find_row(&self, wanted: impl Fn(&Global) -> bool) -> Option<(GlobalId, &Global)> {
        #[expect(clippy::disallowed_methods, reason = "the table's own code")]
        let found = self.rows().find(|(_, g)| wanted(g));
        if let Some((id, _)) = found {
            self.note(id, std::panic::Location::caller());
            self.looks_at(id);
        }
        found
    }

    /// What the row stands for in the kernel, and nothing else of the row: which item, of what
    /// kind, or that it was not admitted. It is outside the watch ([`Table::watch_rows`]), so each
    /// use says why it needs no read (crates/antt-elab/clippy.toml). Panics as [`Table::get`] does.
    pub fn kernel_of(&self, g: GlobalId) -> KernelRef {
        self.unwatched(|| self.get(g).kernel)
    }

    /// From here to [`Table::rows_watched`], note each row that [`Table::get`] or [`Table::find_row`]
    /// hands out. When a recorded group is admitted, each row noted must be its own, the prelude's or
    /// the derivation library's, or among its recorded reads.
    pub(crate) fn watch_rows(&self) {
        self.watched.borrow_mut().clear();
        self.rows_watched_aside();
        self.watches.set(self.watches.get() + 1);
        self.watch.set(self.watches.get());
    }

    /// The watch that runs, if the row of `g` is set aside.
    pub(crate) fn watch_over_others(&self, g: GlobalId) -> Option<u64> {
        (self.at(g) >= self.rows.len()).then(|| self.watch.get())
    }

    /// The rows noted since [`Table::watch_rows`]; the watch ends.
    pub(crate) fn rows_watched(&self) -> Watched {
        self.watch.set(0);
        self.watched.take()
    }

    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    fn note(&self, g: GlobalId, at: &'static std::panic::Location<'static>) {
        let watch = self.watch.get();
        // (no watch running, or an id that no name has, which `get` then refuses with a message)
        let noted = match self.noted.get(self.at(g)) {
            _ if watch == 0 => return,
            Some(noted) => noted.replace(watch),
            None if self.is_a_hand || self.is_a_part || self.common.shelf(g).is_some() => {
                (self.noted_here.borrow_mut().insert(g, watch)).unwrap_or(0)
            }
            None => return,
        };
        if noted != watch {
            let list = [&self.watched, &self.watched_aside][usize::from(watch & ASIDE != 0)];
            list.borrow_mut().push((g.0, at));
        }
    }

    /// [`Self::unwatched`], for looks outside this file that are meant to be no reads of anybody's: those that make the words of a refusal's two
    /// sides, and those of a check that runs in test builds alone. Each use says what of those looks can reach anything that is saved
    /// (crates/antt-elab/clippy.toml).
    /// They are noted apart, for a refusal that is kept ([`Self::rows_watched_aside`]).
    pub(crate) fn with_the_watch_set_aside<R>(&self, f: impl FnOnce() -> R) -> R {
        let watch = self.watch.get();
        self.watched_as(if watch == 0 { 0 } else { watch | ASIDE }, f)
    }

    /// The rows noted apart since [`Table::watch_rows`].
    pub(crate) fn rows_watched_aside(&self) -> Watched {
        self.watched_aside.take()
    }

    fn unwatched<R>(&self, f: impl FnOnce() -> R) -> R {
        self.watched_as(0, f)
    }

    /// `f` under the watch `watch` (0: none), and the one that ran put back however `f` ends.
    fn watched_as<R>(&self, watch: u64, f: impl FnOnce() -> R) -> R {
        struct PutBack<'t>(&'t Table, u64);
        impl Drop for PutBack<'_> {
            fn drop(&mut self) {
                self.0.watch.set(self.1);
            }
        }
        let _put_back = PutBack(self, self.watch.replace(watch));
        f()
    }

    #[expect(clippy::disallowed_methods, reason = "the table's own code")]
    fn memo_of(&self, g: GlobalId) -> &RowMemo {
        if let Some(shelf) = self.common.shelf(g) {
            return &shelf.row(g).memo;
        }
        // (an id that no name has: `get` says so in words)
        let (part, at) = self.part(g);
        part.memo.get(at).unwrap_or_else(|| {
            self.get(g);
            unreachable!("a row without its memo")
        })
    }

    fn row_mut(&mut self, g: GlobalId) -> &mut Global {
        let at = self.at(g);
        (self.rows.get_mut(at).and_then(RowCell::get_mut)).unwrap_or_else(|| {
            panic!(
                "internal error: row {} of the elaborator's table was to be corrected and is not filled; this is a bug in antt, not in the file being checked: please report this",
                g.0
            )
        })
    }

    #[cfg(test)]
    pub(crate) fn swap_rows(&mut self, a: usize, b: usize) {
        self.rows.swap(a, b);
        self.memo.swap(a, b);
        self.came.swap(a, b);
        self.noted.swap(a, b);
    }

    /// The cells themselves, and the ids of the filled ones in the order they were filled, for
    /// the directory of data declarations (`crate::directory`).
    pub(crate) fn cells(&self) -> (u32, &[RowCell], &[GlobalId]) {
        (self.first, &self.rows, &self.entered)
    }
}

// ------------------------------------------------------------------------ per-declaration state

/// A goal left by a hole (spec §7.2): the report's own record, built here.
pub use crate::report::Goal;
use crate::report::{Entry, Face, Shown};

/// A face as a goal lists it (`Elab::face_terms`): its cofibration read back in the goal's
/// context, its value there, and [`shows::PFace::call`] there.
pub(crate) type GoalFace = (TmId, TmId, Option<TmId>);

/// What a print is told of the types of some variables, each by its level.
type TypesAtSight = Vec<(usize, Option<antt_text::copy::TypeHead>)>;

/// The variables of a context as a display named them, by level, for a later print by the same names: each one's name, whether it
/// is the very name that the reader writes the variable by, or, in a goal's record, the name of a line that shows its type,
/// what stands at the head of its type or, where that tells more, the whole type or as much of it as is at hand, and whether no text can name it
/// (`antt_text::copy::Variables`).
#[derive(Clone, Debug, Default)]
pub struct ContextNames {
    pub names: Vec<String>,
    pub written: Vec<bool>,
    pub records: Vec<Option<antt_text::copy::TypeHead>>,
    /// no text can name the variable where the goal or the message stands (`antt_text::copy::Variables::cannot_be_written`)
    pub unwritable: Vec<bool>,
    /// what the variable is
    pub kinds: Vec<LevelKind>,
    /// `antt_text::copy::Variables::is_an_instance`
    pub instances: Vec<bool>,
    /// the levels of the instance variables of which `instances` says no
    pub other_instances: Few<u32>,
    /// `antt_text::copy::Variables::is_found_again`
    pub found_again: std::sync::Arc<[antt_text::copy::Found]>,
    /// `antt_text::copy::Variables::faces_bear_on_instances`
    pub faces_bear: bool,
    /// `antt_text::copy::Variables::stands_under_a_face`
    pub under_a_face: Vec<TmId>,
    /// the telescope by which the text reads a call of the variable, if it is a function that is being defined (`antt_text::copy::Variables::telescope`). The list ends at the
    /// last such variable.
    pub telescopes: Vec<Option<std::sync::Arc<[antt_text::copy::Position]>>>,
    /// In a goal's record: [`ContextVariables`]. For what a refusal's sides compute to: those of them that the quoted sides or their variables' types name ([`shows::Elab::tell_the_sides_their_variables`]). Empty elsewhere.
    pub variables: ContextVariables,
    /// In a goal's record: the variables that have a line there, "(not in scope)", and that no text can name, each by its level, with its type, a term over the whole
    /// context. One of them may stand for an implicit argument that is not written (`shown_calls::Index::fill`). Empty elsewhere.
    pub unnameable: Vec<(u32, TmId)>,
    /// the `where` functions whose calls are shown by name
    pub helpers: Vec<shown_helpers::Helper>,
    /// in a goal's record: the levels of the variables whose types were too large to write out. Empty elsewhere.
    pub too_large: Vec<u32>,
    /// The variables that no text can name where the print stands, that are shown apart from their own names, and whose own names the TEXT wrote (`LiveBinder::written`: further out, say; not one that
    /// is only declared so): each by its level, with that name, and whether a name with no entry hides it. Nearly always empty, and thin.
    pub written_elsewhere: Few<(u32, String, bool)>,
    /// `antt_text::copy::ByLevel::parts`
    pub parts: Few<(u32, antt_text::copy::PartOf)>,
}

impl ContextNames {
    fn of(scope: &crate::live_scope::LiveScope<'_>, depth: usize) -> ContextNames {
        ContextNames {
            names: (0..depth).map(|l| scope.name(l).to_string()).collect(),
            written: (0..depth)
                .map(|l| scope.written_by(l, scope.name(l)))
                .collect(),
            records: (0..depth).map(|l| scope.record(l)).collect(),
            unwritable: (0..depth).map(|l| !scope.writable(l)).collect(),
            kinds: (0..depth).map(|l| scope.kind_of(l)).collect(),
            instances: (0..depth)
                .map(|l| scope.instance(l) == Some(true))
                .collect(),
            other_instances: (0..depth as u32)
                .filter(|l| scope.instance(*l as usize) == Some(false))
                .collect::<Vec<_>>()
                .into(),
            found_again: scope.found_again.clone(),
            faces_bear: scope.faces_bear,
            under_a_face: scope.under_a_face.clone(),
            telescopes: by_level(
                (0..depth)
