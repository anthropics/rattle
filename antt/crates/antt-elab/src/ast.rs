// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Abstract syntax (spec §3.2): a declaration's terms after scope checking and fixity
//! resolution. Names are resolved — a variable is its binder's id, a global is an entry of the
//! elaborator's table, an operator application is a tree — but nothing is typed yet. Nodes
//! live in an arena per declaration ([`Ast`], indexed by [`TmRef`]); binders keep the token
//! they were written as (its text is the name, its span the binding site); every node keeps
//! the span the elaborator reports errors and hover types at.

use crate::cst::Assoc;
use crate::deep::{
    self,
    Piece::{Field, Tree, Trees},
};
use crate::span::Span;
use crate::token::TokIx;
use antt_terms::level::{Level as KLevel, LevelParam};
use antt_text::copy::LevelBounds;
use std::fmt;

/// An entry of the elaborator's global table (definitions, sorts, constructors, records,
/// fields, `where`-lifted locals): what a non-local name resolves to. The table itself, and the
/// kernel identities behind each entry, belong to the session that admits declarations.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub struct GlobalId(pub u32);

/// Which binder a local variable is bound by. For a binder whose name is written, this is where:
/// a byte offset into the source text it was read from. (A front end that is not antt's parser
/// gives the place of the name in its own text: `crate::names`.) For a binder whose name a front
/// end generated or gave, which stands in no text, it is the name's number among such names of its
/// table. Every binder of a scoped tree has one, and no binder stands in
/// the scope of another that has the same one. A use of a local variable holds nothing else: it
/// means the enclosing binder of that id.
/// (The order is for sorted containers: which of two binders is the inner one is not read off it.)
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub struct BinderId(Id);

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
enum Id {
    At(u32),
    Given(u32),
    Generated(u32),
    Inserted(u32),
    None,
}

impl BinderId {
    /// The id of a context slot that no variable of the scoped tree refers to.
    pub const NONE: BinderId = BinderId(Id::None);

    /// The binder whose name is written at `at`.
    pub fn at(at: crate::span::Span) -> BinderId {
        BinderId(Id::At(at.start))
    }

    /// The binder whose name is written at byte `offset`.
    pub const fn at_byte(offset: u32) -> BinderId {
        BinderId(Id::At(offset))
    }

    /// The binder whose name is the `n`-th generated name of its table
    /// ([`crate::token::Tokens::binder_id`]).
    pub(crate) const fn generated(n: u32) -> BinderId {
        BinderId(Id::Generated(n))
    }

    /// The binder that antt inserts for a `⦃x⦄` of a signature or a constructor that the text does not name. `n`: its token's number ([`TokIx::is_inserted`]).
    pub(crate) const fn inserted(n: u32) -> BinderId {
        BinderId(Id::Inserted(n))
    }

    pub(crate) fn is_inserted(self) -> bool {
        matches!(self.0, Id::Inserted(_))
    }

    /// The binder of a given name: the `n`-th, from 0, of its table's names that stand in no text
    /// ([`crate::token::Tokens::binder_id`]).
    pub(crate) const fn given(n: u32) -> BinderId {
        BinderId(Id::Given(n))
    }

    /// Where the binder's name is written, if it is written.
    pub fn place(self) -> Option<u32> {
        match self.0 {
            Id::At(byte) => Some(byte),
            Id::Given(_) | Id::Generated(_) | Id::Inserted(_) | Id::None => None,
        }
    }

    /// Whether text can name the binder by its spelling: its name is written, or given.
    pub fn nameable(self) -> bool {
        matches!(self.0, Id::At(_) | Id::Given(_))
    }

    /// Whether a front end generated the binder's name, or antt inserted the binder. No text names such a binder, whatever the
    /// text spells: a generated one is mentioned only through its `Var`.
    pub fn is_generated(self) -> bool {
        matches!(self.0, Id::Generated(_) | Id::Inserted(_))
    }

    /// The binder's number among its table's names that stand in no text (given or generated), if
    /// it has one.
    pub(crate) fn unwritten_number(self) -> Option<u32> {
        match self.0 {
            Id::Given(n) | Id::Generated(n) => Some(n),
            Id::At(_) | Id::Inserted(_) | Id::None => None,
        }
    }

    /// As one number, for [`antt_text::show::Step::Let`].
    pub(crate) fn packed(self) -> u64 {
        let (kind, n) = match self.0 {
            Id::At(n) => (0, n),
            Id::Given(n) => (1, n),
            Id::Generated(n) => (2, n),
            Id::Inserted(_) | Id::None => (3, 0),
        };
        kind << 32 | u64::from(n)
    }

    pub(crate) fn unpacked(it: u64) -> BinderId {
        BinderId(match it >> 32 {
            0 => Id::At(it as u32),
            1 => Id::Given(it as u32),
            2 => Id::Generated(it as u32),
            _ => Id::None,
        })
    }

    /// A number of its own for each id but [`BinderId::NONE`], for a table keyed on ids.
    pub(crate) fn key(self) -> u64 {
        match self.0 {
            Id::At(byte) => u64::from(byte) << 1,
            // (a table numbers given and generated names in one sequence, so `n` tells them apart)
            Id::Given(n) | Id::Generated(n) => u64::from(n) << 1 | 1,
            Id::Inserted(n) => 1 << 40 | u64::from(n),
            Id::None => u64::MAX,
        }
    }
}

/// For a message to whoever built the tree: "named at byte 12 of this text".
impl std::fmt::Display for BinderId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            Id::At(byte) => write!(f, "named at byte {byte} of this text"),
            Id::Given(n) | Id::Generated(n) => write!(
                f,
                "whose name stands in no text (number {n}, counting from 0, among such names of its table)"
            ),
            Id::Inserted(_) | Id::None => f.write_str("that has no name"),
        }
    }
}

/// A node of a declaration's [`Ast`].
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct TmRef(pub u32);

/// What one run of a declaration makes of a probe `{! e !}` (spec §4.7; [`Ast::take_probes`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Probed {
    /// the probe as it is written: where a type is synthesized, `e` is part of the text
    Written,
    /// a hole with nothing in it
    Bare,
    /// `e`, as if the brackets were parentheses
    Filled,
}

/// One declaration's term arena.
#[derive(Clone, Debug, Default)]
pub struct Ast {
    nodes: Vec<(Span, Tm)>,
    /// who made which nodes, where a plug-in made some, or antt read some for a plug-in or a host ([`Ast::made`]). (Boxed: few arenas
    /// have any, and an arena is moved about inside its group.)
    made: Option<Box<Runs>>,
    /// What few arenas have, boxed for the same reason as `made`. The scope checker holds arenas by value in frames that recur once for each level of nested
    /// declarations, so each field added to `Ast` makes such nests shallower (docs/elaborator/messages-as-data.md, section 6). A new list that is mostly empty goes in [`Seldom`].
    seldom: Option<Box<Seldom>>,
    /// The arena's number, which the builder that made it gave it ([`crate::build::Builder::group`]: antt's scope checker makes its arenas through a
    /// builder too). No other arena of its entry, and so of its module, has it; 0 only in an arena that holds nothing. With a node's number it
    /// tells the node from every other of the module, whatever their places: a host may build many nodes at one span. Whoever lays
    /// what the elaborator recorded over a print goes by it. It is no part of what the arena says: arenas are compared without it, and no key is made of it.
    tree: u32,
}

impl PartialEq for Ast {
    fn eq(&self, other: &Ast) -> bool {
        let Ast {
            nodes,
            made,
            // (of what `seldom` holds, only `brought` and `level_bounds` are compared)
            seldom: _,
            tree: _,
        } = self;
        (nodes, made, self.brought()) == (&other.nodes, &other.made, other.brought())
            && self.level_bounds() == other.level_bounds()
    }
}

impl Eq for Ast {}

/// [`Ast::seldom`].
#[derive(Clone, Debug, Default)]
struct Seldom {
    /// the nodes that stand for the members of sets ([`Ast::bring`]), in rising order: they stand in no text
    brought: Vec<TmRef>,
    /// The nodes that antt made for what the text means and does not write ([`Ast::made_for_no_text`]), in rising order: what a look-up goes by, the operator of a `do` block, the rest
    /// of a λ after a binder, and the value of an `open` line, built again at each use. Each has the place of the text that it was made for. It is no part of what the arena says: arenas are compared
    /// without it, and no key is made of it.
    unwritten: Vec<TmRef>,
    /// the constructors that are written by their module's whole path inside a block that declares them, in rising order. The text is in the key
    whole_paths: Vec<TmRef>,
    /// [`Ast::with_its_blocks`]: the node that each `do` block stands for, and the place of the whole block. Arenas are compared without it, and no key is made of it
    blocks: Vec<(TmRef, Span)>,
    /// what antt's scope checker noted in the terms that a front end had it read into this arena
    /// (`crate::session::entry::Entry::term`), for the session to tell with the arena's group. Empty in a file's group, which its own scope
    /// checker tells. It is no part of what the arena says: arenas are compared without it, and no key is made of it.
    noted: Vec<crate::scope::PatternRead>,
    /// `noted` of the module telescopes that were grafted in ([`Ast::graft`])
    noted_above: Vec<crate::scope::PatternRead>,
    /// the terms that a front end had antt read into this arena, in rising order. Arenas are compared without it
    guests: Vec<Guest>,
    /// [`Ast::instances`]. Arenas are compared without it, and no key is made of it
    instances: Option<std::sync::Arc<Instances>>,
    /// [`Ast::refused_for_a_form`]
    refused_for_a_form: Option<(crate::scope::ScopeError, Vec<GlobalId>)>,
    /// where probes stood in what a front end dropped, for the note that they were not judged
    probes_dropped: Vec<Span>,
    /// [`Ast::as_built`]
    made_for: Vec<(TmRef, TmRef)>,
    /// [`Ast::instances_told`]
    instances_told: Vec<InstanceTold>,
    /// [`Ast::level_bounds`]
    level_bounds: Vec<(u32, Level)>,
    /// [`crate::session::entry::Built::derives_nothing`]
    derives_nothing: bool,
}

/// Where: a block's place among those around a group, from the outermost, or `u32::MAX` for the group. The instance, what its name passes, and whether it is hidden there.
pub(crate) type InstanceTold = (u32, GlobalId, Passes, bool);

/// What a look-up in an arena's text goes by (spec §4.11a). The session writes it when it takes the group in.
#[derive(Debug)]
pub(crate) struct Instances {
    /// in the parameters of each `module _` block around, outermost first
    pub above_blocks: Vec<InScope>,
    /// everywhere else
    pub here: InScope,
    /// the group declares something `pub`
    pub public: bool,
    /// the group's binders in `⦃ ⦄`, and those of `let instance`
    pub binders: std::sync::Arc<crate::hash::Set<BinderId>>,
}

/// The definitions that are marked `instance`, at one place.
#[derive(Debug)]
pub(crate) struct InScope {
    /// a name for each: the admitted ones in scope, then the group's `where`-bound ones
    pub names: Vec<TmRef>,
    /// those in scope that were not admitted
    pub not_admitted: Vec<TmRef>,
    /// what a look-up there reads
    pub read: crate::records::Read,
}

/// A term that antt read for a front end: its nodes `from..to`, its text, the names that the text has for the variables bound around it, what else is lent to it, and what its
/// scope says of names.
#[derive(Clone, Debug)]
pub(crate) struct Guest {
    pub from: u32,
    to: u32,
    pub at: Span,
    /// the host lists instances for it, and it is not read under them; what is pasted into it may be
    pub instances_aside: bool,
    pub names: std::sync::Arc<[(BinderId, String)]>,
    pub lent: std::sync::Arc<[crate::scope::OpenedHere]>,
    pub told: std::sync::Arc<crate::scope::Told>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Runs(Vec<Made>);

/// The nodes numbered `from..to` were made while `by` was at work.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Made {
    from: u32,
    to: u32,
    by: Maker,
}

/// Who made a run of nodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Maker {
    /// a plug-in, called for one use of its syntax
    Plugin(std::sync::Arc<ByPlugin>),
    /// antt, which a plug-in or a host asked to read this stretch of the text as a term
    Antt(Span),
}

/// One call of `crate::plugin::Plugin::build`, for the words of a refusal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ByPlugin {
    /// the use, delimiters included
    pub at: Span,
    /// the export's own name
    pub export: String,
    /// the module that exports it
    pub module: String,
    /// `crate::plugin::Plugin::describe`
    pub plugin: String,
}

impl ByPlugin {
    /// `what` as this plug-in's fault, at the use.
    pub(crate) fn blamed(&self, what: impl std::fmt::Display) -> String {
        format!(
            "the plug-in that builds `{}` {what}: a bug in the plug-in ({}), not in this text",
            self.export, self.plugin
        )
    }
}

impl Ast {
    pub fn push(&mut self, span: Span, tm: Tm) -> TmRef {
        self.nodes.push((span, tm));
        TmRef(self.nodes.len() as u32 - 1)
    }

    pub fn get(&self, r: TmRef) -> &Tm {
        &self.nodes[r.0 as usize].1
    }

    /// Whether `r` is an operator with a place left open.
    pub(crate) fn is_a_section(&self, r: TmRef) -> bool {
        matches!(self.get(r), Tm::OpApp { args, .. } if args.iter().any(Option::is_none))
    }

    pub fn span(&self, r: TmRef) -> Span {
        self.nodes[r.0 as usize].0
    }

    /// The arena's number in its module.
    pub(crate) fn tree(&self) -> u32 {
        self.tree
    }

    /// [`crate::build::Builder::group`] alone calls it.
    pub(crate) fn set_tree(&mut self, tree: u32) {
        self.tree = tree;
    }

    /// Where the probes `{! e !}` of the arena stand, or stood in what a front end dropped.
    pub(crate) fn probes(&self) -> impl Iterator<Item = Span> + '_ {
        let here = self.nodes.iter().filter(|(_, tm)| tm.is_a_probe());
        here.map(|(at, _)| at).chain(self.probes_dropped()).copied()
    }

    pub(crate) fn probes_dropped(&self) -> &[Span] {
        self.seldom.as_ref().map_or(&[], |few| &few.probes_dropped)
    }

    /// Make of each probe `{! e !}` what `how` says of its place ([`Probed`]). `e` in
    /// the probe's place has its own span, unless it is a hole. (What a probe held stays in the arena where nothing refers to it any more. A probe inside
    /// `e` was made before the one around it, so it has been dealt with when `e` is put in that one's place.)
    pub(crate) fn take_probes(&mut self, how: &dyn Fn(Span) -> Probed) {
        for r in 0..self.nodes.len() {
            let (at, Tm::Head(Head::Hole { name, contents })) = &self.nodes[r] else {
                continue;
            };
            let Some(contents) = *contents else { continue };
            self.nodes[r] = match how(*at) {
                Probed::Written => continue,
                Probed::Bare => (
                    *at,
                    Tm::Head(Head::Hole {
                        name: *name,
                        contents: None,
                    }),
                ),
                // (contents that are a hole themselves: one place, so that it is one goal)
                Probed::Filled => match self.nodes[contents.0 as usize].clone() {
                    (_, hole @ Tm::Head(Head::Hole { .. })) => (*at, hole),
                    e => {
                        self.noted_as(contents, TmRef(r as u32));
                        e
                    }
                },
            };
        }
    }

    /// What the arena's lists say of the node `from` they say of `to`, which takes its term.
    fn noted_as(&mut self, from: TmRef, to: TmRef) {
        let innermost = self
            .runs()
            .iter()
            .position(|m| m.from <= from.0 && from.0 < m.to);
        if let Some((k, by @ Maker::Plugin(_))) = innermost.map(|k| (k, self.runs()[k].by.clone()))
        {
            let (from, to) = (to.0, to.0 + 1);
            (self.made.get_or_insert_default().0).insert(k, Made { from, to, by });
        }
        let Some(few) = &mut self.seldom else { return };
        for all in [&mut few.unwritten, &mut few.whole_paths] {
            let find = |r: TmRef| all.binary_search_by_key(&r.0, |it| it.0);
            if let (Ok(_), Err(at)) = (find(from), find(to)) {
                all.insert(at, to);
            }
        }
        let block = few
            .blocks
            .iter()
            .find(|it| it.0 == from)
            .map(|it| (to, it.1));
        few.blocks.extend(block);
    }

    /// The entries of the lists of the arena's tactic calls that are bare names of globals: the name's node, its global, and whether
    /// the entry is marked `←`. `lists`: of a tactic and the number of one of its shapes, for each argument of a call by that
    /// shape, whether it stands at a list's place.
    pub(crate) fn named_in_lists(
        &self,
        lists: &dyn Fn(GlobalId, u32) -> Vec<bool>,
    ) -> Vec<(TmRef, GlobalId, bool)> {
        let mut found = Vec::new();
        for (_, tm) in &self.nodes {
            let Tm::Tactic {
                tactic,
                shape,
                args,
                own,
                ..
            } = tm
            else {
                continue;
            };
            let at_a_list = args.iter().zip(lists(*tactic, *shape));
            for arg in (at_a_list.filter_map(|(arg, list)| list.then_some(arg))).chain(own) {
                let entries = match self.get(*arg) {
                    Tm::Tuple(items) => items.as_slice(),
                    _ => std::slice::from_ref(arg),
                };
                found.extend(entries.iter().filter_map(|e| {
                    // (through a mark; and through a probe `{! S !}`, whose contents may be put in its place later)
                    let (mut name, mut back) = (*e, false);
                    loop {
                        match self.get(name) {
                            Tm::Back(marked) => (name, back) = (*marked, true),
                            Tm::Head(Head::Hole {
                                contents: Some(held),
                                ..
                            }) => name = *held,
                            Tm::Head(Head::Global(g, _)) => return Some((name, *g, back)),
                            _ => return None,
                        }
                    }
                }));
            }
        }
        found
    }

    /// Makes of the node `name`, a set's bare name in a tactic's list, a [`Tm::Brought`] with these members, each as a text names it
    /// and with whether it is marked `←`. The new nodes have the name's place. What refers to `name` goes on doing so.
    pub(crate) fn bring(&mut self, name: TmRef, members: &[(Head, bool)]) {
        let at = self.span(name);
        let by = self.push(at, self.get(name).clone());
        let members = (members.iter())
            .map(|(member, back)| {
                let named = self.push(at, Tm::Head(member.clone()));
                self.seldom_mut().brought.push(named);
                if !back {
                    return named;
                }
                let marked = self.push(at, Tm::Back(named));
                self.seldom_mut().brought.push(marked);
                marked
            })
            .collect();
        self.replace(name, Tm::Brought { by, members });
    }

    /// Whether `r` stands for a member of a set, with its mark or without: it is written in no text, and its place is the set's
    /// name's.
    pub(crate) fn is_brought(&self, r: TmRef) -> bool {
        self.brought().binary_search_by_key(&r.0, |b| b.0).is_ok()
    }

    pub(crate) fn derives_nothing(&self) -> bool {
        (self.seldom.as_deref()).is_some_and(|it| it.derives_nothing)
    }

    pub(crate) fn derive_nothing(&mut self) {
        self.seldom_mut().derives_nothing = true;
    }

    /// `None`: no instance is in scope, and the group marks and binds none.
    pub(crate) fn instances(&self) -> Option<&Instances> {
        self.seldom.as_deref()?.instances.as_deref()
    }

    /// Of a group's first arena: its refusal, unless each `unfold … in` that other modules meet turns out to be one that they need not open; and what those open beyond the line.
    pub(crate) fn refused_for_a_form(&self) -> Option<&(crate::scope::ScopeError, Vec<GlobalId>)> {
        self.seldom.as_deref()?.refused_for_a_form.as_ref()
    }

    pub(crate) fn refuse_for_a_form(&mut self, why: crate::scope::ScopeError, of: Vec<GlobalId>) {
        self.seldom_mut().refused_for_a_form = Some((why, of));
    }

    pub(crate) fn set_instances(&mut self, instances: Instances) {
        self.seldom_mut().instances = Some(std::sync::Arc::new(instances));
    }

    /// The instances that `use` lines which are read after the header have brought or hidden, where each block around the group begins and at the group.
    pub(crate) fn instances_told(&self) -> &[InstanceTold] {
        (self.seldom.as_deref()).map_or(&[], |few| &few.instances_told)
    }

    /// The level parameters that are declared as `h ≥ ℓ`, each by its number, with the bound: those of the blocks around first.
    pub(crate) fn level_bounds(&self) -> &[(u32, Level)] {
        (self.seldom.as_deref()).map_or(&[], |few| &few.level_bounds)
    }

    /// What [`Self::level_bounds`] come to, among `levels` parameters: a parameter in a bound stands with its own bound. `Err`: the number of one whose bound cannot be one.
    pub(crate) fn levels_at_least(&self, levels: usize) -> Result<LevelBounds, u32> {
        let (mut mean, mut all) = (Vec::new(), Vec::new());
        for (k, least) in self.level_bounds() {
            let in_order = (mean.len()..levels).contains(&(*k as usize));
            mean.extend((mean.len() as u32..*k).map(|j| KLevel::param(LevelParam(j), 0)));
            let least = least.as_a_bound(&mean).filter(|_| in_order).ok_or(*k)?;
            mean.push(KLevel::param(LevelParam(*k), 0).max(&least));
            all.push((LevelParam(*k), least));
        }
        Ok(all.into())
    }

    pub(crate) fn bound_level(&mut self, k: u32, least: Level) {
        self.seldom_mut().level_bounds.push((k, least));
    }

    pub(crate) fn set_instances_told(&mut self, told: Vec<InstanceTold>) {
        if !told.is_empty() || !self.instances_told().is_empty() {
            self.seldom_mut().instances_told = told;
        }
    }

    /// [`Seldom::brought`].
    fn brought(&self) -> &[TmRef] {
        self.seldom.as_deref().map_or(&[], |few| &few.brought)
    }

    /// Notes that the nodes from number `from` on are a [`Guest`]'s.
    pub(crate) fn read_for_a_host(
        &mut self,
        (from, at, instances_aside): (u32, Span, bool),
        names: Vec<(BinderId, String)>,
        (lent, told): (
            Vec<crate::scope::OpenedHere>,
            std::sync::Arc<crate::scope::Told>,
        ),
    ) {
        let (to, names, lent) = (self.nodes.len() as u32, names.into(), lent.into());
        let guest = Guest {
            from,
            to,
            at,
            instances_aside,
            names,
            lent,
            told,
        };
        self.seldom_mut().guests.push(guest);
    }

    /// The [`Guest`] that `r` is a node of.
    pub(crate) fn guest(&self, r: TmRef) -> Option<&Guest> {
        let all = &self.seldom.as_deref()?.guests;
        (all.get(all.partition_point(|g| g.to <= r.0))).filter(|g| g.from <= r.0)
    }

    pub(crate) fn guests(&self) -> &[Guest] {
        self.seldom.as_deref().map_or(&[], |few| &few.guests)
    }

    /// The lists, to add to. (Whoever has nothing to add does not ask: the box is made here.)
    fn seldom_mut(&mut self) -> &mut Seldom {
        self.seldom.get_or_insert_default()
    }

    /// Notes that the nodes from number `from` on were made for what the text means and does not write.
    pub(crate) fn made_for_no_text(&mut self, from: usize) {
        let to = self.nodes.len();
        if from >= to {
            return;
        }
        let unwritten = &mut self.seldom_mut().unwritten;
        // (a run of such nodes may hold another, which has been noted already: an opened operator that stands for a `do` block's)
        unwritten.truncate(unwritten.partition_point(|r| (r.0 as usize) < from));
        unwritten.extend((from..to).map(|r| TmRef(r as u32)));
    }

    /// Notes that the constructor `r` is meant as other modules see it, as [`Head::FromOutside`] means an item.
    pub(crate) fn meant_from_outside(&mut self, r: TmRef) {
        self.seldom_mut().whole_paths.push(r);
    }

    pub(crate) fn is_meant_from_outside(&self, r: TmRef) -> bool {
        let all = self
            .seldom
            .as_deref()
            .map_or(&[][..], |few| &few.whole_paths);
        all.binary_search_by_key(&r.0, |it| it.0).is_ok()
    }

    /// Notes that `r` is what the `do` block at `at` stands for.
    pub(crate) fn stands_for_a_block(&mut self, r: TmRef, at: Span) {
        self.seldom_mut().blocks.push((r, at));
    }

    /// The place of `r`, with each `do` block in it whole: what a block stands for has the place of its first statement alone.
    pub(crate) fn with_its_blocks(&self, r: TmRef) -> Span {
        let blocks = self.seldom.as_deref().map_or(&[][..], |few| &few.blocks);
        let (mut todo, mut seen) = (vec![r], crate::hash::Set::new());
        while let Some(part) = todo.pop().filter(|_| !blocks.is_empty()) {
            if seen.insert(part) {
                self.children(part, &mut todo);
            }
        }
        let within = blocks.iter().filter(|(block, _)| seen.contains(block));
        within.fold(self.span(r), |all, (_, at)| all.join(*at))
    }

    /// `at`, with each `do` block whole that begins in it.
    pub(crate) fn with_the_blocks_begun_at(&self, at: Span) -> Span {
        let blocks = self.seldom.as_deref().map_or(&[][..], |few| &few.blocks);
        let begun = blocks
            .iter()
            .filter(|(_, it)| (at.start..at.end).contains(&it.start));
        begun.fold(at, |all, (_, it)| all.join(*it))
    }

    /// Whether what stands at the place of `r` is no text of `r`: antt made the node for what no text writes, it stands for a member of a set, or a plug-in
    /// made it.
    pub(crate) fn stands_in_no_text(&self, r: TmRef) -> bool {
        // (of the runs that hold a node the first noted is the innermost)
        let innermost = self.runs().iter().find(|m| m.from <= r.0 && r.0 < m.to);
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        unwritten.binary_search_by_key(&r.0, |u| u.0).is_ok()
            || self.is_brought(r)
            || innermost.is_some_and(|m| matches!(m.by, Maker::Plugin(_)))
    }

    /// For each node its [`antt_tree::syntax::Marks`], as far as the arena's lists say them, and `rest` on those that antt made. Empty: none has any.
    pub(crate) fn marks(&self, rest: u8) -> Vec<u8> {
        use antt_tree::syntax::Marks;
        if self.made.is_none() && self.seldom.is_none() {
            return Vec::new();
        }
        let mut all = vec![0; self.nodes.len()];
        for (mark, by) in all.iter_mut().zip(self.makers()) {
            *mark |= Marks::UNWRITTEN * u8::from(by.is_some());
        }
        let Some(few) = &self.seldom else { return all };
        (few.unwritten.iter()).for_each(|r| all[r.0 as usize] |= Marks::UNWRITTEN | rest);
        (few.brought.iter()).for_each(|r| all[r.0 as usize] |= Marks::UNWRITTEN | Marks::BROUGHT);
        for guest in &few.guests {
            let nodes = &mut all[guest.from as usize..guest.to as usize];
            nodes.iter_mut().for_each(|mark| *mark |= Marks::GUEST);
        }
        all
    }

    /// The binders and the body of `r`, if it is the rest of a λ: each binder, or group with one type, has a node ([`crate::build::Group::lam`]).
    /// With `or_nested`, a λ that was written by itself counts too, but for the whole of a guest, which is its last node.
    pub(crate) fn rest_of_a_lambda(
        &self,
        r: TmRef,
        or_nested: bool,
    ) -> Option<(&[LamBinder], TmRef)> {
        let Tm::Lam(binders, body) = self.get(r) else {
            return None;
        };
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        let counts = match or_nested {
            true => self.guest(r).is_none_or(|it| r.0 + 1 != it.to),
            false => unwritten.binary_search_by_key(&r.0, |u| u.0).is_ok(),
        };
        counts.then_some((binders, *body))
    }

    /// `binders` with those of the rest of their λ, and its body.
    pub(crate) fn whole_lambda(
        &self,
        binders: &[LamBinder],
        mut body: TmRef,
        or_nested: bool,
    ) -> (Vec<LamBinder>, TmRef) {
        let mut all = binders.to_vec();
        while let Some((more, under)) = self.rest_of_a_lambda(body, or_nested) {
            all.extend_from_slice(more);
            body = under;
        }
        (all, body)
    }

    /// Whether `r` is the use of a field that an `open` brought: a projection from a value that the scope checker put in, or an operator that is one.
    pub(crate) fn is_an_opened_field(&self, r: TmRef) -> bool {
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        match self.get(r) {
            Tm::Proj(of, _) => unwritten.binary_search_by_key(&of.0, |u| u.0).is_ok(),
            Tm::OpApp { op, .. } => matches!(op, Head::ProjOf { .. }),
            _ => false,
        }
    }

    /// Overwrite node `r`'s term, keeping its span: for a pass that must hand out a node before
    /// its contents are complete (mixfix resolution assembles `×` chains after its climb).
    pub(crate) fn replace(&mut self, r: TmRef, tm: Tm) {
        self.nodes[r.0 as usize].1 = tm;
    }

    /// The cofibration that node `r` holds, taken out of it.
    pub(crate) fn take_cof(&mut self, r: TmRef) -> Option<Cof> {
        match &mut self.nodes[r.0 as usize].1 {
            Tm::Cof(c) => Some(std::mem::replace(c, Cof::Eq(Dim::Zero, Dim::Zero))),
            _ => None,
        }
    }

    /// Writes out the levels that names pass: `f` becomes `f {σ, _}`, and an operator's application a call. `own`: how many levels of its own the item has behind those, or `None` if it takes none of them.
    /// For a derived name `own` and `stay` are asked of its data type. Left as they are: a name that passes terms, a section, a bare name among a tactic's arguments, which may be no term there, and the names that `stay`.
    pub(crate) fn write_out_what_names_pass(
        &mut self,
        own: &dyn Fn(GlobalId, &Passes) -> Option<usize>,
        stay: &dyn Fn(TmRef, GlobalId, &Passes) -> bool,
    ) {
        if !self.a_name_passes() {
            return;
        }
        let entries = self.among_the_arguments_of_tactics();
        let mut written: crate::hash::Map<TmRef, TmRef> = Default::default();
        for (at, (_, tm)) in (0..).map(TmRef).zip(&self.nodes) {
            if let Tm::App(f, Arg::Levels(_)) = tm {
                written.insert(*f, at);
            }
        }
        for at in (0..self.nodes.len() as u32).map(TmRef) {
            let (span, tm) = self.nodes[at.0 as usize].clone();
            let (g, passes, operands, derived) = match tm {
                Tm::Head(_) if entries.contains(&at) => continue,
                Tm::Head(Head::Global(g, passes)) => (g, passes, None, None),
                Tm::Head(Head::Derived(mut it)) => {
                    (it.sort, std::mem::take(&mut it.passes), None, Some(it))
                }
                Tm::OpApp {
                    op: Head::Global(g, passes),
                    args,
                    ..
                } if !args.contains(&None) => (g, passes, Some(args), None),
                _ => continue,
            };
            let passed = passes.levels().iter().flatten().map(Level::of_the_kernels);
            let mut levels = Vec::from_iter(passed);
            if levels.is_empty() || stay(at, g, &passes) {
                continue;
            }
            let more = derived
                .as_ref()
                .is_some_and(|it| it.which.has_a_level_more());
            let own = own(g, &passes).map(|own| own + usize::from(more));
            let head = Tm::Head(derived.map_or(Head::global(g), Head::Derived));
            if let (None, Some(call)) = (&operands, written.get(&at)) {
                if let (Some(_), Tm::App(_, Arg::Levels(its))) =
                    (own, &mut self.nodes[call.0 as usize].1)
                {
                    its.splice(..0, levels);
                }
                self.replace(at, head);
                continue;
            }
            let from = self.nodes.len();
            let mut call = match own {
                Some(own) => {
                    levels.extend(std::iter::repeat_n(Level::Blank, own));
                    Tm::App(self.push(span, head), Arg::Levels(levels))
                }
                None => head,
            };
            for operand in operands.into_iter().flatten().flatten() {
                call = Tm::App(self.push(span, call), Arg::Explicit(operand));
            }
            self.replace(at, call);
            let made = (from..self.nodes.len()).map(|new| (TmRef(new as u32), at));
            self.seldom_mut().made_for.extend(made);
        }
    }

    pub(crate) fn a_name_passes(&self) -> bool {
        self.terms().any(|t| match t {
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h.passes().is_some_and(|it| !it.is_empty()),
            _ => false,
        })
    }

    /// The arguments of tactics' calls, and the parts of the lists among them.
    pub(crate) fn among_the_arguments_of_tactics(&self) -> crate::hash::Set<TmRef> {
        let mut entries = crate::hash::Set::new();
        let calls = self.terms().filter_map(|t| match t {
            Tm::Tactic { args, .. } => Some(args),
            _ => None,
        });
        let mut todo = Vec::from_iter(calls.flatten().copied());
        while let Some(arg) = todo.pop() {
            entries.insert(arg);
            match self.get(arg) {
                Tm::Tuple(items) => todo.extend(items),
                Tm::Back(it)
                | Tm::Head(Head::Hole {
                    contents: Some(it), ..
                }) => todo.push(*it),
                _ => {}
            }
        }
        entries
    }

    /// The node for which [`Self::write_out_what_names_pass`] made `t`, or `t`.
    pub(crate) fn as_built(&self, t: TmRef) -> TmRef {
        let made = self.seldom.as_deref().map_or(&[][..], |few| &few.made_for);
        (made.binary_search_by_key(&t.0, |it| it.0.0)).map_or(t, |at| made[at].1)
    }

    /// The pattern a transient `PatTuple` node holds, MOVED out of it (an empty tuple, which no
    /// text can write, is left): the read-back consumes each such node once; moved, not copied, so
    /// that a tuple pattern costs its size and not the square of its nesting depth. `None` for any
    /// other node.
    pub(crate) fn take_tuple_pattern(&mut self, r: TmRef) -> Option<Pat> {
        match &mut self.nodes[r.0 as usize].1 {
            Tm::PatTuple(ps) => {
                assert!(
                    !ps.is_empty(),
                    "a tuple pattern was taken out of the syntax tree a second time"
                );
                Some(Pat::Tuple(std::mem::take(ps)))
            }
            _ => None,
        }
    }

    /// The pattern a transient `PatNest` node (`{x = p}`'s `p`, or a record's pattern) holds, moved out as a tuple's is.
    pub(crate) fn take_nested_pattern(&mut self, r: TmRef) -> Option<Pat> {
        match &mut self.nodes[r.0 as usize].1 {
            Tm::PatNest(p) => {
                assert!(
                    !matches!(p, Pat::Tuple(ps) if ps.is_empty()),
                    "a nested pattern was taken out of the syntax tree a second time"
                );
                Some(std::mem::replace(p, Pat::Tuple(Vec::new())))
            }
            _ => None,
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether a node of this arena, reachable or not, names the variable `id`. (A `where` block has an arena of its own.)
    pub(crate) fn names_the_variable(&self, id: BinderId) -> bool {
        (self.nodes.iter()).any(|(_, node)| match node {
            Tm::Head(Head::Local(x))
            | Tm::OpApp {
                op: Head::Local(x), ..
            } => *x == id,
            _ => false,
        })
    }

    /// The terms of all its nodes, reachable or not.
    pub(crate) fn terms(&self) -> impl Iterator<Item = &Tm> {
        self.nodes.iter().map(|(_, tm)| tm)
    }

    /// [`Self::terms`], to be changed in place.
    pub(crate) fn terms_mut(&mut self) -> impl Iterator<Item = &mut Tm> {
        self.nodes.iter_mut().map(|(_, tm)| tm)
    }

    /// Note that the nodes from number `from` on were made while `by` was at work. The calls nest,
    /// and each is noted as it returns: so of the runs that hold a node the first noted is the
    /// innermost.
    pub(crate) fn made(&mut self, from: u32, by: Maker) {
        let to = self.nodes.len() as u32;
        if from < to {
            let runs = self.made.get_or_insert_default();
            runs.0.push(Made { from, to, by });
        }
    }

    fn runs(&self) -> &[Made] {
        self.made.as_ref().map_or(&[], |runs| &runs.0)
    }

    /// The calls of plug-ins that made nodes here.
    pub(crate) fn plugins(&self) -> impl Iterator<Item = &std::sync::Arc<ByPlugin>> {
        self.runs().iter().filter_map(|m| match &m.by {
            Maker::Plugin(by) => Some(by),
            Maker::Antt(_) => None,
        })
    }

    /// For each node, the plug-in that made it, if one did. Empty if no run of nodes is noted.
    pub(crate) fn makers(&self) -> Vec<Option<&std::sync::Arc<ByPlugin>>> {
        if self.made.is_none() {
            return Vec::new();
        }
        let mut of = vec![None; self.nodes.len()];
        // (outermost first, so that what lies inside overwrites it)
        for m in self.runs().iter().rev() {
            of[m.from as usize..m.to as usize].fill(match &m.by {
                Maker::Plugin(by) => Some(by),
                Maker::Antt(_) => None,
            });
        }
        of
    }

    /// For each node that antt read from a stretch of the text for a plug-in or a host, that stretch. Empty if no run of nodes is noted.
    pub(crate) fn read_by_antt(&self) -> Vec<Option<Span>> {
        if self.made.is_none() {
            return Vec::new();
        }
        let mut from = vec![None; self.nodes.len()];
        // (outermost first, as above)
        for m in self.runs().iter().rev() {
            from[m.from as usize..m.to as usize].fill(match &m.by {
                Maker::Plugin(_) => None,
                Maker::Antt(at) => Some(*at),
            });
        }
        from
    }

    /// Keeps `said`, which the scope checker noted in a term that it has just read into this arena for a front end.
    pub(crate) fn note(&mut self, said: Vec<crate::scope::PatternRead>) {
        if !said.is_empty() {
            self.seldom_mut().noted.extend(said);
        }
    }

    /// What was noted in the terms read into this arena, and in those of the module telescopes that were grafted into it.
    pub(crate) fn noted(&self) -> (&[crate::scope::PatternRead], &[crate::scope::PatternRead]) {
        (self.seldom.as_deref()).map_or((&[], &[]), |few| (&few.noted, &few.noted_above))
    }

    /// The direct subterms of node `t`, pushed onto `kids`; pattern nodes and `{ℓ̄}` level-argument
    /// lists contribute none. A reference that equals the one before it is pushed once (the type of a group `(x y : A)`), so that a walk does not double at each nested group.
    pub(crate) fn children(&self, t: TmRef, kids: &mut Vec<TmRef>) {
        let mut last = None;
        self.get(t).for_each_ref(&mut |r| {
            if last.replace(r) != Some(r) {
                kids.push(r);
            }
        });
    }

    /// Whether one of the binders with which the type `t` begins is implicit.
    pub(crate) fn binds_an_implicit(&self, mut t: TmRef) -> bool {
        while let Tm::Pi(binders, rest) = self.get(t) {
            if binders.iter().any(|b| b.kind.is_implicit()) {
                return true;
            }
            t = *rest;
        }
        false
    }

    /// Append a copy of every node of `other`, its internal references shifted to their new
    /// positions; returns the shift, to apply to any reference into `other` held outside it. (A
    /// module telescope scoped once at its header is grafted into each group's arena this way.)
    pub(crate) fn graft(&mut self, other: &Ast) -> u32 {
        let shift = self.nodes.len() as u32;
        assert!(
            other.nodes.len() < (u32::MAX - shift) as usize,
            "a short tree"
        );
        for (span, tm) in &other.nodes {
            let mut tm = tm.clone();
            tm.map_refs(&mut |r| r.0 += shift);
            self.nodes.push((*span, tm));
        }
        for m in other.runs() {
            (self.made.get_or_insert_default().0).push(Made {
                from: m.from + shift,
                to: m.to + shift,
                by: m.by.clone(),
            });
        }
        if let Some(theirs) = &other.seldom {
            let mine = self.seldom_mut();
            (mine.unwritten).extend(theirs.unwritten.iter().map(|r| TmRef(r.0 + shift)));
            (mine.whole_paths).extend(theirs.whole_paths.iter().map(|r| TmRef(r.0 + shift)));
            (mine.blocks).extend(
                theirs
                    .blocks
                    .iter()
                    .map(|(r, at)| (TmRef(r.0 + shift), *at)),
            );
            (mine.noted_above).extend(theirs.noted_above.iter().chain(&theirs.noted).cloned());
            (mine.level_bounds).extend(theirs.level_bounds.iter().cloned());
            mine.guests.extend(theirs.guests.iter().map(|g| Guest {
                from: g.from + shift,
                to: g.to + shift,
                ..g.clone()
            }));
        }
        shift
    }

    /// Every node below `roots` that names, as a head or as an applied operator (a section
    /// included), a pending sibling declared by one of `toks`: the node's span (an operator's first
    /// name part) and that token, each node once, in no particular order. Only nodes below `roots`
    /// are visited (not a group's module-telescope copies); constructors in patterns are not nodes.
    pub(crate) fn mentions(&self, roots: &[TmRef], toks: &[TokIx]) -> Vec<(Span, TokIx)> {
        let mut out = Vec::new();
        let mut stack: Vec<TmRef> = roots.to_vec();
        let mut kids = Vec::new();
        // (a term shared between two places is walked once: a chain of terms each used twice by
        // the next would otherwise cost two to the power of its length)
        let mut seen = vec![false; self.nodes.len()];
        while let Some(r) = stack.pop() {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
                continue;
            }
            match self.get(r) {
                Tm::Head(Head::Sibling(t)) if toks.contains(t) => out.push((self.span(r), *t)),
                // (located at the operator's first name part as written, not the whole application)
                Tm::OpApp {
                    op: Head::Sibling(t),
                    parts,
                    ..
                } if toks.contains(t) => {
                    out.push((parts.first().copied().unwrap_or_else(|| self.span(r)), *t))
                }
                _ => {}
            }
            kids.clear();
            self.children(r, &mut kids);
            stack.extend(kids.iter().copied());
        }
        out
    }

    /// Every node below `roots` that names a global as a head or as an applied operator (a section included), a constructor too: the node's span (an operator's first
    /// name part), the global, and what the `unfold … in`s around the node name. In no particular order. A node that stands in two places counts once, with the `unfold … in`s of
    /// the first place met. A node that a plug-in made is passed over, and what antt read for the plug-in below it is not: that is the author's text.
    pub(crate) fn definitions_named(
        &self,
        roots: &[TmRef],
    ) -> Vec<(Span, GlobalId, Vec<GlobalId>)> {
        let makers = self.makers();
        let by_a_plugin = |r: TmRef| makers.get(r.0 as usize).is_some_and(Option::is_some);
        let mut out = Vec::new();
        let mut stack: Vec<(TmRef, Vec<GlobalId>)> =
            roots.iter().map(|r| (*r, Vec::new())).collect();
        let mut kids = Vec::new();
        let mut seen = vec![false; self.nodes.len()];
        while let Some((r, mut unfolded)) = stack.pop() {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
                continue;
            }
            // (A constructor's name stands for every constructor of that spelling in scope, and the elaborator picks one by the type. Where there is one, it is that.
            // Where there are several, none is told here. A definition that antt derives for a data type is told as the type.)
            let named = |head: &Head| match head {
                Head::Global(g, _) | Head::FromOutside(g) => Some(*g),
                Head::Con(of_the_spelling) => match &of_the_spelling[..] {
                    [only] => Some(*only),
                    _ => None,
                },
                Head::Derived(it) => Some(it.sort),
                _ => None,
            };
            // (and the definitions that list what the name passes)
            fn lines(head: &Head) -> impl Iterator<Item = GlobalId> {
                (head.passes().into_iter()).flat_map(|it| it.rows().map(GlobalId))
            }
            match self.get(r) {
                Tm::Head(head) if !by_a_plugin(r) => {
                    for g in named(head).into_iter().chain(lines(head)) {
                        out.push((self.span(r), g, unfolded.clone()));
                    }
                }
                Tm::OpApp { op, parts, .. } if !by_a_plugin(r) => {
                    for g in named(op).into_iter().chain(lines(op)) {
                        let at = parts.first().copied().unwrap_or_else(|| self.span(r));
                        out.push((at, g, unfolded.clone()));
                    }
                }
                Tm::Unfold(named, _) if !by_a_plugin(r) => {
                    unfolded.extend(named.iter().map(|(_, g)| *g));
                }
                _ => {}
            }
            kids.clear();
            self.children(r, &mut kids);
            stack.extend(kids.iter().map(|k| (*k, unfolded.clone())));
        }
        out
    }

    /// Every name that an `unfold … in` below `roots` opens, with its place, in no particular order. A node that a plug-in made is passed over.
    pub(crate) fn unfolded_below(&self, roots: &[TmRef]) -> Vec<(Span, GlobalId)> {
        let makers = self.makers();
        let by_a_plugin = |r: TmRef| makers.get(r.0 as usize).is_some_and(Option::is_some);
        let (mut out, mut stack, mut kids) = (Vec::new(), roots.to_vec(), Vec::new());
        let mut seen = vec![false; self.nodes.len()];
        while let Some(r) = stack.pop() {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
                continue;
            }
            if let Tm::Unfold(named, _) = self.get(r)
                && !by_a_plugin(r)
            {
                out.extend(named.iter().copied());
            }
            kids.clear();
            self.children(r, &mut kids);
            stack.extend(kids.iter().copied());
        }
        out
    }

    /// Whether a hole stands anywhere in the arena.
    pub(crate) fn has_a_hole(&self) -> bool {
        (self.nodes.iter()).any(|it| matches!(it.1, Tm::Head(Head::Hole { .. })))
    }

    /// A copy of the nodes before `len`.
    pub(crate) fn up_to(&self, len: usize) -> Ast {
        let mut copy = Ast {
            nodes: self.nodes[..len].to_vec(),
            made: self.made.clone(),
            seldom: self.seldom.clone(),
            tree: self.tree,
        };
        copy.truncate(len);
        copy
    }

    /// Whether `roots` reach each node.
    pub(crate) fn reached_from(&self, mut roots: Vec<TmRef>) -> Vec<bool> {
        let mut reached = vec![false; self.nodes.len()];
        while let Some(r) = roots.pop() {
            if !std::mem::replace(&mut reached[r.0 as usize], true) {
                self.children(r, &mut roots);
            }
        }
        reached
    }

    /// Replaces by `𝕀`, which refers to nothing, each node that a front end made, or had antt read, and then dropped. A group's key goes by what `roots` reach, and some passes go over the whole arena.
    /// `built`: a front end made all of the arena.
    pub(crate) fn forget_what_was_dropped(&mut self, roots: Vec<TmRef>, built: bool) {
        if !built && self.made.is_none() {
            return;
        }
        let (reached, all) = (self.reached_from(roots), 0..self.nodes.len() as u32);
        let runs = self.runs().iter().map(|m| m.from..m.to);
        let foreign: Vec<_> = if built { vec![all] } else { runs.collect() };
        for r in foreign.into_iter().flatten().map(|r| r as usize) {
            if !reached[r] && std::mem::replace(&mut self.nodes[r].1, Tm::I).is_a_probe() {
                let at = self.nodes[r].0;
                self.seldom_mut().probes_dropped.push(at);
            }
        }
    }

    /// Drop the nodes from `len` on (nothing may refer to them).
    pub fn truncate(&mut self, len: usize) {
        self.nodes.truncate(len);
        if let Some(runs) = &mut self.made {
            runs.0.retain_mut(|m| {
                m.to = m.to.min(len as u32);
                m.from < m.to
            });
        }
        if let Some(few) = &mut self.seldom {
            few.brought.retain(|b| (b.0 as usize) < len);
            few.unwritten.retain(|u| (u.0 as usize) < len);
            few.whole_paths.retain(|it| (it.0 as usize) < len);
            few.blocks.retain(|(b, _)| (b.0 as usize) < len);
            few.guests.retain(|g| g.to as usize <= len);
        }
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Head {
    /// a Π/λ/let/pattern/interval/cofibration-bound variable
    Local(BinderId),
    /// a definition, sort, record or projection function (applied to parameters by ordinary
    /// application), and what the `use` line that brought its name passes to it
    Global(GlobalId, Passes),
    /// a definition, sort, record or projection function that a `module _` block around this place declares, written by its module's whole path, `lib.Own.f`: it is meant as
    /// other modules see it. [`Head::Global`] stands for the item at the blocks' own variables; this takes the blocks' level parameters
    /// and parameters as arguments
    FromOutside(GlobalId),
    /// an overloaded constructor name: every constructor so named in scope; elaboration picks
    /// by the type checked against (spec §4.5)
    Con(Vec<GlobalId>),
    /// a member of the group being scoped that the kernel has not admitted yet, by the token
    /// that declares it: the function itself inside its own clauses (a structural call or an
    /// error, matches §11.9), a sibling of a `mutual` block, a data sort or an earlier constructor inside
    /// the declaration's constructor types
    Sibling(TokIx),
    /// a function of an enclosing clause's `where` block, by the token of its signature's name:
    /// the elaborator lifts it to a global over the clause's pattern variables and applies it to
    /// them (spec §4.12)
    Where(TokIx),
    /// `?` / `?name` / `{! e !}`: the hole's name if written and its candidate contents if given
    Hole {
        name: Option<TokIx>,
        contents: Option<TmRef>,
    },
    /// `_`
    Placeholder,
    /// `Y.NoConfusion`, `Y.no_confusion`, `Y.diag`, `Y.ap_c`, `Y.tail_c_d`, `Y.Below`, `Y.below`,
    /// `Y.rec_below`, `Y.set_by_fields`, `Y.discrete_by_fields` — a definition the elaborator derives
    /// for data sort `Y` (spec §6.7, Appendix B): resolved by the sort; whether it exists for
    /// that sort (not for an indexed family or a HIT) is for elaboration to say
    Derived(Box<DerivedFor>),
    /// TRANSIENT, mixfix resolution only: the `k`-th name an `open` of this file brought in, met
    /// as an operator. The scope checker rewrites it into [`Head::ProjOf`] before the sequence is
    /// returned (scope/ops.rs `resolve_seq`), so the elaborator never sees it.
    Opened { k: u32 },
    /// an opened name heading an operator application: the field `.f` (by the token that names
    /// it in the `open`'s list) projected from the opened value `of`, rebuilt at this use —
    /// elaborated exactly as the postfix projection `of.f` is
    ProjOf { of: TmRef, field: TokIx },
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DerivedFor {
    pub sort: GlobalId,
    pub which: Derived,
    /// A `module _` block around this place declares the sort, and the name is written with the module's whole path, `lib.Own.Y.no_confusion`: it is meant as [`Head::FromOutside`] means an item.
    pub from_outside: bool,
    /// what the sort's name passes
    pub passes: Passes,
}

impl Head {
    /// What the name passes, if it is a global's or a derived definition's.
    pub fn passes(&self) -> Option<&Passes> {
        match self {
            Head::Global(_, passes) => Some(passes),
            Head::Derived(it) => Some(&it.passes),
            _ => None,
        }
    }

    /// The item with nothing from a `use` line.
    pub fn global(g: GlobalId) -> Head {
        Head::Global(g, Passes::default())
    }
}

pub use antt_text::show::Passes;

/// `passes`, with each parameter that its first levels name joined with its bound, as a text's line has it.
pub(crate) fn over_bounds(passes: &Passes, bounds: &LevelBounds) -> Passes {
    use antt_text::{copy::own_level, show::Step};
    // (one that is too large stays so, for the use to refuse)
    let one = |l: &KLevel| {
        let up = |&(p, n): &(LevelParam, u64)| own_level(bounds, p.0).plus(u32::try_from(n).ok()?);
        (l.summands().1.iter().filter_map(up)).fold(l.clone(), |l, it| l.max(&it))
    };
    let joined = |steps: &[Step]| match steps {
        [Step::Levels(first), rest @ ..] => {
            let first = Step::Levels(first.iter().map(|l| l.as_ref().map(one)).collect());
            [&[first], rest].concat()
        }
        _ => steps.to_vec(),
    };
    if bounds.is_empty() {
        return passes.clone();
    }
    let all = Passes::by(joined(passes.steps()));
    match passes.fewest().len() < passes.steps().len() {
        true => all.by_way_of(&joined(passes.fewest())),
        false => all,
    }
}

// A larger `Head` costs memory and nesting depth: `Tm::OpApp`, the largest node, holds one, and the scope checker's recursion keeps nodes on the stack.
// rustc keeps `Head`'s tag in spare values of `Head::Con`'s vector, which leaves 16 bytes for each other variant. `Global` and `Hole` use
// all 16; one byte more makes `Head` 32 bytes and each node 8 larger.
const _: () = assert!(std::mem::size_of::<Head>() == 24);

/// Which of a sort's derived definitions a [`Head::Derived`] names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Derived {
    NoConfusion,
    NoConfusionFn,
    Diag,
    /// `Y.Below`, the course-of-values memo type
    BelowTy,
    /// `Y.below`
    Below,
    /// `Y.rec_below` — recursion through the memo (GMM's `rec`; named apart from a primitive
    /// eliminator's usual `rec`)
    RecBelow,
    /// `Y.set_by_fields`
    IsSet,
    /// `Y.discrete_by_fields`
    Discrete,
    /// `ap_c` for the constructor this global is
    Ap(GlobalId),
    /// `tail_c_d`: constructor `c`'s field tail after its dependent position `d`, moved into the
    /// scrutinee side's types (§6.7)
    Tail(GlobalId, u32),
}

impl Derived {
    /// Whether it has one more level parameter than its data type.
    pub(crate) fn has_a_level_more(self) -> bool {
        use Derived::*;
        match self {
            NoConfusion | NoConfusionFn | Diag | BelowTy | Below | RecBelow => true,
            IsSet | Discrete | Ap(_) | Tail(..) => false,
