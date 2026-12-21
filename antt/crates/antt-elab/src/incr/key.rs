// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The KEY of a scoped declaration group (crate::incr): SHA-256 over a canonical serialization,
//! free of absolute positions, of the group as the scope checker resolved it — so that it
//! changes with anything that decides how the group elaborates short of OTHER declarations'
//! content (which the group's READS pin), and with
//! nothing outside the group: comments, blank lines and edits between OTHER declarations. The
//! group's own text, first token to last, IS in the key (so that a record's report reproduces at
//! exact relative positions): a comment or re-indentation inside a declaration re-elaborates
//! that declaration alone. The text of each enclosing block's telescope is in the key too, since elaboration reads text that the tree does not hold (`?0 x` is read as a blank, `_ x` is refused, and the two have one tree).
//!
//! What goes in: the build id and options (by the caller, [`GroupKey::begin`]); every node of the
//! group's resolved syntax with binder NAMES by text (they are printing hints of the items and
//! the report), literals and numerals, references to globals by their STABLE name (what the
//! caller's `name_of` returns — the kernel name; ids are per-run), constructor candidate sets by
//! stable names IN THE ORDER GIVEN (`search` tries them so, and a refusal names the first; the session has put them into
//! one order by then, `Elaborating::shared_names_in_one_order`), siblings and `where` functions by the text of their declaring token and by which of the
//! group's declared names that token is, the
//! group's level parameters by name, its enclosing `module _` blocks by NUMBER and telescope,
//! its `private` flag and declared fixities, the names that `open` lines above it bring. What stays out: spans and token indices (every
//! `Span`/`TokIx` is either dropped or replaced by the token's text; but see "What a host built" below), the arena's node numbering
//! (children are hashed in place in a fixed order, so the hash is of the TREE).
//!
//! The walk, and [`rhash`], take each struct apart with every field named and no `..`, so that a
//! field added later stops the build (for `rhash`: in `incr/row.rs`) until someone says whether it goes in. That makes them
//! decide; it does not decide for them. A field that is only a PLACE stays out, like every span.
//! Within the group's own text that text fixes a place, counted from where the group begins, and a
//! record counts its places from there. Outside it (an enclosing block's header) a place reaches no
//! record: `incr::reuse::make_record` refuses a report with a position outside the group's text.
//! What a host built. A host places each node as it likes: at a range of its text, or, if the node stands in no text, at a ticket
//! (`crate::names::NameTable::place`). Neither the tree nor the text fixes which node stands where. So under a table that a host made, or
//! that has given out a ticket, and in a group for which a plug-in has built nodes, the places of the group's own nodes and names go into the key, in the order of the walk, each counted from
//! where the group begins ([`Extent`]), and those of each enclosing telescope, counted from where that begins. A projection's label counts where it stands among these.
//! Not reached: `Ast` and `Table`, which this file cannot take apart, some of their fields being
//! private; and the kernel's `Def`, `DataDecl` and `RecordDecl`, of which [`rhash`] reads a hash, names
//! and a count. Whoever adds a table beside `Table::derived` and `Table::fields` must come to
//! [`rhash`] unprompted.
//!
//! The same walk yields the globals the group REFERS to (for its scope-level reads). It loops
//! down application spines and projection chains, runs of restrictions and chains of a
//! left-associative operator, each of which the front end builds by a loop, and recurses
//! elsewhere: as deep as the group nests (the type of a group `(x y : A)` once), checking the caller's stack budget at each level. A group that it cannot follow to the
//! end has no key ([`NoKey::TooDeep`]).

use crate::ast::*;
use crate::scope::{Clause, ClauseLhs, ConDecl, DataDecl, RecordDecl, Scoped, ScopedKind, Toks};
use crate::token::{Rw, TokIx, TokKind};

use antt_text::hash::{Digest, Sha256};

/// What a finished key walk yields: the key, if it was hashed, the globals referred to, and the group's extent.
pub type KeyParts = (Option<Digest>, Vec<GlobalId>, Extent);

/// Holds what a walk with no hash gave of `group` to what the walk that hashes gives. Every test that checks with no record pack comes here.
#[cfg(test)]
pub(crate) fn is_as_hashed(
    walked: &Result<KeyParts, NoKey>,
    tk: Toks<'_>,
    group: &Scoped,
    budget: antt_terms::StackBudget,
) {
    let hashed = GroupKey::begin(tk, &|_| "".into(), &[], budget).finish_checked(group);
    if let (Ok((_, cited, extent)), Ok((_, all, whole))) = (walked, &hashed) {
        let its = (cited, extent.bytes, &extent.unfolds);
        assert_eq!(its, (all, whole.bytes, &whole.unfolds));
    }
}

/// How far a group reaches: in the source (first token start, last token end); and, for a group that a host built, which of its table's
/// tickets something of the group stands at, in rising order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Extent {
    pub bytes: (u32, u32),
    pub tickets: Vec<u32>,
    /// what its `unfolding` lines and `unfold … in` forms name
    pub unfolds: Vec<GlobalId>,
}

impl Extent {
    /// Where the group begins: what its places are kept relative to.
    pub fn origin(&self) -> crate::span::Origin {
        crate::span::Origin {
            byte: self.bytes.0,
            ticket: self.tickets.first().copied().unwrap_or(0),
        }
    }

    /// Whether `at` lies in the group: in its own text, or among its tickets. The key covers both, so such a place is a place of the same
    /// thing wherever the group stands at a later install.
    pub fn holds(&self, at: crate::span::Span) -> bool {
        match at.placed() {
            crate::span::Placed::Ticket(k) => self.tickets.binary_search(&k).is_ok(),
            _ => self.bytes.0 <= at.start && at.end <= self.bytes.1,
        }
    }
}

/// Why a group has no key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoKey {
    /// a use of this binder, in the node at this span, has no binder in force
    Unbound(BinderId, crate::span::Span),
    /// the node at this span uses a binder that is a written `_`, which takes a slot and which nothing can mention
    UsesABlank(crate::span::Span),
    /// the node at this span uses the variable of a `let` that lists a module's arguments as a term, or another variable for those
    NoListOfArguments(crate::span::Span),
    /// the name at this span (for a generated name: anchored there) is bound while a binder of the
    /// same id is in force
    BoundUnderItself(crate::span::Span),
    /// from the node at this span on, the group nests too deep for the walk's stack budget
    TooDeep(crate::span::Span),
}

/// The binders in force, as a stack that also knows where each stands, so that a use finds its
/// binder without a walk down the stack: under a nest as deep as its text is long, that walk at each
/// use made the key's cost quadratic in the depth.
#[derive(Default)]
struct Binders {
    /// outermost first; beside each, the place further down at which the same binder stands too
    stack: Vec<(BinderId, Option<u32>)>,
    /// each binder's topmost place
    place: crate::hash::Map<BinderId, u32>,
}

impl Binders {
    /// How many binders are in force.
    fn len(&self) -> usize {
        self.stack.len()
    }
    fn is_empty(&self) -> bool {
        self.stack.is_empty()
    }
    /// How many binders in force stand above `b`'s topmost place in force; `None` if it has none.
    fn distance(&self, b: BinderId) -> Option<u32> {
        // (a key is what a cache hit goes by: every build with debug assertions, the test suite's
        // among them, also walks down the stack and compares)
        debug_assert_eq!(self.found(b), self.walked(b));
        self.found(b)
    }
    /// The binders in force, outermost first.
    fn in_force_now(&self) -> impl Iterator<Item = BinderId> + '_ {
        self.stack.iter().map(|(b, _)| *b)
    }
    /// [`Binders::distance`] by a walk down the stack.
    fn walked(&self, b: BinderId) -> Option<u32> {
        (self.stack.iter().rev().position(|it| it.0 == b)).map(|d| d as u32)
    }
    fn in_force(&self, b: BinderId) -> bool {
        self.found(b).is_some()
    }
    fn found(&self, b: BinderId) -> Option<u32> {
        (self.place.get(&b)).map(|p| self.stack.len() as u32 - 1 - p)
    }
    fn push(&mut self, b: BinderId) {
        let below = self.place.insert(b, self.stack.len() as u32);
        self.stack.push((b, below));
    }
    fn pop(&mut self) {
        match self.stack.pop() {
            Some((b, Some(below))) => drop(self.place.insert(b, below)),
            Some((b, None)) => drop(self.place.remove(&b)),
            None => {}
        }
    }
    /// The topmost binders go until `len` are in force.
    fn truncate(&mut self, len: usize) {
        while self.len() > len {
            self.pop();
        }
    }
    fn clear(&mut self) {
        *self = Binders::default();
    }
}

/// Runs of one place, each with its length.
type Places = Vec<(crate::span::Span, u32)>;

/// A group key under construction.
pub struct GroupKey<'a, 't> {
    /// the serialization so far, hashed once at `finish` (one pass over a buffer rather than a
    /// SHA-256 update per tag and token)
    buf: Vec<u8>,
    tk: Toks<'t>,
    name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
    /// every global the group refers to, in first-met order, deduplicated
    pub referenced: Vec<GlobalId>,
    /// the byte extent of the group's OWN tokens met so far (min start, max end); not widened
    /// by the enclosing context (level parameters, module-block telescopes)
    lo: u32,
    hi: u32,
    /// Where a host places what the group holds ([`Self::placed_by_a_host`]): the places of the group's own nodes and names, in the order of the walk, each run of one place
    /// with its length. Hashed at `finish`, each counted from where the group begins ([`Extent::origin`]). Which node stands where is then
    /// part of the key, since a record's report names places. Where in the text the group stands is not, nor with which number its
    /// tickets begin. How far they lie from one another is: a host that asks for other tickets between a group's own in one run, and
    /// not in the next, misses the record.
    places: Places,
    in_context: bool,
    /// the walk stands in an enclosing block's telescope: `lo`, `hi` and `places` are the telescope's ([`Self::telescope`])
    in_a_telescope: bool,
    /// the extents and places of those telescopes, hashed at `finish` as the group's own are
    telescopes: Vec<((u32, u32), Places)>,
    /// spans of projection-name tokens, which may lie OUTSIDE the group (a use of an `open`ed
    /// name is a projection named by the `open` statement's token): hashed by text, but at
    /// `finish` they widen only the extent's end, and only if they do not begin before it — so a
    /// group's text never reaches back to an `open` line above it
    proj_spans: Vec<crate::span::Span>,
    /// [`Extent::unfolds`]
    unfolds: Vec<GlobalId>,
    referenced_set: crate::hash::Set<GlobalId>,
    /// which of the group's declared names each declaring token is, the first if it declares several
    /// ([`Scoped::members`])
    members: crate::hash::Map<TokIx, u32>,
    /// the ids of the binders in force where the walk stands, outermost first: the enclosing module
    /// blocks' parameters, then (for a where-function) its enclosing clauses' pattern variables, then
    /// every binder passed inside the group. A use's distance from the top of this stack to its
    /// binder is what is hashed for it ([`Self::local`]): the number its de Bruijn index was when a
    /// use carried one
    stack: Binders,
    /// the node the walk stands at (the one that holds the use of a local being hashed)
    at: crate::span::Span,
    /// the ids whose latest binder, of those that the walk has come to, is a written `_` ([`NoKey::UsesABlank`]). A pop leaves them: a use outside the binder's scope is a
    /// fault either way
    blanks: crate::hash::Set<BinderId>,
    /// the same of those that list a module's arguments ([`NoKey::NoListOfArguments`])
    lists: crate::hash::Set<BinderId>,
    /// the first scoping fault met (a use whose binder is not in force or is a written `_`, or a name bound in its own
    /// binder's scope): a group with one has no key ([`Self::finish_checked`]) and is refused where groups are checked
    /// ([`Self::scoping_fault_and_binders`])
    fault: Option<NoKey>,
    /// the stack that the walk may use: it recurses as deep as the group nests, outside any task,
    /// so that nothing would catch an unwinding
    budget: antt_terms::StackBudget,
    /// the node at which the walk ran out of stack, if it did: it has gone no further down since,
    /// and the group has no key ([`Self::finish_checked`])
    too_deep: Option<crate::span::Span>,
    /// the walk hashes nothing: nothing is written, no global is named and no place is noted
    checking: bool,
    /// though `checking`, the walk notes the globals that the group refers to ([`Self::unhashed`])
    cites: bool,
    /// the walk notes every binder that it comes to ([`Self::scoping_fault_and_binders`])
    every_binder: Option<Vec<(TokIx, bool)>>,
    /// in that walk: of each binder so far, whether it binds an instance
    of_an_instance: crate::hash::Map<BinderId, bool>,
    /// in that walk: the first name that binds an instance at one binder and none at another
    both_ways: Option<crate::span::Span>,
    /// The walk writes a LIKENESS and no key ([`Self::likeness`]): what two readings of one tree share, whoever made their names. Left out: how a name came to
    /// be (written, given, generated), a binder's name where nothing finds the binder by it, the text of a name that the group declares,
    /// a `module _` block's number, the name that an `open` line is reported under, the `.` and the `?` that antt's own tokens of a projection and of a
    /// named hole hold, the order of the constructors that share a name, how the record type with no field is said ([`Self::ty`], [`Self::has_no_field`]). Put in: at a tactic's call, which variables a nearer one of their spelling hides; at a hole, which `let`s ([`Self::hidden_from_its_reach`]).
    likeness: bool,
    /// in a likeness: the token of each binder that the walk has come to
    spelled: crate::hash::Map<BinderId, TokIx>,
    /// in a likeness: those of them that a `let` binds
    defined: crate::hash::Set<BinderId>,
    /// the binders that come into force now are a `let`'s
    of_a_let: bool,
    /// the [`crate::ast::Guest`] that the walk stands in: its arena and its first node
    guest: Option<(u32, u32)>,
    /// a plug-in has made nodes of the arena that the walk stands in
    by_a_plugin: bool,
    /// [`Ast::marks`] of that arena
    marks: Vec<u8>,
    /// of each node that has a mark: how much had been written when the walk came to it, and the marks
    marked: Vec<(usize, u8)>,
    /// (tests) every use of a local the walk has passed: the node that holds it, its binder, and
    /// the distance hashed for it
    #[cfg(test)]
    uses: Vec<(crate::span::Span, BinderId, u32)>,
}

// ---- the byte encoding: a tag byte per construct, lengths before sequences, strings
// length-prefixed; nothing clever, only injective ----
impl<'a, 't> GroupKey<'a, 't> {
    /// Start a key: `context` is whatever outside the group decides its elaboration — the kernel
    /// build id, the options (`allow_holes`, natives, whether hover types are recorded),
    /// the resource limits in force, the module name —
    /// already serialized by the caller. `budget` is the calling thread's.
    pub fn begin(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        context: &[u8],
        budget: antt_terms::StackBudget,
    ) -> Self {
        let mut k = GroupKey::checking(tk, name_of, budget);
        k.checking = false;
        k.buf.reserve(4096);
        k.buf.extend_from_slice(b"antt group key 2\0");
        k.str_bytes(context);
        k
    }

    /// As [`Self::begin`], for a group that no record is looked up or made for: [`Self::finish_checked`] gives no key and no tickets, and the rest as after `begin`.
    pub(crate) fn unhashed(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        budget: antt_terms::StackBudget,
    ) -> Self {
        let mut k = GroupKey::checking(tk, name_of, budget);
        k.cites = true;
        k
    }

    fn checking(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        budget: antt_terms::StackBudget,
    ) -> Self {
        budget.check_thread();
        GroupKey {
            buf: Vec::new(),
            tk,
            name_of,
            referenced: Vec::new(),
            referenced_set: crate::hash::Set::default(),
            members: crate::hash::Map::default(),
            lo: u32::MAX,
            hi: 0,
            places: Vec::new(),
            in_context: false,
            in_a_telescope: false,
            telescopes: Vec::new(),
            proj_spans: Vec::new(),
            unfolds: Vec::new(),
            stack: Binders::default(),
            at: crate::span::Span { start: 0, end: 0 },
            blanks: Default::default(),
            lists: Default::default(),
            fault: None,
            budget,
            too_deep: None,
            checking: true,
            cites: false,
            every_binder: None,
            of_an_instance: Default::default(),
            both_ways: None,
            likeness: false,
            spelled: Default::default(),
            defined: Default::default(),
            of_a_let: false,
            guest: None,
            by_a_plugin: false,
            marks: Vec::new(),
            marked: Vec::new(),
            #[cfg(test)]
            uses: Vec::new(),
        }
    }

    /// The first scoping fault of `group` and the groups nested in it: a use of a local variable
    /// whose binder is not in force or is a written `_`, with the span of the node that holds it, or a name bound inside
    /// its own binder's scope; or, in place of these, that the group nests too deep for
    /// `budget`. `None` if none. The session calls this on every group of a checked file or an
    /// entry before it admits it (`session/entry.rs` `check_group`), and on every group of a module
    /// that imports syntax, but not on another module elaborated as an import: there
    /// [`Self::finish_checked`] gives such a group no key.
    ///
    /// With it: the token of every binder of `group` and of the groups nested in it, at any depth, in the order in which the walk comes to them, each with whether it is a
    /// parameter of a `module _` block around the group. (Where the group nests too deep: of those that the walk came to.) And the place of a name that binds an instance at one binder and
    /// none at another, if there is one. And what [`Self::unhashed`] gives, which is of use only if there is no fault.
    #[allow(clippy::type_complexity)]
    pub(crate) fn scoping_fault_and_binders(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        group: &Scoped,
        budget: antt_terms::StackBudget,
    ) -> (
        Option<NoKey>,
        Vec<(TokIx, bool)>,
        Option<crate::span::Span>,
        KeyParts,
    ) {
        let mut k = GroupKey::unhashed(tk, name_of, budget);
        k.every_binder = Some(Vec::new());
        k.scoped(group);
        let (binders, both_ways) = (k.every_binder.take().unwrap_or_default(), k.both_ways);
        let (parts, fault) = k.has_walked();
        (fault, binders, both_ways, parts)
    }

    /// (tests) The fault alone.
    #[cfg(test)]
    pub(crate) fn scoping_fault(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        group: &Scoped,
        budget: antt_terms::StackBudget,
    ) -> Option<NoKey> {
        Self::scoping_fault_and_binders(tk, name_of, group, budget).0
    }

    fn no_key(&self) -> Option<NoKey> {
        self.too_deep.map(NoKey::TooDeep).or(self.fault)
    }

    /// Called on entry to each recursive function of the walk: whether it has run out of stack,
    /// here or earlier.
    fn gives_out(&mut self) -> bool {
        if self.too_deep.is_none() && self.budget.exhausted() {
            self.too_deep = Some(self.at);
        }
        self.too_deep.is_some()
    }

    /// (tests) For every use of a local variable in `group` and the groups nested in it, the span
    /// of the node that holds the use and its de Bruijn index as this walk counts it: what the
    /// scope checker's tests print a local by, now that a use holds no index.
    #[cfg(test)]
    pub(crate) fn indices(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        group: &Scoped,
    ) -> Vec<(crate::span::Span, BinderId, u32)> {
        let mut k = GroupKey::begin(tk, name_of, b"", antt_terms::StackBudget::UNLIMITED);
        k.scoped(group);
        k.uses
    }

    /// What a key is the hash of, less the group's own text: the tree, with no place in it. By it a test holds two readings to one tree.
    #[cfg(test)]
    pub(crate) fn tree(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        group: &Scoped,
    ) -> Vec<u8> {
        let mut k = GroupKey::begin(tk, name_of, b"", antt_terms::StackBudget::UNLIMITED);
        for (t, place) in group.members().into_iter().zip(0..) {
            k.members.entry(t).or_insert(place);
        }
        k.scoped(group);
        k.buf
    }

    /// What `group` has in common with any other reading of the same tree, in which the same items have the same names by `name_of`: the tree as a key's walk
    /// writes it, with no place in it, less what hangs on who made its names (the field `likeness` says what). (The tests' `tree`, but for that.)
    /// With it: the items that the tree cites, each once, in order of their ids. `None`: the walk met a scoping fault, or ran out of stack.
    pub(crate) fn likeness(
        tk: Toks<'t>,
        name_of: &'a dyn Fn(GlobalId) -> std::sync::Arc<str>,
        group: &Scoped,
        budget: antt_terms::StackBudget,
    ) -> Option<(Vec<u8>, Vec<GlobalId>)> {
        let mut k = GroupKey::begin(tk, name_of, b"", budget);
        k.likeness = true;
        for (t, place) in group.members().into_iter().zip(0..) {
            k.members.entry(t).or_insert(place);
        }
        k.scoped(group);
        k.referenced.sort();
        k.no_key().is_none().then_some((k.buf, k.referenced))
    }

    /// The key, or why the group has none: the number hashed for a use of a local with no binder in
    /// force would be made up, a use of a written `_` and a name bound in its own binder's scope are faults too, for which a group is refused, and a walk that
    /// ran out of stack has not seen the whole group. A key is taken outside any declaration's task,
    /// which is what confines a panic, and not every group keyed was checked first (an imported
    /// module's is not), so this does not panic on any of these faults.
    pub fn finish_checked(self, group: &Scoped) -> Result<KeyParts, NoKey> {
        let (parts, none) = self.finish_inner(group);
        match none {
            None => Ok(parts),
            Some(why) => Err(why),
        }
    }

    /// [`Self::finish_checked`] for a group known to be well scoped (tests): panics otherwise.
    #[cfg(test)]
    pub fn finish(self, group: &Scoped) -> KeyParts {
        self.finish_checked(group).unwrap_or_else(|why| match why {
            NoKey::Unbound(id, at) => panic!(
                "a use of the binder {id} has no binder in force (in the node at bytes {}..{})",
                at.start, at.end
            ),
            NoKey::UsesABlank(at) => panic!(
                "a written `_` is used as a variable (in the node at bytes {}..{})",
                at.start, at.end
            ),
            NoKey::NoListOfArguments(at) => panic!("a list of arguments is misused at {at:?}"),
            NoKey::BoundUnderItself(name) => panic!(
                "the name at bytes {}..{} is bound under itself",
                name.start, name.end
            ),
            NoKey::TooDeep(_) => panic!("the group nests deeper than the stack can follow"),
        })
    }

    fn finish_inner(mut self, group: &Scoped) -> (KeyParts, Option<NoKey>) {
        let members = (!self.checking).then(|| group.members());
        for (t, place) in members.into_iter().flatten().zip(0..) {
            self.members.entry(t).or_insert(place);
        }
        self.scoped(group);
        self.has_walked()
    }

    fn has_walked(mut self) -> (KeyParts, Option<NoKey>) {
        // and the group's own TEXT, first token to last: a record reproduces its report at byte
        // positions relative to the group's start, so what lies between its tokens — comments,
        // layout — must be as recorded; what lies between GROUPS stays out of every key
        let (lo, mut hi) = if self.lo <= self.hi {
            (self.lo, self.hi)
        } else {
            (0, 0)
        };
        // a projection name written inside the group (`r.f`, possibly its last token) counts
        // to the extent; one that names an `open`ed item stands in the `open` above and does not
        // (nor does one at a ticket: whether it is the group's own cannot be told)
        let labels = std::mem::take(&mut self.proj_spans);
        for sp in &labels {
            if sp.placed() == crate::span::Placed::Written && sp.start >= lo {
                hi = hi.max(sp.end);
            }
        }
        let runs = std::mem::take(&mut self.places);
        let mut extent = self.text_and_places((lo, hi), &runs);
        if !runs.is_empty() && !labels.is_empty() {
            self.tag(0xFC);
            for at in labels {
                self.relative(
                    extent
                        .holds(at)
                        .then(|| at.relative_to(extent.origin()))
                        .flatten(),
                );
            }
        }
        extent.unfolds = std::mem::take(&mut self.unfolds);
        for (bytes, runs) in std::mem::take(&mut self.telescopes) {
            self.text_and_places(bytes, &runs);
        }
        let minted = self.tk.tokens().minted;
        if minted || !self.marked.is_empty() {
            self.tag(0xFD);
            self.bool(minted);
            self.len(self.marked.len());
        }
        for (at, marks) in std::mem::take(&mut self.marked) {
            self.len(at);
            self.tag(marks);
        }
        let none = self.no_key();
        let key = (!self.checking).then(|| Sha256::digest(&self.buf));
        ((key, self.referenced, extent), none)
    }

    /// Writes the text from `lo` to `hi`, and the places `runs`, each counted from where that text or its tickets begin.
    fn text_and_places(
        &mut self,
        (lo, hi): (u32, u32),
        runs: &[(crate::span::Span, u32)],
    ) -> Extent {
        if !self.checking {
            self.tag(0xFF);
            self.str(&self.tk.src()[lo as usize..hi as usize]);
        }
        let mut tickets: Vec<u32> = (runs.iter())
            .filter_map(|(at, _)| match at.placed() {
                crate::span::Placed::Ticket(k) => Some(k),
                _ => None,
            })
            .collect();
        tickets.sort_unstable();
        tickets.dedup();
        let extent = Extent {
            bytes: (lo, hi),
            tickets,
            unfolds: Vec::new(),
        };
        if !runs.is_empty() {
            self.tag(0xFE);
            self.len(runs.len());
            for (at, times) in runs {
                // (each but "nowhere" was taken into the extent as it was noted)
                let nowhere = at.placed() == crate::span::Placed::Nowhere;
                let origin = extent.origin();
                self.relative((!nowhere).then(|| at.relative_to(origin).expect("in the group")));
                self.u32(*times);
            }
        }
        extent
    }

    fn relative(&mut self, at: Option<crate::span::Relative>) {
        match at {
            Some(crate::span::Relative::Bytes(from, to)) => {
                self.tag(0);
                self.u32(from);
                self.u32(to);
            }
            Some(crate::span::Relative::Ticket(k)) => {
                self.tag(1);
                self.u32(k);
            }
            None => self.tag(2),
        }
    }

    /// Whether a host or a plug-in has placed nodes of the group: the table is one that a host made, or has given out a ticket, or a plug-in has built here. They place
    /// what they build as they like, at tickets or at ranges of the text. Where antt alone has read the text, the tree and the text fix every place.
    fn placed_by_a_host(&self) -> bool {
        let tokens = self.tk.tokens();
        tokens.minted || !tokens.handles.is_empty() || self.by_a_plugin
    }

    /// A place that the walk leaves out of a text's key, since the group's own text fixes it. ("Nowhere", which a host may give where it has
    /// nothing to say, is noted and does not count as text of the group: it would stretch that text back to the file's first byte,
    /// and every edit above would miss the record.)
    fn place(&mut self, at: crate::span::Span) {
        match (self.placed_by_a_host(), at.placed()) {
            (false, _) => {}
            (true, crate::span::Placed::Nowhere) => self.note(at),
            (true, _) => self.span(at),
        }
    }

    /// Whether the walk stands at a block's level parameter or a fixity line: a name there is hashed, but no extent takes its span.
    fn is_outside(&self) -> bool {
        self.in_context && !self.in_a_telescope
    }

    /// Where a host places what the group holds, `at` is the next place of the group, or of the telescope that the walk stands in.
    fn note(&mut self, at: crate::span::Span) {
        if self.is_outside() || self.checking || !self.placed_by_a_host() {
            return;
        }
        match self.places.last_mut() {
            Some((last, times)) if *last == at => *times = times.saturating_add(1),
            _ => self.places.push((at, 1)),
        }
    }

    // (while a group is only checked, `checking`, nothing is written)
    fn tag(&mut self, t: u8) {
        if !self.checking {
            self.buf.push(t);
        }
    }
    fn u32(&mut self, n: u32) {
        if !self.checking {
            self.buf.extend_from_slice(&n.to_le_bytes());
        }
    }
    fn u64(&mut self, n: u64) {
        if !self.checking {
            self.buf.extend_from_slice(&n.to_le_bytes());
        }
    }
    fn bool(&mut self, b: bool) {
        if !self.checking {
            self.buf.push(b as u8);
        }
    }
    fn len(&mut self, n: usize) {
        self.u64(n as u64);
    }
    fn str(&mut self, s: &str) {
        self.str_bytes(s.as_bytes());
    }
    fn str_bytes(&mut self, s: &[u8]) {
        if !self.checking {
            self.len(s.len());
            self.buf.extend_from_slice(s);
        }
    }
    /// a token by its TEXT (a name, a numeral): never by its index; its span widens the extent
    /// ([`Self::span`]). For a name that stands in no text, a mark
    /// (generated, or given) and its maker (`by`) are hashed before its text: a report shows a
    /// generated binder otherwise than a written one of the same spelling. (Nothing recorded is
    /// known to show a GIVEN name otherwise than a written one. It is marked all the same: the mark
    /// costs nothing, and the group's text does not hold the name.) Its anchor widens the extent as a
    /// written name's place does.
    fn tok(&mut self, t: TokIx) {
        self.span(self.tk.span(t));
        if self.checking {
            return;
        }
        // (the mark stands where a written name's length does: no text is this long)
        match self.tk.origin(t) {
            _ if self.likeness => {}
            crate::names::Origin::Written(_) => {}
            crate::names::Origin::Generated { by, .. } => {
                self.u64(u64::MAX);
                self.str(by);
            }
            crate::names::Origin::Given { by, .. } => {
                self.u64(u64::MAX - 1);
                self.str(by);
            }
        }
        // (a binder that antt inserted, as for a field that a pattern passes over, shadows nothing, where a written one of that name does)
        if !self.likeness && self.tk.binder_id(t).is_inserted() {
            self.u64(u64::MAX - 2);
        }
        let s = self.tk.text(t);
        self.str(s);
    }

    /// one of the group's declared names, where it is declared and where it is mentioned
    /// (`Head::Sibling`, `Head::Where`, `PatHead::Sibling`): the declaring token by its text, and which of
    /// the group's declared names that token is, the first if it declares several. Two declared
    /// names can share a text (`go` under two clauses), and the elaborator goes by the token
    fn member(&mut self, t: TokIx) {
        self.hint(t);
        self.u32(self.members.get(&t).copied().unwrap_or(u32::MAX));
    }

    /// In a likeness, at a call of a tactic and at a hole: which of the binders in force a nearer one of its spelling hides, each by how far out it is bound. A tactic reaches what
    /// whoever made the call could cite where it stands (`Cx::writable_or_generated_in`). So does whoever fills a hole, and a blank in a `let` that they can use waits for the hole
    /// (spec §5.7): no verdict hangs on anything else in their reach, so at a hole only the binders that a `let` binds are noted (`only_lets`). Binders' names are in no likeness otherwise. A print that has to
    /// respell one of two alike brings the hidden one into reach. A binder with a generated name is cited by no spelling: nothing hides it, and it hides nothing.
    /// So a print that spells it like another binder in force, and so hides one of the two, has another likeness; at a hole, if the hidden one is a `let`'s.
    fn hidden_from_its_reach(&mut self, only_lets: bool) {
        let (tk, in_force) = (
            self.tk,
            self.stack.in_force_now().collect::<Vec<BinderId>>(),
        );
        // the spellings of the nearer binders that a text can name
        let mut nameable: crate::hash::TextSet<&str> = crate::hash::TextSet::default();
        let mut hidden = Vec::new();
        for (k, b) in in_force.iter().enumerate().rev() {
            let Some(text) = self.spelled.get(b).map(|t| tk.text(*t)) else {
                continue;
            };
            if text == "_" || !b.nameable() {
                continue;
            }
            if nameable.contains(text) && (!only_lets || self.defined.contains(b)) {
                hidden.push(k as u32);
            }
            nameable.insert(text);
        }
        self.len(hidden.len());
        hidden.into_iter().rev().for_each(|k| self.u32(k));
    }

    /// a name by which the walk finds nothing: a binder's, or one that the group declares, which is found by its number here (whoever compares two likenesses
    /// holds the declared names' texts beside them). As [`Self::tok`]; no part of a likeness
    fn hint(&mut self, t: TokIx) {
        if !self.likeness {
            self.tok(t);
        }
    }

    /// a projection-name token by its text; its span is set aside (`proj_spans`) rather than
    /// widening the extent now
    fn proj_tok(&mut self, t: TokIx) {
        if !self.in_context {
            self.proj_spans.push(self.tk.span(t));
        }
        let s = self.tk.text(t);
        // (antt's own token of a projection holds the dot, a host's does not)
        self.str(match self.likeness {
            true => s.trim_start_matches('.'),
            false => s,
        });
    }

    /// a span inside the group (a clause's, a pattern's) or a telescope: widens that one's extent,
    /// and hashes nothing
    fn span(&mut self, sp: crate::span::Span) {
        if self.is_outside() {
            return;
        }
        let nowhere = self.in_a_telescope && sp.placed() == crate::span::Placed::Nowhere;
        if !nowhere && !matches!(sp.placed(), crate::span::Placed::Ticket(_)) {
            self.lo = self.lo.min(sp.start);
            self.hi = self.hi.max(sp.end);
        }
        self.note(sp);
    }
    fn opt_tok(&mut self, t: Option<TokIx>) {
        match t {
            Some(t) => {
                self.tag(1);
                self.tok(t);
            }
            None => self.tag(0),
        }
    }
    /// The binder whose name is token `t` comes into force.
    fn push(&mut self, t: TokIx) {
        self.push_as(t, false);
    }
    /// The same; `instance`: `⦃ ⦄` or `let instance` binds it.
    fn push_as(&mut self, t: TokIx, instance: bool) {
        let name = self.tk.span(t);
        let id = self.tk.binder_id(t);
        if self.stack.in_force(id) {
            self.fault.get_or_insert(NoKey::BoundUnderItself(name));
        }
        if let Some(all) = &mut self.every_binder {
            all.push((t, self.in_context));
            if self.of_an_instance.insert(id, instance) == Some(!instance) {
                self.both_ways.get_or_insert(name);
            }
        }
        if self.likeness {
            self.spelled.insert(id, t);
            // (a host may give one id to two binders, of which one is in force at a time)
            match self.of_a_let {
                true => _ = self.defined.insert(id),
                false => _ = self.defined.remove(&id),
            }
        }
        match self.tk.tokens().kind(t) == TokKind::Rw(Rw::Underscore) {
            true => _ = self.blanks.insert(id),
            // (an id is a place's first byte, and a host may name a binder where another of its binders is a `_`. Only one of an id is in force at a time)
            false if !self.blanks.is_empty() => _ = self.blanks.remove(&id),
            false => {}
        }
        if !self.lists.is_empty() {
            self.lists.remove(&id);
        }
        self.stack.push(id);
    }
    fn push_tuple_pats(&mut self, ps: &[TuplePat]) {
        // (a loop, so that it never stops short as the rest of the walk does when the stack runs
        // low: callers rely on every binder being pushed)
        let mut todo: Vec<_> = ps.iter().rev().collect();
        while let Some(p) = todo.pop() {
            match p {
                TuplePat::Name(t) | TuplePat::Anon(t) => self.push(*t),
                TuplePat::Tuple(qs) | TuplePat::Record(_, qs) => todo.extend(qs.iter().rev()),
            }
        }
    }
    fn push_arg_pats(&mut self, ps: &[ArgPat]) {
        // A field `⦃x⦄` that the pattern passes over is bound where it would be written: `(k, false)` sorts before the written argument `k`.
        // The patterns come last first, for the stack below, each with whether `⦃ ⦄` binds it.
        fn to_bind<'p>(tk: Toks<'_>, ps: &'p [ArgPat]) -> impl Iterator<Item = (&'p Pat, bool)> {
            let mut all: Vec<_> = ps.iter().enumerate().collect();
            all.sort_by_key(|(k, p)| match p {
                ArgPat::Named(x, _) => {
                    (tk.tokens().written_before(x.tok)).map_or((*k, true), |k| (k, false))
                }
                ArgPat::Explicit(_) => (*k, true),
            });
            let in_brackets = |p: &ArgPat| matches!(p, ArgPat::Named(x, _) if x.instance);
            (all.into_iter().rev()).map(move |(_, p)| (p.pattern(), in_brackets(p)))
        }
        let mut todo: Vec<_> = to_bind(self.tk, ps).collect();
        while let Some((p, instance)) = todo.pop() {
            match p {
                Pat::Var(t) => self.push_as(*t, instance),
                Pat::Anon(t) => self.push(*t),
                Pat::Hyp(y, h) => [y, h].into_iter().for_each(|t| self.push(*t)),
                Pat::Tuple(qs) | Pat::Record(.., qs) => {
                    todo.extend(qs.iter().rev().map(|q| (q, false)));
                }
                Pat::Con { pats, .. } => todo.extend(to_bind(self.tk, pats)),
            }
        }
    }
    /// A use of a local variable: returns what is hashed for it, its distance in binders from the
    /// top of the stack to its binder (what was its de Bruijn index when a use carried one: the
    /// keys are the same keys, `tests/entry.rs` `the_keys_of_a_fixed_text_are_what_they_were`). A
    /// binder's id is a byte offset, or a number in the front end's table, and must not reach a key.
    /// A use whose binder is not in force is remembered ([`Self::finish_checked`] then gives no key)
    /// and counts as distance 0. A use of a written `_` is remembered too, whatever its distance. Every use of a variable comes here: a term's, an operator's head, a
    /// dimension's, a cofibration's.
    fn local(&mut self, id: BinderId) -> u32 {
        if !self.blanks.is_empty() && self.blanks.contains(&id) {
            self.fault.get_or_insert(NoKey::UsesABlank(self.at));
        }
        if !self.lists.is_empty() && self.lists.contains(&id) {
            self.fault.get_or_insert(NoKey::NoListOfArguments(self.at));
        }
        match self.stack.distance(id) {
            Some(distance) => {
                #[cfg(test)]
                self.uses.push((self.at, id, distance));
                distance
            }
            // (no key comes of this walk, `finish_checked` says so: the number is never hashed into a
            // key anyone uses)
            None => {
                self.fault.get_or_insert(NoKey::Unbound(id, self.at));
                0
            }
        }
    }
    fn global(&mut self, g: GlobalId) {
        if (self.cites || !self.checking) && self.referenced_set.insert(g) {
            self.referenced.push(g);
        }
        self.stable_name(g);
    }
    /// A global by its stable name, as [`Self::global`] writes it, that the group does not refer to.
    fn stable_name(&mut self, g: GlobalId) {
        if !self.checking {
            let n = (self.name_of)(g);
            self.str(&n);
        }
    }
    fn con_set(&mut self, cands: &[GlobalId]) {
        if self.checking && !self.cites {
            return;
        }
        // (for a key in the order given: this file's head says why)
        let mut cands = std::borrow::Cow::Borrowed(cands);
        if self.likeness {
            (cands.to_mut()).sort_by_cached_key(|g| (self.name_of)(*g));
        }
        self.len(cands.len());
        for g in cands.iter() {
            self.global(*g);
        }
    }

    // ---- the group ----
    fn scoped(&mut self, g: &Scoped) {
        if self.gives_out() {
            return;
        }
        // (where antt alone has read the text, the text fixes the marks)
        let by = std::mem::replace(&mut self.by_a_plugin, g.ast.plugins().next().is_some());
        let own = match self.placed_by_a_host() && !self.checking && !self.likeness {
            true => g.ast.marks(crate::trees::lower::MADE),
            false => Vec::new(),
        };
        let around = std::mem::replace(&mut self.marks, own);
        // (every field is named, here and in the rest of the walk: the module's head says why)
        let Scoped {
            ast,
            kind,
            private,
            sealing:
                crate::scope::Sealing {
                    opaque,
                    unfoldable,
                    unfolding,
                    axiom,
                    no_help,
                    pattern,
                    instance,
                    bundle,
                },
            levels,
            modules,
            fixities,
            opened,
        } = g;
        // (each gets a note)
        if !self.likeness {
            for at in ast.probes_dropped() {
                self.tag(0xAA);
                self.span(*at);
            }
        }
        if let Some((_, opened)) = ast.refused_for_a_form().filter(|_| !self.likeness) {
            self.tag(0xAB);
            self.len(opened.len());
            opened.iter().for_each(|g| self.stable_name(*g));
        }
        if *bundle {
            self.tag(0xAC);
        }
        if ast.derives_nothing() && !self.likeness {
            self.tag(0xAD);
        }
        self.tag(0xA0);
        // (one byte of flags: 1 private, 2 abstract, 4 an `unfolding` list follows, 8 `unfoldable`, 16 an axiom, 32 `pattern`, 64 no advice is wanted, which no text says, 128 `instance`)
        let marks = [
            *private,
            *opaque,
            !unfolding.is_empty(),
            *unfoldable,
            *axiom,
            *pattern,
            *no_help && !self.likeness,
            *instance,
        ];
        self.tag((0..8).map(|k| u8::from(marks[k]) << k).sum());
        if !unfolding.is_empty() {
            self.len(unfolding.len());
        }
        for (at, g) in unfolding {
            self.unfolds.push(*g);
            self.span(*at);
            self.global(*g);
        }
        // the enclosing CONTEXT — the module blocks' level parameters and telescopes — is hashed
        // but lies outside the group's own text: it must not widen the group's extent, or every
        // group in a `module _` block would carry all its earlier siblings in its key (one edit
        // re-keying everything below it). Each telescope's text goes in by an extent of its own.
        let module_levels: usize = modules.iter().map(|(_, _, n)| *n as usize).sum();
        self.len(levels.len());
        self.in_context = true;
        for l in &levels[..module_levels.min(levels.len())] {
            self.tok(*l);
        }
        self.in_context = false;
        for l in &levels[module_levels.min(levels.len())..] {
            self.tok(*l);
        }
        for (k, least) in ast.level_bounds() {
            self.tag(0xBC);
            self.u32(*k);
            self.level(least);
        }
        // (a look-up goes by whether an instance was admitted, also one that it does not try)
        for (at, instance, passes, hidden) in ast.instances_told() {
            self.tag(0xBA);
            self.u32(*at);
            self.bool(*hidden);
            self.global(*instance);
            self.passes(passes);
        }
        self.len(modules.len());
        self.in_context = true;
        // the enclosing module blocks' parameters come into force from nothing, outermost first. A
        // where-function lists no blocks (scope/decls.rs `where_function`) and stands under what it was
        // reached with, its enclosing clauses' binders over the blocks' parameters: that stack is
        // put back
        let enclosing = std::mem::take(&mut self.stack);
        for (crate::scope::ModuleId(id), binders, nlev) in modules {
            // the block's NUMBER is part of the key: rows record it and sibling application
            // compares it (elab/mod.rs ModulePrefix) — an inserted block above re-elaborates below
            if !self.likeness {
                self.u32(*id);
            }
            self.u32(*nlev);
            self.telescope(ast, binders);
        }
        if modules.is_empty() {
            self.stack = enclosing;
        } else {
            debug_assert!(
                enclosing.is_empty(),
                "a group that lists module blocks is reached from an empty stack"
            );
        }
        // (Of the binders that the walk came to in the blocks' telescopes, the parameters are those that are still in force. One inside a parameter's type binds nothing
        // for the group.)
        if let Some(all) = &mut self.every_binder {
            let (tk, stack) = (self.tk, &self.stack);
            all.retain(|(t, in_a_telescope)| !in_a_telescope || stack.in_force(tk.binder_id(*t)));
        }
        let outer = self.stack.len();
        // a fixity declaration names the group's operator but may stand on its own line far
        // above it: hashed, not part of the extent either
        self.len(fixities.len());
        for (t, f) in fixities {
            self.tok(*t);
            self.fixity(*f);
        }
        self.in_context = false;
        // The names that `open` lines above the group bring decide how its texts are printed. Nothing is
        // written for a group that stands under none. (No reference: whoever prints one of the names looks at the rows.)
        if !opened.is_empty() {
            self.tag(0xA8);
            self.len(opened.len());
        }
        opened.iter().for_each(|o| self.opened(o));
        match kind {
            ScopedKind::Function { name, ty, clauses } => {
                self.tag(0xA1);
                self.member(*name);
                self.ty(ast, *ty);
                self.len(clauses.len());
                for c in clauses {
                    self.clause(ast, c);
                }
            }
            ScopedKind::Data(d) => {
                self.tag(0xA2);
                self.data(ast, d);
            }
            ScopedKind::Record(r) => {
                self.tag(0xA3);
                self.record(ast, r);
            }
            ScopedKind::Mutual(members) => {
                self.tag(0xA4);
                self.len(members.len());
                // (each member brings the enclosing blocks' parameters into force itself)
                let here = std::mem::take(&mut self.stack);
                for m in members {
                    self.scoped(m);
                    self.stack.clear();
                }
                self.stack = here;
            }
            ScopedKind::Open {
                record,
                openee,
                names,
                defines,
            } => {
                self.tag(0xA5);
                match record {
                    Some(record) => self.global(*record),
                    None => self.tag(0xA9),
                }
                self.tm(ast, *openee);
                // (the value is held to have each field that the list names)
                self.len(names.len());
                for n in names {
                    self.len(n.under.len());
                    n.under.iter().chain([&n.field]).for_each(|f| self.tok(*f));
                    self.told_ahead(n.ahead);
                }
                // (The first name, under which the group is reported. The other names decide nothing of how the group elaborates: each use is a
                // projection in its own group.)
                if let Some(first) = names.first() {
                    self.hint(first.name);
                }
                // (a group that admits its value is another group than one that only checks it)
                if let Some(name) = defines {
                    self.tag(0xA7);
                    self.member(*name);
                }
            }
            ScopedKind::Ruleset { name, list } => {
                self.tag(0xA6);
                self.member(*name);
                self.tm(ast, *list);
            }
        }
        self.stack.truncate(outer);
        (self.marks, self.by_a_plugin) = (around, by);
    }

    /// An enclosing block's telescope. It has an extent of its own, which does not widen the group's.
    fn telescope(&mut self, ast: &Ast, binders: &[Binder]) {
        let own = (self.lo, self.hi, std::mem::take(&mut self.places));
        (self.lo, self.hi, self.in_a_telescope) = (u32::MAX, 0, true);
        self.binders(ast, binders);
        let bytes = Some((self.lo, self.hi)).filter(|(lo, hi)| lo <= hi);
        let places = std::mem::replace(&mut self.places, own.2);
        self.telescopes.push((bytes.unwrap_or_default(), places));
        (self.lo, self.hi, self.in_a_telescope) = (own.0, own.1, false);
    }

    /// [`crate::scope::OpenedName::ahead`]. A likeness leaves it out: a built tree has none, and must equal the reading of its print.
    fn told_ahead(&mut self, told: Option<crate::scope::RowOpened>) {
        let told = told.filter(|_| !self.likeness);
        let (row, fixity) = told.unwrap_or_default();
        for some in [told.is_some(), row.is_some(), fixity.is_some()] {
            self.bool(some);
        }
        row.inspect(|row| self.stable_name(*row));
        fixity.inspect(|fixity| self.fixity(*fixity));
    }

    fn fixity(&mut self, Fixity { assoc, level }: Fixity) {
        self.u32(level);
        self.tag(assoc as u8);
    }

    fn data(&mut self, ast: &Ast, d: &DataDecl) {
        let DataDecl {
            name,
            params,
            ty,
            cons,
        } = d;
        self.member(*name);
        // (the parameters stay in force for the index telescope and every constructor; `scoped` pops them)
        self.binders(ast, params);
        self.tm(ast, *ty);
        self.len(cons.len());
        for ConDecl { names, ty } in cons {
            self.len(names.len());
            for n in names {
                self.member(*n);
            }
            self.tm(ast, *ty);
        }
    }

    fn record(&mut self, ast: &Ast, r: &RecordDecl) {
        let RecordDecl {
            name,
            params,
            ty,
            fields,
            field_binders,
            field_fixities,
            field_public,
            field_opened,
        } = r;
        self.member(*name);
        self.binders(ast, params);
        self.tm(ast, *ty);
        self.len(fields.len());
        let marks = field_public.iter().zip(field_opened).zip(field_binders);
        for (((f, ty), fx), ((public, line), x)) in fields.iter().zip(field_fixities).zip(marks) {
            self.member(*f);
            // (a binder apart from the label is a hint, as any binder's name is)
            let apart = x != f && !self.likeness;
            let names = line.as_ref().map_or(&[][..], |line| &line.names);
            let mark = line
                .as_ref()
                .map_or(0, |line| 2 + 2 * u8::from(line.public));
            let mark = mark | u8::from(!names.is_empty()) << 3 | u8::from(apart) << 4;
            self.tag(u8::from(*public) | mark);
            if apart {
                self.tok(*x);
            }
            if !names.is_empty() {
                self.len(names.len());
                let fixities = line.iter().flat_map(|line| &line.fixities);
                for (n, own) in names.iter().zip(fixities) {
                    self.bool(own.is_some());
                    own.iter().for_each(|own| self.fixity(*own));
                    self.len(n.under.len());
                    (n.under.iter().chain([&n.field, &n.name])).for_each(|t| self.proj_tok(*t));
                    self.told_ahead(n.ahead);
                }
            } else if let Some(line) = line {
                self.told_ahead(line.ahead.map(|(_, row)| (row, None)));
            }
            self.ty(ast, *ty);
            // (a field is in force for the fields after it)
            self.push(*x);
            match fx {
                Some(fx) => {
                    self.tag(1);
