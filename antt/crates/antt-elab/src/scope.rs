// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scope checking (spec §3): names to binding sites, application sequences and left-hand
//! sides through mixfix resolution (§2.4), patterns recognized, implicit structure kept
//! syntactic — producing the [`crate::ast`] the elaborator consumes and the *resolution table* the
//! editor tooling reads. It runs per declaration group, in file order: a group's names enter
//! scope when the session that drives it has given them their ids (the [`Admit`] callback), by
//! admitting the group or, ahead of that, by declaring them; so this module never sees the kernel.
//!
//! Scopes, innermost first: the *locals* (pattern variables, `let`/λ/Π-bound names and, below
//! them, the telescopes of enclosing `module _ (Γ)` blocks — one vector, innermost last); the
//! members of the group being scoped that are not admitted yet (*pending*: the
//! function in its own clauses, mutual siblings, a data declaration's sorts and earlier
//! constructors); then the block frames — a `where` block's names, the file's names declared so
//! far, names brought in by `use` lines and the prelude. Shadowing is allowed between scopes and is
//! an error within one.

use crate::hash::{Set, TextMap, TextSet};
use std::sync::Arc;

use crate::artifact::AskedOutside;
use crate::ast::*;
use crate::build::{self as b, Bind, Blank, LamBind, LetBind, Node, NodeSort, TuplePattern, Var};
use crate::cst::{self, Cst, DeclId, ExprId, Item};
use crate::fixity::{self, OpId, OpInfo, SeqItem};
use crate::message::{OwnScope, WhyNot};
use crate::session::entry::{BoundBy, LeafForm, Lent, PatternVariable};
use crate::session::tree::Link;
use crate::span::Span;
use crate::token::{TokIx, TokKind, Tokens};
use antt_text::atoms::{self, Unmarked};

mod exports;
mod scoped;
mod tables;
pub use exports::*;
pub use scoped::*;
pub use tables::*;

type SResult<T> = Result<T, ScopeError>;

/// The token of an anonymous pattern that stands for something refused ([`Scoper::reading_on`]). An anonymous pattern's token must be no
/// name. A file's first token is none: it is the virtual one that opens the file's body (`crate::layout::layout`).
const NO_NAME: TokIx = TokIx(0);

/// What the statement `b ← e` of a `do` block calls ([`Scoper::expr_do`]).
pub(crate) const DO_BIND: &str = "◌>>=◌";
/// What a statement `e` of a `do` block calls, if another comes after it.
pub(crate) const DO_THEN: &str = "◌>>◌";
/// What puts an element of `[ a, b ]` before the rest ([`Scoper::list`]).
pub(crate) const LIST_CONS: &str = "◌∷◌";
/// What ends `[ a, b ]`.
const LIST_NIL: &str = "[]";
/// What a refused declaration that writes `[ ]` is told, where `[]` is in scope.
const NO_EMPTY_LIST: &str = "`[ ]` is the empty system; the empty list is written `[]`";
/// How the maker of the variable that stands for a nested action is given ([`crate::names::Origin::Generated`]) begins: "the nested action `(← t)`".
const A_NESTED_ACTION: &str = "the nested action `";

/// The maker of the name that stands for the value of an `open` line.
const AN_OPEN: &str = "an `open`";

pub(crate) fn names_an_opened_value(toks: &crate::token::Tokens, name: TokIx) -> bool {
    toks.generated(name).is_some_and(|(_, g)| &*g.by == AN_OPEN)
}

/// The most bytes of a nested action's words that are kept for showing; a longer one ends in ` …)`.
const ACTION_WORDS_CAP: usize = 120;

/// The words of the nested action, `(← t)`, that made a generated binder whose maker is given as `by`; `None` if another made it.
pub(crate) fn nested_action_of(by: &str) -> Option<&str> {
    by.strip_prefix(A_NESTED_ACTION)?.strip_suffix('`')
}

/// What to write so that `name` names what the nested action of the words `action`, `(← t)`, gave: the statement `name ← t`, where it goes, and that
/// `name` takes the action's place, since an action that is left standing runs again. The statement is `name ← …` where the words were cut, and where they
/// hold a `do` block, whose lines they have laid on one.
pub(crate) fn how_to_name_what_it_gave(name: &str, action: &str) -> String {
    let a_word = |c: char| c.is_whitespace() || c == '(' || c == ')';
    let t = (action.strip_prefix("(←"))
        .and_then(|rest| rest.strip_suffix(')'))
        .filter(|t| !t.ends_with('…') && !t.split(a_word).any(|word| word == "do"));
    format!(
        "write `{name} ← {}` as a statement before the one that holds the action (the actions to its left first), and `{name}` in the action's place",
        t.map_or("…", str::trim_start)
    )
}

/// A nested action `(← t)` that is lifted out of a statement ([`Scoper::do_from`]): the `◌>>=◌` that its block looked up, `t`, the variable that stands
/// in its place, and that place, brackets and all.
struct Lift<'t> {
    op: Node,
    val: Node,
    x: Var<'t>,
    at: Span,
}

/// Why a module named `Prim.Native.X`, or like a child of that, is not to be had: every such name counts as a built-in module's
/// ([`crate::session::is_builtin_module`]), so none is looked for as a file, whether or not an extension ships it.
pub(crate) const NO_EXTENSION_SHIPS_IT: &str = "a `Prim.Native.…` module belongs to a native extension, and this session was offered none that ships it (`antt --help` lists those that `--allow-native-ext` and the project file's \"native-extensions\" take)";

/// The marks in front of a declaration ([`cst::Decl::Marked`]), as written.
#[derive(Clone, Copy, Default)]
struct Marks {
    /// not marked `pub`, and a declaration that could be: a signature, `data`, `record`, `ruleset`. (A block has
    /// no mark of its own, and what stands in it is marked one by one.)
    private: bool,
    /// the word `pub`
    public: Option<TokIx>,
    /// the word `unfoldable`
    unfoldable: Option<TokIx>,
    /// the word `abbrev`
    abbreviation: Option<TokIx>,
    pattern: Option<TokIx>,
    instance: Option<TokIx>,
    /// the word `axiom`
    axiom: Option<TokIx>,
    /// the keyword of a mark written twice (its second occurrence)
    again: Option<TokIx>,
}

impl Marks {
    /// The sealing that these marks and the names on an `unfolding` line give.
    fn sealing(&self, unfolding: Vec<(Span, GlobalId)>) -> Sealing {
        Sealing {
            opaque: self.abbreviation.is_none(),
            unfoldable: self.unfoldable.is_some(),
            unfolding,
            pattern: self.pattern.is_some(),
            ..Sealing::default()
        }
    }
}

/// What a spelling denotes in a block frame.
#[derive(Clone, Debug)]
enum Visible {
    Global(GlobalId),
    /// a constructor, or the several that share the spelling: a lone one is held so too
    Cons(Vec<GlobalId>),
    /// a function of the enclosing clause's `where` block, by its signature's name token
    Where(TokIx),
    /// brought in by two imports: an error on use, not on import (spec §3.1)
    Ambiguous(Vec<GlobalId>),
    /// the k-th name an `open` of this file brought in ([`Scoper::opened`]): a use is the
    /// field projected from the opened value, `t'.f`
    Opened(u32),
}

/// A tactic that a name was resolved to: its row, its shapes, options and set, and the row's site.
#[derive(Copy, Clone, Debug)]
struct TacticAt {
    row: GlobalId,
    shapes: &'static [crate::tactic::Shape],
    options: &'static [crate::tactic::Opt],
    set: Option<&'static str>,
    site: Site,
}

/// What a name at an item of a sequence stands for.
enum Named {
    Term(Node),
    Tactic(TacticAt),
    /// the first part of an operator, behind a module ([`Scoper::begins_an_operator`])
    Part,
}

/// What has a member, for [`Scoper::member_behind`]: which kind of thing, which item, and how the text writes it.
struct OwnerBehind<'n> {
    kind: crate::matter::scope::OwnerKind,
    item: GlobalId,
    written: Dotted<'n>,
}

/// What a name written behind the name of a record or a data type is ([`Scoper::member_behind`]).
enum Behind {
    Constructor,
    /// a field's projection function
    Generated,
    /// the name of a definition that antt derives for a data type, whether or not this type has it ([`Scoper::derived_named`])
    DerivedName,
    Nothing,
}

/// One name an `open t use {…}` brought into a block: which field, of what value
/// (docs/surface-syntax.md §2.2 "record", open).
#[derive(Clone, Debug)]
struct Opened {
    /// the projection function `R.f` of the field (its site is where go-to-definition lands); of a line that the scope checker refused, the row that
    /// stands for its value; `None` for a label of a record type with no name, which is declared nowhere, and where the value's type is not known
    field: Option<GlobalId>,
    /// the token naming the field in the `open`'s list: a use is the projection by it
    name: TokIx,
    /// the opened value's head: a local, by its place in the scope checker's own stack of locals
    /// (a use takes that binder's id from it), or a global
    head: OpenedHead,
    /// its `.f` projections, in order, as written at the `open`, and then the fields of the groups that the name stands in
    projs: Vec<TokIx>,
    /// [`FieldOpened::labels`]
    labels: Vec<String>,
    /// the name, and the fixity that is in force for it where it is, if one is ([`Scoped::opened`]); `None` if a front end lends it, or the name could not be
    /// bound. (Of an `open` that was refused the name is listed too: the reader binds it, so it hides what is spelled like it. No text writes a field by it,
    /// since its value was not admitted.)
    written: Option<(String, Option<Fixity>)>,
    /// the value was not typed, so the field's fixity is not known: the `open` was refused or skipped, or this reading elaborates nothing
    untyped: bool,
    /// the line stands in a `where` block, or has its list in a record's body
    of_a_clause: bool,
}

impl Opened {
    /// Whether the `*` of a record's line brought it: no list names it, so its token stands in no text.
    fn came_by_a_star(&self, toks: &Tokens) -> bool {
        names_an_opened_value(toks, self.name)
    }

    /// With no field known, a name of a `where` block's line leads to its place in the list, and the editor on from there (`crate::ide`).
    fn listed_at(&self, toks: &Tokens, file: FileId) -> Option<LeadsTo> {
        let span = toks.span(self.name);
        (self.of_a_clause && self.field.is_none()).then(|| Site { file, span }.into())
    }
}

/// The value of an `open`, as each use of a name projects from it: [`Opened::head`], and the projections written on it.
type OpenedValue = (OpenedHead, Vec<TokIx>);
type Members = (Vec<GlobalId>, Arc<TextSet<String>>);

#[derive(Clone, Copy, Debug)]
enum OpenedHead {
    Local(usize),
    Global(GlobalId),
    Where(TokIx),
}

/// A member of the group being scoped, not admitted yet.
#[derive(Clone, Debug)]
struct Pending {
    name: String,
    tok: TokIx,
    kind: ResKind,
    /// the block it is declared in (for its fixity)
    frame: usize,
}

#[derive(Default)]
struct Frame<'a> {
    /// what the text binds in this block
    names: TextMap<String, Visible>,
    lines: layers::Lines<'a>,
    /// [`Frames::share`]: those that share a name, whether the text declares one of them, and those that stay hidden
    shared: TextMap<String, (Vec<GlobalId>, bool, Vec<GlobalId>)>,
    /// the named blocks of the scope that begins with it, by their numbers
    blocks: TextMap<&'a str, usize>,
    /// [`Frames::below`]
    below: layers::Below<'a>,
    /// fixities declared in this block, by operator name, with the declaring token
    fixities: TextMap<String, (Fixity, TokIx)>,
    /// of a `mod _` block, the operators that were declared in it
    operators: TextSet<String>,
    /// of an outermost `mod _` block, all that was declared in it
    declared: Set<GlobalId>,
    /// how many locals were in scope when the frame opened: a module's parameters come after it
    /// (at slots ≥ it), a `where` frame's clause pattern variables before it
    locals_base: usize,
    /// the module this frame is the body of, if any
    module: Option<ModuleId>,
    /// the number of the named block whose body it is
    block: Option<usize>,
    /// [`Frames::note_declared_twice`]
    twice: Vec<GlobalId>,
}

use locals::{Local, Locals};
mod late_lines;

mod locals;

mod found;
use found::Plain;
pub(crate) use found::{name_part, operator_as_kept, operator_named};
mod glob;
pub use glob::{Brought, GlobRead};
pub(crate) use header::Told;
mod means;
mod named;
mod nested;
mod optable;
mod shown;
pub(crate) mod term_names;
mod unbound;
use layers::{Came, Clash, FILE, Frames, HEADER, Hiddens, Lines, Meant, Pendings};
use means::{Begins, ByTheTree, Dotted};
use optable::OpIndex;

mod layers;

/// The operators usable at one point of the file, as the mixfix resolver queries them
/// ([`fixity::Operators`]): the names the index has bound there — locals only below
/// `watermark`, the depth of the context where the sequence being read begins, or the body of a Σ binder in it — each denoting
/// what the innermost layer binding it says: a local (a module parameter with its block's fixity,
/// another binder with none), else a pending member of the group, else the innermost block's
/// binding, else the import. That is read here, when a name part is met, from the same
/// structures name lookup reads; nothing is copied per sequence.
struct OpsHere<'s, 't> {
    index: &'s OpIndex,
    watermark: std::cell::Cell<u32>,
    locals: &'s Locals<'t>,
    pending: &'s Pendings,
    frames: &'s Frames<'s>,
    opened: &'s [Opened],
    /// the operators that this sequence has written behind a module
    qualified: &'s [ops::Qualified],
    /// (for the sites that an editor is shown, alone)
    globals: &'s GlobalTable,
    toks: &'s Tokens,
    file: FileId,
    /// the operator last asked for, with its binding: the scope cannot change while this view borrows it
    last: std::cell::RefCell<Option<(OpId, Winner<'s, 't>)>>,
}

/// The binding an operator name resolves to at a point.
#[derive(Clone)]
enum Winner<'s, 't> {
    Local(usize, &'s Local<'t>),
    Pending(&'s Pending),
    Block(Meant<'s>),
}

impl<'s, 't> OpsHere<'s, 't> {
    /// What the operator denotes here ([`OpsHere::look_up`], kept for the next call that asks the same).
    fn winner(&self, op: OpId) -> Winner<'s, 't> {
        let last = self.last.take().filter(|(asked, _)| *asked == op);
        let found = last.map_or_else(|| self.look_up(op), |it| it.1);
        *self.last.borrow_mut() = Some((op, found.clone()));
        found
    }

    /// Found layer by layer, in the order in which a name of that spelling is looked up: the locals
    /// (only those below the watermark), then the pending members, then the frames, nearest first. It is
    /// not taken on the index's word: the index says which spellings are operators here, never what
    /// one of them denotes.
    fn look_up(&self, op: OpId) -> Winner<'s, 't> {
        let name = self.index.name(op);
        if let Some((slot, l)) = self
            .locals
            .lookup_among(name, self.watermark.get() as usize)
        {
            Winner::Local(slot, l)
        } else if let Some(p) = self.pending.named(name).next_back() {
            Winner::Pending(p)
        } else {
            // (a nearer module may have the name: then the use is refused)
            let v = (self.frames.means(name))
                .or_else(|| self.frames.means_past(name, true))
                .filter(|v| !matches!(*v.it, Visible::Ambiguous(_)));
            Winner::Block(v.unwrap_or_else(|| {
                panic!("antt's list of operators in scope offered `{name}` here, but no local, declaration or import binds it, or its imports are ambiguous")
            }))
        }
    }

    /// Where the operator was declared, for the resolution table: one site, or one per
    /// candidate for an overloaded constructor name.
    fn sites(&self, op: OpId) -> Vec<LeadsTo> {
        if let Some(it) = self.qualified(op) {
            return it.sites.clone();
        }
        let site = |span| {
            LeadsTo::from(Site {
                file: self.file,
                span,
            })
        };
        #[expect(
            clippy::disallowed_methods,
            reason = "where a name was declared, for an editor alone"
        )]
        let item = |g: GlobalId| LeadsTo {
            site: self.globals.get(g).site,
            item: Some(g),
        };
        let of_visible = |v: &Visible| match v {
            Visible::Global(g) => vec![item(*g)],
            Visible::Cons(cs) => cs.iter().map(|c| item(*c)).collect(),
            Visible::Where(t) => vec![site(self.toks.span(*t))],
            Visible::Opened(k) => {
                let opened = &self.opened[*k as usize];
                let listed = opened.listed_at(self.toks, self.file);
                opened.field.map(item).or(listed).into_iter().collect()
            }
            Visible::Ambiguous(_) => unreachable!("an ambiguous spelling has no operator form"),
        };
        match self.winner(op) {
            Winner::Local(_, l) => vec![site(l.site)],
            Winner::Pending(p) => vec![site(self.toks.span(p.tok))],
            Winner::Block(v) => of_visible(&v.it),
        }
    }

    fn is_part(&self, text: &str) -> bool {
        self.index.is_part(text, self.watermark.get())
            || self.qualified.iter().any(|it| it.has_part(text))
    }

    fn qualified(&self, op: OpId) -> Option<&'s ops::Qualified> {
        Some(&self.qualified[op.0.checked_sub(ops::QUALIFIED)? as usize])
    }

    fn qualified_where(&self, is: impl Fn(&ops::Qualified) -> bool) -> impl Iterator<Item = OpId> {
        let all = self.qualified.iter().zip(ops::QUALIFIED..);
        all.filter(move |it| is(it.0)).map(|it| OpId(it.1))
    }

    fn sections_of(&self, text: &str) -> Vec<(OpId, Vec<bool>)> {
        self.index.sections_of(text, self.watermark.get())
    }

    /// Whether a use of `op` could be read with some of its parts as names. `a_name(k)`: whether its k-th part could be a name. Yes if each part could, or is a part of another
    /// operator too.
    fn reads_without(&self, op: OpId, a_name: &dyn Fn(usize) -> bool) -> bool {
        let parts = (self.index.pattern(op).iter()).filter_map(|p| match p {
            fixity::PatElem::Part(part) => Some(part),
            fixity::PatElem::Hole => None,
        });
        (parts.enumerate()).all(|(k, part)| {
            a_name(k) || (self.index.with_part(part, self.watermark.get())).any(|other| other != op)
        })
    }

    /// The fixity in scope for the operator, given its winning binding: a local's is its
    /// block's if it may carry one (a module parameter, a record field), a pending member's or
    /// a block name's is the declaring block's (constructors that share a name share its fixity), an import's came with it.
    fn fixity_of(&self, op: OpId, winner: &Winner<'_, '_>) -> Option<Fixity> {
        let name = self.index.name(op);
        match winner {
            Winner::Local(slot, l) if l.op_fixity => self.frames.local_fixity(name, *slot),
            Winner::Local(..) => None,
            Winner::Pending(p) => self.frames.fixity(p.frame, name).or_else(|| {
                let shared = (self.frames.constructors(name)).filter(|_| p.kind == ResKind::Con);
                self.frames.fixity_of(&shared?, name)
            }),
            Winner::Block(it) => self.frames.fixity_of(it, name),
        }
    }
}

impl fixity::Operators for OpsHere<'_, '_> {
    fn name(&self, op: OpId) -> &str {
        (self.qualified(op)).map_or_else(|| self.index.name(op), |it| &it.name)
    }

    fn pattern(&self, op: OpId) -> &[fixity::PatElem] {
        (self.qualified(op)).map_or_else(|| self.index.pattern(op), |it| &it.pattern)
    }

    fn info(&self, op: OpId) -> OpInfo {
        if let Some(it) = self.qualified(op) {
            return it.info.clone();
        }
        let winner = self.winner(op);
        let of_visible = |v: &Visible| match v {
            Visible::Global(g) => Head::Global(*g, self.frames.passes(self.name(op), *g)),
            Visible::Cons(cs) => Head::Con(cs.clone()),
            Visible::Where(t) => Head::Where(*t),
            Visible::Opened(k) => Head::Opened { k: *k },
            Visible::Ambiguous(_) => unreachable!("an ambiguous spelling has no operator form"),
        };
        let head = match &winner {
            // a local operator is its binder's id: valid wherever the use stands
            Winner::Local(_, l) => Head::Local(l.var.id()),
            Winner::Pending(p) => Head::Sibling(p.tok),
            Winner::Block(v) => of_visible(&v.it),
        };
        let opened = match &winner {
            Winner::Block(v) if let Visible::Opened(k) = *v.it => Some(&self.opened[k as usize]),
            _ => None,
        };
        let declarable = match &winner {
            Winner::Local(_, l) if !l.op_fixity => fixity::Declarable::Nowhere,
            Winner::Local(_, l) if l.module_param => fixity::Declarable::ModuleBlock,
            Winner::Local(..) => fixity::Declarable::RecordBody,
            _ if let Some(it) = opened.filter(|it| it.untyped) => match it.of_a_clause {
                true => fixity::Declarable::OpenNotTold,
                false => fixity::Declarable::RefusedOpen,
            },
            // (what the `*` of a record's line brings takes no fixity line there)
            _ if opened.is_some_and(|it| !it.came_by_a_star(self.toks)) => {
                fixity::Declarable::Opened
            }
            Winner::Block(it) if !it.own => {
                match Scoper::came_late(self.frames, it.at, self.name(op)) {
                    true => fixity::Declarable::Opened,
                    false => fixity::Declarable::Import,
                }
            }
            Winner::Pending(_) | Winner::Block(..) => fixity::Declarable::Declaration,
        };
        OpInfo {
            head,
            fixity: self.fixity_of(op, &winner),
            declarable,
        }
    }

    fn fixity(&self, op: OpId) -> Option<Fixity> {
        match self.qualified(op) {
            Some(it) => it.info.fixity,
            None => self.fixity_of(op, &self.winner(op)),
        }
    }

    fn starting_with(&self, led: bool, part: &str) -> impl Iterator<Item = OpId> + '_ {
        let qualified = Vec::from_iter(self.qualified_where(|it| it.first() == (led, part)));
        (self.index.starting_with(led, part, self.watermark.get())).chain(qualified)
    }

    fn with_part(&self, part: &str) -> Vec<OpId> {
        (self.index.with_part(part, self.watermark.get()))
            .chain(self.qualified_where(|it| it.has_part(part)))
            .collect()
    }

    fn answer_beneath(&self, depth: u32) -> u32 {
        self.last.take();
        self.watermark.replace(depth)
    }
}

/// What a local binder ranges over, as far as the syntax says.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum LocalKind {
    Term,
    /// an interval variable
    Dim,
    /// a cofibration variable
    Cof,
}

/// One leaf of the header's `use` lines, as [`Scoper::unused_leaves`] wants it.
#[derive(Default)]
struct HeaderLeaf {
    /// where it stands: the last piece of its path, through its `as` name if it has one
    at: Span,
    /// the name that it brings: the spelling of the row that it makes
    name: String,
    /// the module that its path begins with, by that module's own name
    module: String,
    /// the items that it brought
    items: Vec<GlobalId>,
    /// the module that it brought, by that module's own name
    brought: Option<String>,
    /// it is marked `pub` or `syntax`: it counts as used whoever names it
    counts: bool,
    /// it brings the right to unfold its item
    unfolds: bool,
    /// the first name of its path, if that was read in the scope of the module that this header heads, not among the libraries
    through: Option<Unmarked<'static>>,
}

/// What the reading of a text has used of what its header brought ([`Scoper::unused_leaves`]). (Behind cells: the readers of names take `&self`.)
#[derive(Default)]
struct Uses {
    /// the items that a name was resolved to, or that a binder's spelling could have meant
    items: std::cell::RefCell<crate::hash::Set<GlobalId>>,
    /// the names of the text that were looked for among what the header brought
    spellings: std::cell::RefCell<crate::hash::TextSet<String>>,
    /// the tokens that were read as parts of operators
    parts: std::cell::RefCell<crate::hash::TextSet<String>>,
    /// something of the text went unread: the contents of a probe behind a refusal, a term that a
    /// plug-in asked for and antt refused, or what the plug-in would have asked for had antt not refused it something ([`Scoper::a_plugin_was_refused`]).
    /// Or something is not written yet: the text has a hole, and what fills it may use any leaf
    unread: std::cell::Cell<bool>,
}

/// What [`Scoper::import_line`] reads: one module, and the name that the module itself gets here or the item that is taken from it.
/// A leaf of a `use` line gives one or the other, and a glob neither.
struct ImportWords<'l> {
    module: ModuleWord<'l>,
    /// so many names of the path, from the first, are what the line's first name stands for, a module that another line brings: no item's member comes before it
    settled: usize,
    qualifier: Option<ModuleWord<'l>>,
    using: Vec<ImportItem<'l>>,
    /// the line is marked `pub`, `unfoldable`
    public: bool,
    unfoldable: bool,
    /// [`Leaf::form`]
    form: Option<LeafForm>,
    /// [`Leaf::written`]
    written: Option<&'static str>,
    /// [`Leaf::applied`]
    applied: Vec<Applied>,
}

/// The module that the first `names` names of a leaf's whole path lead to is taken at `levels`.
#[derive(Clone)]
struct Applied {
    names: usize,
    levels: Passes,
    at: Span,
    /// the leaf's own line applies it, and the path has not come to it yet
    owed: std::cell::Cell<bool>,
}

/// The leaves of a text's `use` lines, each with its line, by the name that it brings.
type LeavesByName<'a> = TextMap<&'a str, Vec<(&'a cst::UseDecl, cst::UseLeaf)>>;

impl Applied {
    fn given(by_a_host: &Option<(usize, Passes)>, at: Span) -> Vec<Applied> {
        let given = |(names, levels)| Applied {
            names,
            levels,
            at,
            owed: true.into(),
        };
        Vec::from_iter(by_a_host.clone().map(given))
    }
}

/// `[syntax] name [as rename]`.
#[derive(Clone, Copy)]
struct ImportItem<'l> {
    /// marked `syntax` (`crate::plugin::MARKER`)
    syntax: bool,
    name: ImportWord<'l>,
    rename: Option<ImportWord<'l>>,
}

impl<'l> ImportItem<'l> {
    /// The name that the export gets here.
    fn local(&self) -> ImportWord<'l> {
        self.rename.unwrap_or(self.name)
    }
}

/// A function whose clauses are being read.
struct InHand {
    name: TokIx,
    /// its signature's type
    ty: ExprId,
    /// the labels that the left of the clause in hand writes for arguments, `x` of `{x = p}` unless `p` is `_`
    labels: Vec<TokIx>,
}

/// How a signature binds a name ([`Scoper::bound_by_telescope`]).
struct BoundSo {
    kind: crate::ast::BinderKind,
    explicit_before: bool,
    /// an earlier binder of the signature has the name too
    again: bool,
}

/// The spellings of which `name` may be antt's display with a suffix added. The display tells a variable from something else of its spelling by a suffix:
/// `two'`, `two''`, then `two3`, `two4` and so on ([`antt_text::print::Names::readings`]).
fn with_the_displays_suffix_off(name: &str) -> Vec<String> {
    let mut bases = Vec::new();
    antt_text::print::Names::readings(name, &mut |base, _| bases.push(base.to_string()));
    bases.retain(|base| !base.is_empty());
    bases
}

/// The refusal, at `at`, of a declaration of `name`, which `made_by` has made a row of the module's table already: for the scope checker's own check of a text
/// ([`Scoper::check_fresh`]) and for the session's of a group that a host gives, so that the two cannot differ.
#[cold]
#[inline(never)]
pub(crate) fn a_declaration_wants_a_name_that_is_a_row(
    name: &str,
    made_by: crate::matter::scope::MadeARow,
    at: Span,
) -> ScopeError {
    let finding = crate::matter::scope::Finding::AlreadyANameOfThisModule {
        name: Scoper::name_spelling(name),
        made_by,
        wanted_for: crate::matter::scope::WantedFor::ADeclaration,
    };
    ScopeError::of(at, finding)
}

/// The refusal of a group that a host gives, which declares `name` at `at` a second time.
#[cold]
pub(crate) fn declared_already(name: &str, at: Span) -> ScopeError {
    let name = Scoper::name_spelling(name);
    let finding = crate::matter::scope::Finding::DeclaredAlreadyInThisBlock { name };
    ScopeError::of(at, finding)
}

/// A spelling that a header gives both to an item that has members and to a module, where a member covers a name of the module:
/// `R.f` is the field `f` of the record `R`, and not the `f` of the module `c.R`. It is warned of: in the file whose header it is, and in a file whose path goes
/// through that module's table and ends at such a member ([`Covered::through`]).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Covered {
    /// where the header writes the spelling for the second time; where a glob brings one of the two, or both, where that glob stands; for a type of the prelude, where the
    /// header brings the module; where a line given as data that does not say its form brings both, that line's place
    pub at: Span,
    pub spelling: String,
    /// the module's whole name; by the mounts, where its library is mounted for this file
    pub module: String,
    /// the names of the module that are covered, sorted; at least one
    pub names: Vec<String>,
    /// Where it is not this file's header that gives the spelling to both, but the table of another module, which a path of this file goes through: that module's whole name, likewise.
    /// (Or the file's own module, for a named block of it.) In the first case `spelling` is the path up to the shared name, as it is written in a declaration, and from a library's name on for a `use` line; `at` is where the path stands
    pub through: Option<String>,
    /// that path is written behind `package`, which is no part of `spelling`
    pub rooted: bool,
}

/// Something in a module's header, or in a path of its text that goes by another module's header, that is likely not what its author meant. It is warned of and refuses nothing: no
/// verdict and no exit status moves by it.
/// (A leaf that nothing uses is warned of too, and is kept apart: [`Scoper::unused_leaves`].)
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum HeaderWarning {
    /// a member of an item covers a name of the module that shares the item's spelling
    Covered(Covered),
}

impl HeaderWarning {
    /// Where it stands: in the header, or at a path in a declaration.
    pub fn at(&self) -> Span {
        match self {
            HeaderWarning::Covered(c) => c.at,
        }
    }

    /// Its kind, as a report and an editor's diagnostic name it.
    pub fn kind(&self) -> &'static str {
        match self {
            HeaderWarning::Covered(_) => "CoveredName",
        }
    }
}

/// Whether the item spelled `item` and the module named `module` are two things under ONE NAME, of which a module's table takes only one: a declaration beside a module
/// that a line brings, an item beside a child module.
pub(crate) fn takes_the_name(item: &str, module: &Unmarked<'_>) -> bool {
    Unmarked::of(item) == *module
}

/// What a row of the module's table is to be made for, under which name ([`Scoper::row_spelled_for`]).
#[derive(Clone, Copy)]
enum RowFor<'n> {
    /// a declaration of the text
    Declaration(&'n str),
    /// one that has no members, a definition or an axiom: it may be spelled like a child that a `mod` line declares
    Definition(&'n str),
    /// a `mod` line, which may declare a child that is given as well
    ModLine(&'n Unmarked<'n>),
    /// a module that a `use` line brings, which may share its spelling with an item that a line brings
    ModuleBrought(&'n Unmarked<'n>),
}

/// One leaf of a `use` line, as [`Scoper::words_of_a_leaf`] takes it.
struct Leaf<'l> {
    /// its whole path
    whole: &'l str,
    /// how many bytes of `whole` may be a module's name: all, or for syntax what stands round it
    within: usize,
    /// [`ImportWords::settled`]
    settled: usize,
    /// marked `syntax`
    syntax: bool,
    alias: Option<ImportWord<'l>>,
    /// where its last part stands
    at: Span,
    /// its line is marked `pub`, `unfoldable`
    public: bool,
    unfoldable: bool,
    /// Whether it brings a module or an item: a leaf that is written with no braces, `use a.b.c`, brings a module, and one that is written in braces an item.
    /// `None`: whatever the table has under the name: a line given as data that does not say.
    form: Option<LeafForm>,
    /// Of a leaf that is written in a text: what the text has between `use` and the path, nothing or `package.`, for a refusal that says what to write. `None`: given as data.
    written: Option<&'static str>,
    applied: Vec<Applied>,
}

/// One name of an import line: what it spells, and where it stands or, for a line given as data,
/// where it is reported.
#[derive(Clone, Copy)]
struct ImportWord<'l> {
    text: &'l str,
    at: Span,
}

impl<'l> ImportWord<'l> {
    /// A name given as data, which is reported at `at`.
    fn given(text: &'l str, at: Span) -> ImportWord<'l> {
        ImportWord { text, at }
    }
}

/// A module's name on an import line, or the name that the line gives a module here.
#[derive(Clone)]
struct ModuleWord<'l> {
    name: Unmarked<'l>,
    at: Span,
}

impl<'l> ModuleWord<'l> {
    fn of(word: ImportWord<'l>) -> ModuleWord<'l> {
        ModuleWord {
            name: Unmarked::of(word.text),
            at: word.at,
        }
    }

    /// The word's last name, at the same place.
    fn last(&self) -> ModuleWord<'_> {
        ModuleWord {
            name: self.name.last(),
            at: self.at,
        }
    }
}

/// Why a name cannot be used where the scoper stands ([`Scoper::hidden`]).
#[derive(Copy, Clone, PartialEq, Eq)]
enum Hidden {
    /// it is the function whose `where` block is being read (D10)
    OwnWhere,
    /// it is another function of that function's `mutual` block
    SiblingsWhere,
    /// it is the record whose fields are being read: a record is not recursive
    Fields,
    /// it is the name whose own signature, header, type or list is being read
    Own(crate::matter::scope::OwnPart),
    /// the host refuses it, with this number ([`Lent::Refused`])
    ByTheHost(u64),
}

pub struct Scoper<'a, 't> {
    src: &'a str,
    toks: &'a Tokens,
    cst: &'a Cst,
    /// the tree that the scope checker was made over. It keeps the trees of the terms read later
    /// ([`Scoper::syntax_term`]); while one of those is scoped, `cst` is that one
    whole: &'a Cst,
    /// [`Scoper::is_the_files_own`] of `whole`, once asked
    bound_in_the_file: std::cell::OnceCell<crate::hash::TextSet<&'a str>>,
    /// what [`Scoper::may_miss_more`] has noted, for [`Admit::refused_too`]
    missed: Vec<(Span, ScopeError)>,
    free_names: Option<unbound::Free>,
    file: FileId,
    globals: Looked<'a>,
    /// the modules an `import` here may name (see [`Available`]); empty in a session that reads
    /// one file, where any `import` is then "not found"
    available: Arc<LoadedModules>,
    /// [`Scoper::with_mentioned`], sorted
    mentioned: Option<Vec<String>>,
    /// [`Scoper::with_mod_lines`]
    mod_lines: Option<Arc<crate::session::tree::ModLines>>,
    /// [`Scoper::read_once_with`]
    read_once: bool,
    /// [`Scoper::with_mod_lines_for_the_leaves`]
    mod_lines_for_the_leaves: Option<Arc<crate::session::tree::ModLines>>,
    /// [`crate::session::Modules::mounts`]
    mounts: antt_text::show::Mounts,
    /// [`Self::asked_outside`]
    asked_outside: std::cell::RefCell<std::collections::BTreeSet<AskedOutside>>,
    /// [`Scoper::waits_on`]
    waits_on: Option<String>,
    /// of the leaf that was read last: whether it brought a module, and whether it brought an item ([`Self::use_line`])
    leaf_brought: (bool, bool),
    /// the names that cannot be used where the scoper stands, since the file is declaring them or a host refuses them, innermost last, each with
    /// why. A use of one is refused and told why, whatever else has that spelling (but for a constructor's name that other types share): an import's or the prelude's
    /// like-named thing is never meant in silence ([`Self::refuse_hidden`])
    hidden: Hiddens,
    /// the functions whose clauses are being read, innermost last ([`Self::unbound`])
    signatures: Vec<InHand>,
    /// the clauses whose `where` blocks are being read, innermost last
    around: Vec<Around<'t>>,
    /// the group of each such clause's function, while a function of its block is being read
    aside: Vec<Option<crate::build::Group<'t>>>,
    /// [`Self::left_sides`] of each of those functions
    left_sides: Vec<Option<SResult<LeftSides>>>,
    /// whether some `where` block of the text holds an `open` line
    opens_in_a_clause: std::cell::OnceCell<bool>,
    /// the function or `mutual` block being read: whether it is private, and its sealing
    in_hand: (bool, Sealing),
    /// what the `unfolding` lines of the `module _` blocks around name, and how many of these a definition has taken already ([`Self::with_the_blocks_lines`])
    blocks_unfold: (Vec<(Span, GlobalId)>, usize),
    /// what this check has asked of other modules' tables
    asked: Asked,
    /// globals of groups not marked `pub`: their rows are for this module and those below it ([`Scoper::exports`])
    private_globals: Set<GlobalId>,
    /// globals of definitions that are marked `unfoldable`, or unfold everywhere ([`Sealing::everywhere`]). Nobody is kept
    /// from naming one of the latter on a line: the name is idle there, and the elaborator's note says so
    unfoldable_globals: Set<GlobalId>,
    /// the definitions that this file has declared, each with what it says of unfolding (`scope/shown.rs`)
    definitions: crate::hash::Map<GlobalId, shown::Declared>,
    /// what the signatures of the file's private declarations name, for advice
    stated: crate::hash::Map<GlobalId, Vec<GlobalId>>,
    /// the declaration being read, a definition or a `mutual` block, is such a one
    in_unfoldable: bool,
    /// the globs of the header's `use` lines that are still to be read, in written order ([`Self::read_the_globs`])
    globs: Vec<glob::Glob>,
    /// The refused leaves that do not stop the file ([`Self::may_be_gone_past`], [`Self::enter_refused_leaves`]): each with the token that names its row, the name that it would have brought, and its refusal.
    refused_leaves: Vec<(TokIx, String, ScopeError)>,
    /// the rows that stand for their names once the header has ended
    names_of_refused_leaves: Vec<GlobalId>,
    /// those that have been read, each with what it brought ([`Self::globs_read`])
    globs_read: Vec<GlobRead>,
    /// what the paths of the text that were read so far met covered in other modules' tables ([`Covered::through`])
    covered_on_the_way: std::cell::RefCell<Vec<Covered>>,
    /// the same of the dotted name that the walk has just read, whose place its reader is still to say ([`Self::module_path_read`])
    covered_by_the_walk: std::cell::RefCell<Option<Covered>>,
    /// the last walk down a dotted name ended at [`Self::sees_one_of_two`]
    stopped_at_one_of_two: std::cell::Cell<bool>,
    /// the modules that a leaf which brings an item passed by: the table that it took the item from has a row of the item's spelling that denotes a module. Of
    /// each: that spelling, which is the item's name here too; the module's table; and the path by which the leaf's line leads to the module, from a library's name on. For the words
    /// of a refusal ([`Self::the_way_to_a_module_of_that_name_which_has`])
    passed_by: Vec<(String, Arc<ModuleExports>, String)>,
    /// likewise the children, which make no row: the spelling and the path
    children_passed_by: Vec<(String, String)>,
    /// the members, and their names, of the items that were asked for them ([`Self::has_member`])
    members_known: std::cell::RefCell<crate::hash::Map<GlobalId, Members>>,
    /// names that no module on a `use` line has ([`Self::with_a_dash`])
    no_module_has: std::cell::RefCell<TextSet<String>>,
    /// what this file may unfold of what its `use` lines brought: the globals whose rows said so
    may_unfold: Set<GlobalId>,
    /// the modules that the lines read so far name, as written, each with its table as this file sees it (for
    /// what a name that is not in scope is told)
    taken_from: NamedTables,
    /// the header's lines that are read when the file's parameters are in scope, with their marks `pub` and `unfoldable`
    waiting_lines: Vec<(&'a cst::UseDecl, (bool, bool))>,
    /// the empty groups of `use` lines whose paths are still to be read ([`Self::read_the_empty_groups`])
    empty_groups: Vec<cst::UseLeaf>,
    /// their refusals, which are told unless the file stops: then their modules may not have been fetched
    empty_groups_refused: Vec<ScopeError>,
    /// the header has been read
    in_the_body: bool,
    /// the frame for which the line in hand brings its names
    lines_of: usize,
    in_force: late_lines::InForce,
    /// the text's constructors may share names with those of its header, which a host's do not
    shares_names: bool,
    /// the rows of the module's table that antt made ([`is_made`])
    made_rows: Vec<Import>,
    /// the path of the `use` line whose arguments are being read, and what stands for it
    head_of_a_line: Option<(TokIx, GlobalId, Passes)>,
    named: named::Blocks<'a, 't>,
    /// the last step of the last walk down a path was a row that is not `pub`
    came_by_a_private_row: std::cell::Cell<bool>,
    /// a host's leaf is read by itself, before what it will give to a module is at hand
    pub(crate) brings_nothing: bool,
    /// the names for modules that lines have taken from rows that are not `pub`
    from_private_rows: Vec<Unmarked<'static>>,
    /// [`Ast::instances_told`] of the blocks; those of blocks that have ended may still be among them
    instances_above: Vec<InstanceTold>,
    /// the table of the first module to which a line gave `..`: this module takes its parameters
    parameters_of: std::cell::OnceCell<Arc<ModuleExports>>,
    /// empty if no line gives levels to a module
    leaves_by_name: std::cell::OnceCell<Arc<LeavesByName<'a>>>,
    /// the tables that were taken at levels, each with what [`Self::taken_at`] made of it
    views: std::cell::RefCell<Vec<(Arc<ModuleExports>, Arc<ModuleExports>)>>,
    /// this module's children, by its `mod` lines: the name's token, and whether the line is marked `pub`
    children: Vec<(TokIx, bool)>,
    /// their names
    children_named: crate::hash::TextSet<String>,
    /// this module's children where they are given and not declared by `mod` lines ([`Self::with_given_children`])
    given_children: Vec<Unmarked<'static>>,
    /// [`Self::with_libraries_not_at_hand`]
    not_at_hand: Vec<String>,
    /// [`Self::with_libraries`]
    libraries: Option<Arc<[String]>>,
    /// [`Self::with_heads`]
    heads: Arc<crate::session::tree::Heads>,
    /// the first names of the header's `use` paths that were read among the libraries and are not written behind `package.` ([`Self::check_fresh`])
    read_as_libraries: Vec<Unmarked<'static>>,
    /// the first names of those that are written behind `package.`
    behind_package: Vec<Unmarked<'static>>,
    /// the budget of the thread this scoper runs on ([`Scoper::new`]). Every cycle of
    /// this pass's call graph whose depth follows the program's nesting passes a probe of it —
    /// `term` (the term syntax), `pat_seq`/`tm_to_pat`/`tuple_pat_elem` (the pattern readers'
    /// own cycles), `cof` and `level` (formulas and levels), `clause` (a `where` block hangs
    /// off a clause), `block` (anonymous modules nest), and mixfix
    /// resolution ([`fixity::resolve`]), to which it is handed — since the descent is as deep as
    /// the program's nesting and runs before the kernel's own probes could fire; the walkers
    /// over an application spine, which a flat `f x₁ … xₙ` makes n deep, are loops
    stack: antt_terms::StackBudget,
    /// inside a declaration that is not marked `pub`: every global
    /// entered meanwhile, admitted or not, is private
    in_private: bool,
    /// the children that this file's `mod` lines declare and that cannot be had, each with why (the session asks the
    /// library): such a line is refused
    absent: Vec<(String, String)>,
    /// of the modules that this file's `use` paths begin with, as written, those whose `mod` line is not marked `pub`
    /// (the session reads the tree): `pub use` passes on none of them
    private_links: Vec<String>,
    /// the module that each file of the session is, for those that the session says it of ([`Self::with_homes`])
    homes: Arc<crate::hash::Map<FileId, String>>,
    /// this file's own module name, when it is one (messages)
    module_name: Option<String>,
    /// [`crate::plugin::PluginModule::keeps_its_imports`]
    keeps_its_imports: bool,
    /// where this file is several modules ([`Self::with_modules_begun`]): each with the number of its first row in the table of globals, in their order
    modules_begun: Vec<(u32, String)>,
    frames: Frames<'a>,
    /// the names every `open` of the file brought in so far, indexed by [`Visible::Opened`]
    opened: Vec<Opened>,
    /// the operators' spellings of the file and of its imports that share no name part with another of them, and have none that
    /// begins with the opener of a plug-in's syntax, sorted ([`Self::operators_for_good`])
    opened_alone: Vec<String>,
    /// the name parts of all those operators, sorted
    operator_parts: Vec<String>,
    /// the names that the file's `open` lines have brought so far
    opened_names: Set<String>,
    /// the hints of the names under which the file's `open`s have had their values admitted so far ([`ScopedKind::Open`],
    /// `defines`)
    opened_values: Set<String>,
    locals: Locals<'t>,
    pending: Pendings,
    /// level parameter names in scope (enclosing modules', then the declaration's)
    levels: Vec<TokIx>,
    /// where in `levels` each spelling was put last
    level_places: TextMap<&'a str, u32>,
    /// [`crate::session::entry::GuestScope::levels`]
    pub(crate) lent_levels: &'a [(crate::names::Name, u32)],
    /// [`crate::session::entry::GuestScope::tactics_refused`], by their rows
    pub(crate) tactics_refused: Vec<GlobalId>,
    /// [`Admit::held_as`], for a term that a host hands over
    pub(crate) held_as: Option<AsksTheKernel<'a>>,
    /// the bounds that a `use` line has met, by the parameter's name
    bounds_read: crate::hash::Map<TokIx, antt_terms::level::Level>,
    /// enclosing `module _` blocks, outermost first, as the groups inside them see them. A block's
    /// telescope is scoped ONCE, at the header, into a small arena of its own (the header's group) —
    /// names resolved against what is visible there — and every group of the body is begun with a
    /// copy grafted into its arena ([`Scoper::new_group`]), so nothing the body goes on to declare (a
    /// definition spelled like a name the telescope uses, the pending names of a `mutual` block)
    /// can change what the telescope means
    modules: Vec<crate::build::Module<'t>>,
    /// the number the next `module _` block takes: the builder's own count, kept beside it because
    /// a block's frame names its number before its header is closed (asserted equal there)
    next_module: u32,
    /// reading a left-hand side: unbound names become pattern variables
    pattern_mode: bool,
    /// A record's fields are being read below an `open f use *`, and the session did not tell what that brings. So a name that nothing binds may be a field. This refusal is put into the tree
    /// for such a name, and is told if the record's own run finds no fault before it. Also set for the rest of a sequence whose operators this reading cannot resolve ([`Self::is_an_argument`]).
    names_may_be_lent: Option<ScopeError>,
    /// the session has told what some `open f use *` of a record's body brings
    a_star_was_told: bool,
    /// The last option's word met in or right after a tactic's call with no numeral after it, which makes it an ordinary name: its place, the tactic as written, and
    /// the word. It is never cleared: only that word at that place matches it. If the name is not in scope, the refusal says what the option wants
    /// ([`Self::not_in_scope_at`]).
    a_word_with_no_numeral: Option<(Span, String, &'static str)>,
    /// Likewise the last word in a call that is another tactic's option and has a numeral after it: its place, the called tactic as written, and the called tactic's own options.
    anothers_option: Option<(Span, String, &'static [crate::tactic::Opt])>,
    /// Likewise the last word or option left behind a tactic's name among arguments, `f search depth 3`: its place, and the refusal.
    a_word_left_behind: Option<(Span, String)>,
    /// Whether a nested action `(← t)` that is met now can be lifted: the walk stands in the expression of a `do` statement, and has come there through
    /// nothing that binds or assumes anything ([`Self::statement_term`]).
    may_lift: bool,
    /// the names that go on behind a `do` block in the sequence that is resolved next
    behind_a_block: Vec<Span>,
    /// Whether the walk stands in a `do` block.
    in_a_do_block: bool,
    /// While [`Self::may_lift`]: how many locals were in scope where the statement begins, and where its block begins.
    lift_from: (usize, usize),
    /// The nested actions met so far in the statements that are being read, in the order in which they run.
    lifts: Vec<Lift<'t>>,
    /// the operators written behind a module in the open sequences, and where the innermost one's begin
    qualified: (Vec<ops::Qualified>, usize),
    /// inside a `mutual` block: data sorts and constructors stay pending after their declaration
    in_mutual: bool,
    /// the group's names were checked fresh (and made pending) by `mutual` already
    skip_fresh: bool,
    /// the name at which [`Self::check_fresh_in_its_block`] last found a block's name declared again
    declared_again: std::cell::Cell<Option<TokIx>>,
    /// each `x as y` of a record type so far, label and binder, for the refusal of a label that is used in the binder's place
    labels_before_as: Vec<(TokIx, TokIx)>,
    /// [`Admit::brought`] has been called, or is not to be: [`Scoper::telling_what_it_brings`]. So it is false only in a file's header.
    header_told: bool,
    /// the spellings that [`Admit::header_brings`] was told, sorted: the first segments of what [`Admit::brought`] was told are among them
    brought: Vec<String>,
    /// those of [`Self::brought`] that a binder has bound since the last group was handed over ([`Admit::rebinds`])
    rebound: Vec<String>,
    /// what the text of the group in hand has bound so far ([`Admit::binds`])
    bound: crate::elab::Binds,
    /// [`Admit::patterns_read`], of the group that is being scoped
    patterns_read: Vec<PatternRead>,
    /// Pattern variables of that group that may be warned of if nothing uses them: each with the definition that it hides, if any, and with how many rows
    /// `resolutions` had where it was bound.
    if_unused: Vec<(String, Span, Option<GlobalId>, usize)>,
    /// the tables from which lines took definitions marked `pattern`
    marked: Vec<Arc<ModuleExports>>,
    /// [`Self::marked_here`]
    marked_here: std::cell::OnceCell<Vec<TokIx>>,
    /// what the telescope of a `module _` block noted that is told in any case ([`PatternRead::always`]): for the first group under it
    /// that is offered to the session and has a report ([`Self::offering_an_open`]), since a telescope has none of its own
    noted_by_a_telescope: Vec<PatternRead>,
    /// the group that is being offered is that of an `open` line whose value is a name: it declares nothing, and has no report if it is admitted
    offering_an_open: bool,
    /// of the last `ruleset` whose list is one name: where the name stands, and what it means
    pub(crate) last_listed: Option<(Span, Head)>,
    resolutions: Vec<Resolution>,
    /// scope errors of declaration groups that were skipped (the file goes on after each)
    pub errors: Vec<ScopeError>,
    /// what mints this text's groups and numbers its `module _` blocks (as
    /// this scope checker builds through the surface builder). Made with the UNLIMITED stack
    /// budget: this pass probes the real stack as it descends ([`Scoper::stack`]), and the builder's
    /// counted limit would be a second limit that trips at another depth.
    builder: crate::build::Builder<'t>,
    /// the group being scoped: its arena is where every node goes, written straight into it by
    /// `build.rs`'s crate-private `raw_*` methods ("the scope checker's doors" there) until each
    /// kind of node moves onto the builder's public formers. `None` outside any group
    group: Option<crate::build::Group<'t>>,
    /// the plug-ins of the session ([`Scoper::with_plugins`])
    plugins: crate::plugin::Plugins,
    /// what the host hands to the plug-ins that build this text's uses of syntax ([`Scoper::guest_handed`])
    handed: Vec<(String, Var<'t>)>,
    /// the paths that the host lends ([`Scoper::guest_path`])
    behind: crate::hash::Map<(Option<Lent<'t>>, String), (Lent<'t>, Vec<String>)>,
    /// the first names of what it lends behind names alone, and the single names that it refuses
    names_alone: Vec<String>,
    /// the syntax that this text's imports brought in: what its uses are known by here (its word, or with no word its opener), the
    /// module that exports it, its name there, and its name here with where that stands
    syntax: Vec<(String, Arc<ModuleExports>, String, String, Span)>,
    /// how many uses of imported syntax are being built now. A use may stand in a term that the
    /// plug-in of another use asked for ([`Scoper::syntax_term`]), so it can be more than one
    uses_at_work: u32,
    /// how many uses of imported syntax have been met so far, refused ones too ([`Scoper::a_probes_contents`])
    uses_met: u64,
    /// while uses are being built: the report of the first of them that was found to have misused the
    /// group, or to have left another in its place. Every use around that one is refused with it too
    /// ([`Scoper::syntax_use`])
    use_at_fault: Option<ScopeError>,
    /// a refusal that the plug-in of the use in hand was told and may not drop ([`crate::plugin::Refusal::sticks`])
    sticks: Option<ScopeError>,
    /// the leaves of the header's `use` lines, in order ([`Scoper::unused_leaves`])
    leaves: Vec<HeaderLeaf>,
    uses: Uses,
    /// [`Scoper::reading_on`]
    reads_on: bool,
    /// [`Scoper::passing_over_what_is_known`]: the words that have been read. `None`: nothing is passed over, as from the first `use` line in the body on
    known: Option<TextSet<&'a str>>,
    passed_over: bool,
    /// how many calls of tactics have been read
    calls_read: usize,
    /// [`Scoper::may_have_read_less`]
    refused_a_grouping: bool,
    /// [`Scoper::refused_a_line`]
    refused_a_line: bool,
    /// A reading that elaborates nothing is reading a probe's contents, and not a term that a plug-in has asked for inside them ([`Scoper::reading_on`],
    /// [`Scoper::a_probes_contents`]): [`Scoper::passes_a_grouping`] goes by it.
    passes_unknown_members: bool,
    /// a probe's contents are being read ([`Scoper::a_probes_contents`]), or the words below a `*`
    in_a_probe: bool,
    /// in a reading that goes on: the refusals that it has gone on past, in order, less those that a plug-in has been told of
    /// ([`Scoper::syntax_term`])
    refusals_passed: Vec<ScopeError>,
    /// it has gone on past some refusal ([`Scoper::has_gone_on`])
    went_on: bool,
    /// it has met a limit, perhaps one that a plug-in was told of and dropped ([`Scoper::met_a_limit`])
    at_a_limit: bool,
    /// in a reading that goes on: some plug-in was found at fault ([`Scoper::syntax_use`]), so it goes on past nothing more
    a_plugin_was_at_fault: bool,
    /// the text's line map, for what is lexed after the text was: its owner's
    /// ([`Scoper::with_lines`]), or else made when the first term inside a body is read
    lines: (
        Option<&'a crate::span::LineMap>,
        std::cell::OnceCell<crate::span::LineMap>,
    ),
    /// the operator-shaped names in scope, indexed for mixfix resolution as they are bound and
    /// unbound (module `optable`); every structure above that binds names reports to it
    ops: OpIndex,
    /// how many steps the last walk over every operator spelling was charged ([`Scoper::check_all_ops`])
    ops_walked: u64,
    /// how many sequence items have been read since the last walk
    ops_read: u64,
    /// how many steps all the walks have been charged
    #[cfg(test)]
    pub(crate) ops_walked_in_all: u64,
    /// how many walks there have been
    #[cfg(test)]
    pub(crate) ops_walks: u64,
    /// how many parameters of the enclosing blocks [`Scoper::opened_here`] has compared in all, while it searched for a parameter's place
    #[cfg(test)]
    pub(crate) places_compared: std::cell::Cell<u64>,
}

/// What [`Scoper::plant`] does. The first three are honest events, reported as they should be.
#[cfg(test)]
#[derive(Clone, Copy)]
pub(crate) enum OpsFault {
    /// the innermost block binds the operator
    BlockBinds,
    /// a local binds the operator
    LocalBinds,
    /// the innermost local leaves
    LocalLeaves,
    /// the index is told that a block's binding of the operator is gone, and it is not
    IndexForgets,
    /// the index is told that a block binds the operator, and none does
    IndexInvents,
    /// the index loses a block's binding of the operator, with no event on that spelling
    IndexForgetsUntold,
    /// the index has the operator's innermost local in another slot, with no event
    AnotherSlot,
    /// the operator is taken out of a part map's list under one of its keys, with no event
    Unlisted(OpsKey),
    /// the operator is put into a part map's list under one of its keys, with no event
    Listed(OpsKey),
    /// the innermost block binds `◌⊗◌` and does not report it
    LayerDoesNotReport,
}

#[cfg(test)]
impl OpsFault {
    /// The operator that the events and faults are about: two name parts, the first after a hole.
    pub(crate) const OPERATOR: &str = "◌⊕◌⊖◌";
}

/// A list of the part maps that holds an operator, or must not.
#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum OpsKey {
    /// `by_part`, under its first name part
    FirstPart,
    /// `by_part`, under its last name part
    LastPart,
    /// `led` if it begins with a hole, else `nud`, under its first name part
    Role,
    /// the other of `led` and `nud`, which must never hold it
    OtherRole,
    /// `by_skeleton`
    Skeleton,
}

/// How many steps [`Scoper::check_all_ops`] may be charged for each sequence item read. It is 16 with
/// debug assertions, which antt's tests are built with, so that the walk runs more often there.
pub(crate) const OPS_CHECK_SHARE: u64 = if cfg!(debug_assertions) { 16 } else { 1 };

/// The current group's arena, to read (a field path, so that other fields stay free to borrow).
macro_rules! ast {
    ($s:expr) => {
        $s.group
            .as_ref()
            .expect("a node is read inside a group")
            .raw_ast_ref()
    };
}

/// `e` arose inside a λ, a `let` or a `do` block that ends a sequence. If it refuses a name part for
/// which no operator is open there, the part may have been meant for an operator begun before the
/// sequence's end (`if λ x. x then a else b`): say so, once. (Out of line: its caller recurses as deep as the text nests.)
#[cold]
#[inline(never)]
fn noting_how_far_a_tail_reaches(mut e: ScopeError) -> ScopeError {
    use crate::matter::scope::{Finding, Note};
    use crate::matter::{Added, Matter};
    let refuses_a_part = matches!(e.message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::PartCannotStandHere { .. }));
    let said = (e.message.added().iter()).any(|added| {
        matches!(
            added,
            Added::NotedByTheScopeChecker {
                note: Note::ATailReachesAsFarRightAsItCan
            }
        )
    });
    if refuses_a_part && !said {
        found::noting(&mut e.message, Note::ATailReachesAsFarRightAsItCan);
    }
    e
}

/// A map from names (qualifiers, or modules' names as the lines spell them) to modules' tables. Only
/// [`NamedTables::enter`] and [`NamedTables::remove`] write it, and keep an index by module, so that [`NamedTables::of_module`] needs no walk of the map.
#[derive(Default)]
pub(crate) struct NamedTables {
    tables: TextMap<String, Arc<ModuleExports>>,
    /// for each module with tables here, the least name among theirs
    least_of: TextMap<String, String>,
}

impl NamedTables {
    pub(crate) fn get(&self, name: &Unmarked<'_>) -> Option<&Arc<ModuleExports>> {
        self.tables.get(name.characters())
    }

    pub(crate) fn has(&self, name: &Unmarked<'_>) -> bool {
        self.tables.contains_key(name.characters())
    }

    /// Whether `look` holds of some table, given with the characters of its name.
    pub(crate) fn any(&self, look: impl Fn(&str, &Arc<ModuleExports>) -> bool) -> bool {
        self.tables.any(|name, table| look(name, table))
    }

    /// In the order of the names.
    pub(crate) fn sorted(&self) -> impl Iterator<Item = (Unmarked<'_>, &Arc<ModuleExports>)> {
        (self.tables.sorted()).map(|(name, table)| (Unmarked::of(name), table))
    }

    /// [`Self::sorted`], each name as a string: for the words of a message.
    pub(crate) fn in_words(&self) -> impl Iterator<Item = (&str, &Arc<ModuleExports>)> {
        (self.tables.sorted()).map(|(name, table)| (name.as_str(), table))
    }

    /// [`Self::in_words`], less the named blocks.
    pub(crate) fn of_files(&self) -> impl Iterator<Item = (&str, &Arc<ModuleExports>)> {
        self.in_words().filter(|(_, table)| table.block_in == 0)
    }

    pub(crate) fn enter(&mut self, name: &Unmarked<'_>, table: Arc<ModuleExports>) {
        let name = name.characters();
        let module = table.module.clone();
        // (the module that it stood for may have lost its least or only name)
        if let Some(was) = self.tables.insert(name.to_string(), table)
            && was.module != module
        {
            self.lost_a_name(&was.module);
        }
        match self.least_of.get_mut(&module) {
            Some(least) if name < least.as_str() => *least = name.to_string(),
            Some(_) => {}
            None => {
                self.least_of.insert(module, name.to_string());
            }
        }
    }

    pub(crate) fn remove(&mut self, name: &Unmarked<'_>) {
        if let Some(was) = self.tables.remove(name.characters()) {
            self.lost_a_name(&was.module);
        }
    }

    fn lost_a_name(&mut self, module: &str) {
        match self.tables.least(|_, e| e.module == module) {
            Some((least, _)) => self.least_of.insert(module.to_string(), least.clone()),
            None => self.least_of.remove(module),
        };
    }

    /// The least name under which a table of `module` stands, and that table.
    pub(crate) fn of_module(&self, module: &str) -> Option<(Unmarked<'_>, &Arc<ModuleExports>)> {
        let least = self.least_of.get(module)?;
        Some((Unmarked::of(least), self.tables.get(least)?))
    }
}

/// The current group, to call a former on (a field path, as `ast!`: [`Scoper::group_mut`]
/// borrows all of the scope checker).
macro_rules! grp {
    ($s:expr) => {
        $s.group.as_mut().expect("a node is made inside a group")
    };
}

// (a macro reaches only the modules that are declared after it)
mod binding;
mod blocks;
mod decls;
mod expr;
mod guests;
mod header;
mod imports;
mod members;
mod open;
mod operands;
mod ops;
mod paths;
mod patterns;
mod plain_names;
mod tactic_calls;
use tactic_calls::ReadSoFar;

impl<'a, 't> Scoper<'a, 't> {
    /// The scoper probes `stack` (the calling thread's budget, as `antt_terms::with_large_stack` hands it
    /// to the session) while descending: text nested deeper than the thread can follow is refused with
    /// a located `ResourceLimit` error, and does not overflow the stack.
    pub fn new(
        src: &'a str,
        toks: &'a Tokens,
        cst: &'a Cst,
        file: FileId,
        globals: &'a mut GlobalTable,
        stack: antt_terms::StackBudget,
    ) -> Scoper<'a, 't> {
        let mut s = Scoper {
            src,
            toks,
            cst,
            whole: cst,
            bound_in_the_file: Default::default(),
            missed: Vec::new(),
            free_names: None,
            file,
            globals: Looked::new(globals),
            available: Arc::new(LoadedModules::default()),
            mentioned: None,
            mod_lines: None,
            read_once: false,
            mod_lines_for_the_leaves: None,
            mounts: Default::default(),
            asked_outside: Default::default(),
            waits_on: None,
            leaf_brought: (false, false),
            hidden: Hiddens::default(),
            signatures: Vec::new(),
            around: Vec::new(),
            aside: Vec::new(),
            left_sides: Vec::new(),
            opens_in_a_clause: Default::default(),
            in_hand: Default::default(),
            blocks_unfold: Default::default(),
            asked: Asked::default(),
            private_globals: Set::new(),
            unfoldable_globals: Set::new(),
            definitions: Default::default(),
            stated: Default::default(),
            in_unfoldable: false,
            globs: Vec::new(),
            refused_leaves: Vec::new(),
            names_of_refused_leaves: Vec::new(),
            globs_read: Vec::new(),
            covered_on_the_way: Default::default(),
            covered_by_the_walk: Default::default(),
            stopped_at_one_of_two: Default::default(),
            passed_by: Vec::new(),
            children_passed_by: Vec::new(),
            no_module_has: Default::default(),
            members_known: Default::default(),
            may_unfold: Set::new(),
            taken_from: Default::default(),
            waiting_lines: Vec::new(),
            empty_groups: Vec::new(),
            empty_groups_refused: Vec::new(),
            in_the_body: false,
            lines_of: HEADER,
            in_force: Default::default(),
            shares_names: false,
            made_rows: Vec::new(),
            head_of_a_line: None,
            named: Default::default(),
            came_by_a_private_row: Default::default(),
            brings_nothing: false,
            from_private_rows: Vec::new(),
            instances_above: Vec::new(),
            parameters_of: Default::default(),
            leaves_by_name: Default::default(),
            views: Default::default(),
            children: Vec::new(),
            children_named: Default::default(),
            given_children: Vec::new(),
            not_at_hand: Vec::new(),
            libraries: None,
            heads: Default::default(),
            read_as_libraries: Vec::new(),
            behind_package: Vec::new(),
            stack,
            in_private: false,
            absent: Vec::new(),
            private_links: Vec::new(),
            homes: Default::default(),
            module_name: None,
            keeps_its_imports: false,
            modules_begun: Vec::new(),
            frames: Frames::default(),
            opened: Vec::new(),
            opened_alone: Vec::new(),
            operator_parts: Vec::new(),
            opened_names: Set::new(),
            opened_values: Set::new(),
            locals: Locals::default(),
            pending: Pendings::default(),
            levels: Vec::new(),
            level_places: TextMap::default(),
            lent_levels: &[],
            tactics_refused: Vec::new(),
            held_as: None,
            bounds_read: Default::default(),
            modules: Vec::new(),
            next_module: 0,
            pattern_mode: false,
            names_may_be_lent: None,
            a_star_was_told: false,
            a_word_with_no_numeral: None,
            anothers_option: None,
            a_word_left_behind: None,
            may_lift: false,
            behind_a_block: Default::default(),
            in_a_do_block: false,
            lift_from: (0, 0),
            lifts: Vec::new(),
            qualified: Default::default(),
            in_mutual: false,
            skip_fresh: false,
            declared_again: std::cell::Cell::new(None),
            labels_before_as: Vec::new(),
            header_told: true,
            brought: Vec::new(),
            rebound: Vec::new(),
            bound: Default::default(),
            patterns_read: Vec::new(),
            if_unused: Vec::new(),
            marked: Default::default(),
            marked_here: Default::default(),
            noted_by_a_telescope: Vec::new(),
            offering_an_open: false,
            last_listed: None,
            resolutions: Vec::new(),
            errors: Vec::new(),
            builder: crate::build::Builder::alone(antt_terms::StackBudget::UNLIMITED),
            group: None,
            plugins: crate::plugin::Plugins::default(),
            handed: Vec::new(),
            behind: Default::default(),
            names_alone: Vec::new(),
            syntax: Vec::new(),
            uses_at_work: 0,
            uses_met: 0,
            use_at_fault: None,
            sticks: None,
            leaves: Vec::new(),
            uses: Uses::default(),
            reads_on: false,
            known: None,
            passed_over: false,
            calls_read: 0,
            refused_a_grouping: false,
            refused_a_line: false,
            passes_unknown_members: false,
            in_a_probe: false,
            refusals_passed: Vec::new(),
            went_on: false,
            at_a_limit: false,
            a_plugin_was_at_fault: false,
            lines: Default::default(),
            ops: OpIndex::default(),
            ops_walked: 0,
            ops_read: 0,
            #[cfg(test)]
            ops_walked_in_all: 0,
            #[cfg(test)]
            ops_walks: 0,
            #[cfg(test)]
            places_compared: Default::default(),
        };
        for _ in [HEADER, FILE] {
            s.frames.push(Frame::default(), &mut s.ops);
        }
        s
    }

    /// The resolution table, sorted by occurrence (then site and item, so that equal rows are adjacent
    /// and the dedup is total).
    pub fn finish(mut self) -> Vec<Resolution> {
        self.resolutions.sort_by_key(|r| {
            (
                r.occurrence.start,
                r.occurrence.end,
                r.site.file.0,
                r.site.span.start,
                r.site.span.end,
                r.item,
            )
        });
        self.resolutions.dedup();
        self.resolutions
    }

    /// A name the session makes visible unqualified. One that `Prim` defines comes as the prelude's,
    /// unasked, and yields to another module's import; any other counts as asked for. Nothing is
    /// checked here: two such imports of one spelling make it ambiguous on use unless all are
    /// constructors. A file declaration of that spelling shadows it. (An `import` line's `using` items
    /// are checked and entered by `import_decl`.)
    pub fn import(&mut self, i: Import) {
        let came = match self.globals.file_of(i.global) == crate::session::PRIM_FILE {
            true => Came::Unasked,
            false => Came::Asked,
        };
        let looks = self.globals.looks();
        let data_type_of = |g: GlobalId| match looks.get(g).kind {
            GlobalKind::Con { sort } => Some(sort),
            _ => None,
        };
        (self.frames.lines_mut(HEADER).imports).enter(i, came, &data_type_of, &mut self.ops);
    }

    /// What the prelude, the session and the header's lines have brought.
    fn header(&self) -> &Lines<'a> {
        &self.frames[HEADER].lines
    }

    fn lines_in_hand(&self) -> &Lines<'a> {
        &self.frames[self.lines_of].lines
    }

    /// The rows that lines have made for the table of the scope in hand. Below the header only a `pub` line makes a row of the file's.
    fn rows(&self) -> impl Iterator<Item = &Import> {
        self.rows_of(self.frames.scope())
    }

    fn rows_of(&self, scope: usize) -> impl Iterator<Item = &Import> {
        let file = scope == FILE;
        let own = self.frames[scope].lines.used.iter();
        (self.header().used.iter().filter(move |_| file))
            .chain(own.filter(move |it| it.public || !file))
    }

    /// Those that denote modules.
    fn module_rows(&self) -> impl Iterator<Item = &ModuleRow> {
        let (scope, file) = (self.frames.scope(), self.frames.join_the_file());
        (self.header().used_modules.iter().filter(move |_| file))
            .chain(&self.frames[scope].lines.used_modules)
    }

    /// The modules this file's `import`s may name. A reason in it is words alone, and is told as such ([`WhyNot::InWords`]): whoever has it as data calls [`Scoper::with_loaded`].
    pub fn with_modules(self, available: Arc<Available>) -> Self {
