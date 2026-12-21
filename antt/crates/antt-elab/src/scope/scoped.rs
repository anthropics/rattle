// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the scope checker hands on, group by group, and to whom ([`Admit`]).

use super::*;

/// An anonymous parametrized block the group stands in.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct ModuleId(pub u32);

impl ModuleId {
    /// The number of a `module` line's block. `Builder::module_group` never gives it.
    pub const OF_THE_LINE: ModuleId = ModuleId(u32::MAX);

    pub(crate) fn is_named(self) -> bool {
        self.0 >= antt_tree::rows::Block::NAMED && self.0 < u32::MAX - 1
    }
}

/// A declaration group ready for elaboration, with its own term arena. It, its kind and a clause are compared and
/// printed by loops (`scope/nested.rs`).
pub struct Scoped {
    pub ast: Ast,
    pub kind: ScopedKind,
    /// not marked `pub`: its names are for its module and the modules below it. Each member of a `mutual` block says
    /// so for itself; for the block's wrapper, which takes no `pub`, it is always `false` (`Scoper::marks`).
    pub private: bool,
    /// `opaque` and the `unfolding` line as written on a function's signature; the default (neither) on every other kind
    /// of group
    pub sealing: Sealing,
    /// level parameter names in scope for it (enclosing modules' first)
    pub levels: Vec<TokIx>,
    /// the enclosing `module _` blocks, outermost first, each with its telescope scoped into
    /// this group's arena — the leading local context of every term below (spec §4.12) — and the
    /// number of level parameters it declares (the leading ones of `levels`, in the same order).
    /// Two groups share exactly the parameters of the modules they have in common.
    pub modules: Vec<(ModuleId, Vec<Binder>, u32)>,
    /// fixities declared for the group's names in their block (exported with the names)
    pub fixities: Vec<(TokIx, Fixity)>,
    /// the names that `open` lines above the group brought and that are in force where it stands: a text about the group writes
    /// such a field by its name, unless the line was refused: the reader binds such a name, so it is listed, and it only hides what is
    /// spelled like it. And the operators among the parameters and the definitions of the blocks around it.
    /// Empty for a `where`-bound function's group, whose clause's group lists them, and for a group
    /// that is handed over as data
    pub opened: Vec<OpenedHere>,
}

/// Whether `message` refuses a text for an operator whose fixity an `open` line of a `where` block did not bring, or for a name that an `open` line of a record may bring.
pub(crate) fn left_unparsed(message: &crate::message::Message) -> bool {
    use crate::matter::{Matter, scope::Finding};
    matches!(message.matter(), Some(Matter::Scope(found)) if matches!(**found, Finding::RecordOfAnOpenIsNotTold { .. } | Finding::RecordOfAnOpenedFieldIsNotTold))
}

/// Operators, each with its fixity if it has one ([`Admit::operators`]).
pub(super) type WithFixities<T> = Vec<(T, Option<Fixity>)>;

/// A name that an `open` line brought ([`Scoped::opened`]). Or a parameter or a definition of the enclosing `module _` blocks that is an operator
/// and can be used in operator form where the group stands: then `head` is that, there are no `labels`, and there is no `field`. Or, likewise but no `operator`, the names by which a host's
/// text writes a definition or a variable ([`crate::session::entry::GuestScope`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedHere {
    pub name: String,
    /// the head of the opened value; or the operator itself; of a refused line, the row that stands for its value
    pub head: OpenedFrom,
    /// the labels of the opened value's projections, in order, and then the field's
    pub labels: Vec<String>,
    /// For a path that a host lends: the parameter of the blocks that its first name means, counted as in `head`. None if that name means no parameter.
    pub through: Option<u32>,
    /// the field's entry (its projection function `R.f`); of a line that the scope checker refused, the row that stands for its value. A label of a
    /// record type with no name has no entry, nor has a name whose line was not typed
    pub field: Option<GlobalId>,
    /// the name is an operator's, and can be used in operator form where the group stands: a fixity for it is in force or it
    /// needs none, and it shares no name part with another operator of the file or of its imports
    pub operator: bool,
    /// the fixity that is in force for the name where the group stands, if one is
    pub fixity: Option<Fixity>,
    /// The group's own text binds this spelling (`Declared::rebinds`): the field is never printed by it, yet an unnamed binder still
    /// may not take it, if it is a [`OpenedHere::spelling`]. Set by the session when it admits the group; `false` as the scope checker hands the list over. (It says nothing of an
    /// operator of the blocks' own, which is written by its own name in any case.)
    pub bound_in_the_group: bool,
    /// a host lends it to some term of the group ([`crate::ast::Guest::lent`])
    pub lent: bool,
    /// how many of the group's blocks stand around its line: their parameters do not see the name
    pub under: u32,
}

impl OpenedHere {
    /// The name stands for a field: an `open` line brought it, or a host lends it as a path. Or a `use` line brought it ([`OpenedFrom::Used`], [`OpenedFrom::UsedBehind`]).
    pub fn by_an_open(&self) -> bool {
        !self.labels.is_empty()
            || matches!(self.head, OpenedFrom::Used(..) | OpenedFrom::UsedBehind(_))
    }

    /// The name, for whoever asks what a spelling means at the place. None for a qualifier of the header, of which the header is asked: it is listed only
    /// while some path behind it passes terms, and a checked file is not held to that.
    pub(crate) fn spelling(&self) -> Option<&str> {
        match &self.head {
            OpenedFrom::UsedBehind(all) if all.of_the_header => None,
            _ if self.name.is_empty() => None,
            _ => Some(&self.name),
        }
    }

    /// `all` in the parameters of the block number `k`: a name from further in is taken, and nothing is written by it. `None`: there is none.
    pub(crate) fn above(all: &[OpenedHere], k: usize) -> Option<Arc<[OpenedHere]>> {
        let (here, further_in): (Vec<_>, Vec<_>) = all.iter().partition(|o| o.under as usize <= k);
        let taken = |o: &OpenedHere, name: &str| OpenedHere {
            name: name.to_string(),
            head: OpenedFrom::UsedBehind(Default::default()),
            labels: Vec::new(),
            field: None,
            operator: false,
            ..o.clone()
        };
        let each = |o: &&OpenedHere| Vec::from_iter(o.spellings().map(|name| taken(o, name)));
        let taken = further_in.iter().flat_map(each);
        (!further_in.is_empty()).then(|| here.into_iter().cloned().chain(taken).collect())
    }

    /// [`Self::spelling`]; of an entry with no name, the names that it lists.
    pub(crate) fn spellings(&self) -> impl Iterator<Item = &str> {
        let listed = match &self.head {
            OpenedFrom::UsedBehind(all) if self.name.is_empty() => &all.paths[..],
            _ => &[],
        };
        (self.spelling().into_iter()).chain(listed.iter().map(|it| &*it.1))
    }
}

/// The head of a value that an `open` line opened, or an operator of the blocks' own ([`OpenedHere`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenedFrom {
    /// a parameter of the enclosing `module _` blocks, counted from the first of the outermost
    Parameter(u32),
    Global(GlobalId),
    /// an item that a `use` line among the declarations brought, or one that passes terms
    Used(GlobalId, Passes),
    /// the items behind a module's name that such a line brought, or those of them that pass terms
    UsedBehind(Arc<UsedBehind>),
    /// a variable that a host lends behind a name, or whatever it lends behind a variable's, or lends or brings under a name of the prelude's
    Lent,
}

impl OpenedFrom {
    /// The rows that list the arguments which it passes.
    pub(crate) fn lines(&self) -> Vec<GlobalId> {
        match self {
            OpenedFrom::Used(_, passes) => passes.rows().map(GlobalId).collect(),
            OpenedFrom::UsedBehind(all) => all.lines.clone(),
            _ => Vec::new(),
        }
    }
}

/// Paths, each with its item and what it passes, in the order of the items. The groups in the line's scope share it.
#[derive(Debug, Default)]
pub struct UsedBehind {
    pub(crate) paths: Vec<(GlobalId, String, Passes)>,
    /// [`OpenedFrom::lines`], each once
    pub(crate) lines: Vec<GlobalId>,
    /// the line was read with the header, and not where declarations are read; or the name is a named block's
    pub(crate) of_the_header: bool,
    /// what stands for them in a group's key
    pub(crate) in_a_key: std::sync::OnceLock<antt_text::hash::Digest>,
}

impl PartialEq for UsedBehind {
    fn eq(&self, other: &UsedBehind) -> bool {
        std::ptr::eq(self, other)
            || (self.of_the_header, &self.paths) == (other.of_the_header, &other.paths)
    }
}

impl Eq for UsedBehind {}

/// How a dotted name begins that is read by what a host lends ([`Scoper::lent_as`]).
pub(crate) struct LentAs<'s, 't> {
    /// how many names of the text the paths read; together they mean `means` with the projections `fields`
    pub read: usize,
    pub means: Lent<'t>,
    pub fields: &'s [String],
    /// how many of those lead to `means`: fewer than `read` where the last path only adds fields to the thing that it stands behind
    pub(super) reached: usize,
    /// how many names came before one that is also a member of the type reached so far, if one did
    pub a_member: Option<usize>,
}

/// What a function's signature says of unfolding (spec §4.14).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Sealing {
    /// it is abstract: it equals its body only where a declaration unfolds it. In text every definition is, unless it is
    /// marked `abbrev`; then it has no symbol of its own, and unfolds wherever all that its line names does (with
    /// no line, everywhere). A group that is handed over as data is abstract only if its maker says so
    /// (`crate::build::Group::set_abstract`)
    pub opaque: bool,
    /// marked `unfoldable`: whoever can name it may unfold it. Any other abstract definition is unfolded in its own module
    /// and the modules below it alone
    pub unfoldable: bool,
    /// the definitions named on the `unfolding` line under its signature, each with the place of its name, and then those on the lines of the
    /// `module _` blocks around it (`Scoper::with_the_blocks_lines` has their places): the body, and not the type, is elaborated with them unfolded
    pub unfolding: Vec<(Span, GlobalId)>,
    /// it is an `axiom`: a signature with no clause, which is admitted by its type alone and which
    /// nothing can unfold. It is then `opaque`, not `unfoldable`, and unfolds nothing
    pub axiom: bool,
    /// nobody would edit it, so antt spares two of the runs that add advice to a refusal
    /// (`crate::build::Group::no_unfolding_help` says which). Always false for a group that is read from a text
    pub no_help: bool,
    /// marked `pattern`: its name may head a pattern
    pub pattern: bool,
    /// marked `instance`. The one mark that a member of a `mutual` block or a `where`-bound function has for itself
    pub instance: bool,
    /// `unfolding K = (f, g)`: it declares its symbol alone, and takes nothing of its blocks; its type is a blank ([`crate::build::Group::bundle`])
    pub bundle: bool,
}

impl Sealing {
    /// Of the row of a function's group.
    pub(crate) fn kind(&self) -> GlobalKind {
        match self.bundle {
            true => GlobalKind::Bundle,
            false => GlobalKind::Def,
        }
    }

    /// `pattern` and `instance`
    pub(crate) fn marks(&self) -> (bool, bool) {
        (self.pattern, self.instance)
    }

    /// Whether it says more than `instance`.
    pub(crate) fn speaks_of_a_body(&self) -> bool {
        let instance = self.instance;
        *self
            != Sealing {
                instance,
                ..Sealing::default()
            }
    }

    /// True for an `abbrev` with no `unfolding` line, which unfolds everywhere. Ask it only of a function's or a
    /// `mutual` block's own `Sealing`: every other group, and each member of a block, has the default, which also answers
    /// true.
    pub fn everywhere(&self) -> bool {
        !self.opaque && self.unfolding.is_empty()
    }
}

#[derive(Clone)]
pub enum ScopedKind {
    /// a signature and the clauses that followed it
    Function {
        name: TokIx,
        ty: TmRef,
        clauses: Vec<Clause>,
    },
    Data(DataDecl),
    Record(RecordDecl),
    /// the members were scoped with each other's names visible as siblings
    Mutual(Vec<Scoped>),
    /// an `open t use {…}`: the session checks that the opened value `openee` (scoped at the open's own depth, in this group's arena) is of a
    /// record type which has the fields; `names` is the list, which has at least one name. Under the
    /// first a failure is reported where nothing is defined. With `defines` (a value that is more than a variable or a
    /// definition with projections) the group admits the value as a definition under that name, which no text can write: it has the type
    /// that the value synthesizes, and unfolds everywhere. Without, nothing is admitted
    ///
    /// `record`: the declared record that a front end says the value is of. A text says none
    Open {
        record: Option<GlobalId>,
        openee: TmRef,
        names: Vec<OpenedName>,
        defines: Option<TokIx>,
    },
    /// a `ruleset S = L`: nothing for the kernel — the session reads the members off `list`, a rewriting form's list
    /// scoped like any expression, and enters them in `S`'s row
    Ruleset {
        name: TokIx,
        list: TmRef,
    },
}

/// One name of an `open`'s list: `f`, or `f as h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedName {
    /// the fields of the groups that it stands in, outermost first
    pub under: std::sync::Arc<[TokIx]>,
    /// the field's name in its record
    pub field: TokIx,
    /// the name that the field gets where the `open` stands: the same token where there is no `as`
    pub name: TokIx,
    /// What [`Admit::fields_ahead`] said of it, which the declaration's own check must find too. `None`: nothing was said, or the name needs no fixity from its field.
    pub(crate) ahead: Option<RowOpened>,
}

/// [`FieldOpened::row`] and [`FieldOpened::fixity`].
pub(crate) type RowOpened = (Option<GlobalId>, Option<Fixity>);

/// The field that a name of an `open`'s list names, as the value's type says.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FieldOpened {
    /// the field's row, which has its fixity; none for a label of a record type with no name
    pub row: Option<GlobalId>,
    /// The labels of the projections by which the kernel comes to the field from the head of the value, for prints. They are more than the text writes where a
    /// record opens a field. Empty: go by the text. For the `*` of a record's own line: the one name under which the field comes.
    pub labels: Vec<String>,
    /// the fixity that a record on the way declares for the name under which it lists the field; it goes before the row's
    pub fixity: Option<Fixity>,
}

impl From<RowOpened> for FieldOpened {
    fn from((row, fixity): RowOpened) -> FieldOpened {
        let labels = Vec::new();
        FieldOpened {
            row,
            labels,
            fixity,
        }
    }
}

/// One for each name of an `open`'s list ([`Admit::fields_of_the_open`]).
pub type FieldsOpened = Vec<FieldOpened>;

#[derive(Clone)]
pub struct Clause {
    pub span: Span,
    pub lhs: ClauseLhs,
    pub body: TmRef,
    /// `where`-bound groups in order, scoped with this clause's pattern variables as extra
    /// leading locals; each is visible to the later ones and to `body` as `Head::Where`. The block's `open` lines stand among them
    pub where_: Vec<Scoped>,
}

/// The groups in its `where` block, and those in theirs, are freed by a loop, as [`crate::ast::Pat`] is
/// and for the same reason.
impl Drop for Clause {
    fn drop(&mut self) {
        let mut todo = std::mem::take(&mut self.where_);
        while let Some(mut g) = todo.pop() {
            match &mut g.kind {
                ScopedKind::Function { clauses, .. } => {
                    (clauses.iter_mut()).for_each(|c| todo.append(&mut c.where_));
                }
                ScopedKind::Mutual(members) => todo.append(members),
                ScopedKind::Data(_)
                | ScopedKind::Record(_)
                | ScopedKind::Open { .. }
                | ScopedKind::Ruleset { .. } => {}
            }
        }
    }
}

/// Copied by a loop, as [`crate::ast::Pat`] is. The derived `Clone` recurses as deep as `where` blocks
/// nest, and a front end may copy what it has built on a thread with little stack.
impl Clone for Scoped {
    fn clone(&self) -> Scoped {
        enum Step<'a> {
            Down(&'a Scoped),
            Up(&'a Scoped),
        }
        use Step::{Down, Up};
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        while let Some(step) = todo.pop() {
            let g = match step {
                Down(g) => {
                    todo.push(Up(g));
                    todo.extend(g.below().rev().map(Down));
                    continue;
                }
                Up(g) => g,
            };
            // (the copies of the groups below it, in their order)
            let mut below = done.split_off(done.len() - g.below().count()).into_iter();
            let kind = match &g.kind {
                ScopedKind::Function { name, ty, clauses } => ScopedKind::Function {
                    name: *name,
                    ty: *ty,
                    clauses: (clauses.iter())
                        .map(|c| Clause {
                            span: c.span,
                            lhs: c.lhs.clone(),
                            body: c.body,
                            where_: below.by_ref().take(c.where_.len()).collect(),
                        })
                        .collect(),
                },
                ScopedKind::Mutual(_) => ScopedKind::Mutual(below.collect()),
                ScopedKind::Data(d) => ScopedKind::Data(d.clone()),
                ScopedKind::Record(r) => ScopedKind::Record(r.clone()),
                ScopedKind::Open {
                    record,
                    openee,
                    names,
                    defines,
                } => ScopedKind::Open {
                    record: *record,
                    openee: *openee,
                    names: names.clone(),
                    defines: *defines,
                },
                &ScopedKind::Ruleset { name, list } => ScopedKind::Ruleset { name, list },
            };
            done.push(Scoped {
                ast: g.ast.clone(),
                kind,
                private: g.private,
                sealing: g.sealing.clone(),
                levels: g.levels.clone(),
                modules: g.modules.clone(),
                fixities: g.fixities.clone(),
                opened: g.opened.clone(),
            });
        }
        done.pop().expect("the root's copy")
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClauseLhs {
    /// `f = e`
    Alias,
    /// `f p̄ = e` / `x ⊕ y = e`: one pattern per argument place, left to right (for an operator,
    /// its holes first, then any further arguments); the spans of `f`'s name parts as written
    Patterns {
        pats: Vec<ArgPat>,
        head_parts: Vec<Span>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataDecl {
    pub name: TokIx,
    pub params: Vec<Binder>,
    /// the type after the colon: indices then `Type ℓ`
    pub ty: TmRef,
    pub cons: Vec<ConDecl>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConDecl {
    /// several names sharing one type
    pub names: Vec<TokIx>,
    /// scoped under the parameters, with the declaration's (and a mutual block's) sorts and the
    /// constructors declared before it visible as `Head::Sibling`, except where other types' constructors are meant
    pub ty: TmRef,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordDecl {
    pub name: TokIx,
    pub params: Vec<Binder>,
    pub ty: TmRef,
    /// each field's type binds the earlier fields
    pub fields: Vec<(TokIx, TmRef)>,
    /// per field: the token that binds it in the later fields' types: its label's own, unless `as` parts the two
    pub field_binders: Vec<TokIx>,
    /// per field: the fixity the body declared for it, if any
    pub field_fixities: Vec<Option<Fixity>>,
    /// per field: whether it is marked `pub`
    pub field_public: Vec<bool>,
    /// per field: the `open` line under it
    pub field_opened: Vec<Option<FieldLine>>,
}

/// The `open` line under a field of a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldLine {
    pub public: bool,
    /// its list; none for `*`
    pub names: Vec<OpenedName>,
    /// for each of those names, the fixity that the record's body declares
    pub fixities: Vec<Option<Fixity>>,
    /// For `*`, as [`OpenedName::ahead`]: the place of the `*`, and the row of the first field that it brings, which tells the record.
    pub(crate) ahead: Option<(Span, Option<GlobalId>)>,
}

impl RecordDecl {
    /// [`GlobalKind::Field`]'s `opened`, of the field `k`.
    pub fn opened(&self, k: usize) -> Option<bool> {
        Some(self.field_opened.get(k)?.as_ref()?.public)
    }

    /// The names that the `open` lines list.
    pub fn listed(&self) -> impl Iterator<Item = &OpenedName> {
        (self.field_opened.iter().flatten()).flat_map(|line| &line.names)
    }
}

/// Token text and spans, for a session naming the globals it creates.
#[derive(Copy, Clone)]
pub struct Toks<'a> {
    src: &'a str,
