// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Scope checking: named syntax ([`crate::ast`]) to kernel terms ([`antt_terms::syntax`]).
//! Resolves local binders and record-telescope fields to de Bruijn indices, level parameter
//! names to positions, and remaining names to the items declared earlier in the file
//! ([`Declared`]: prepared, not yet checked) or already published in [`Globals`]; anything else
//! is [`FrontErrorKind::UnboundName`]. This is where "a definition mentioning itself or a later
//! name" fails: neither is declared yet.
//!
//! Nothing here is trusted: the kernel re-checks scoping (indices, `DefId`s, level arity) on
//! the terms this produces.

use crate::ast::{BinderSort, Raw, RawLevel, Span};
use crate::hashed::TextMap;
use crate::lexer::line_col;
use crate::{FrontError, FrontErrorKind};
use antt_terms::Globals;
use antt_terms::globals::DataName;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DefId, Ix, Lit, MetaId, RecordId, SortRef, Terms, Tm, TmId};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::rc::Rc;

/// The names bound around the term being resolved, innermost last, with an index from each
/// name to the depths of its bindings — so that resolving a name, with a mark or without, is one hash
/// lookup rather than a scan of every enclosing binder (a record type or Σ with n components resolves
/// its later component types under n binders, and a scan made that quadratic).
#[derive(Default)]
struct Locals {
    /// `None`: an anonymous binder, `_`, to which nothing refers
    names: Vec<Option<Rc<str>>>,
    /// The depths at which each bound name is bound, innermost last. Anonymous binders are on the
    /// stack but never here.
    index: TextMap<Rc<str>, Vec<u32>>,
}

impl Locals {
    fn from_names(names: Vec<String>) -> Locals {
        let mut l = Locals::default();
        for x in names {
            l.push(&x);
        }
        l
    }

    fn len(&self) -> usize {
        self.names.len()
    }

    fn push(&mut self, x: &str) {
        match x {
            "_" => self.names.push(None),
            _ => self.push_label(x),
        }
    }

    /// A label of a record type, a declared record's field, or a sort of the declaration that is being read: it binds whatever its spelling, `_` too
    /// (docs/listing.md, "What a name means in core text").
    fn push_label(&mut self, x: &str) {
        let x: Rc<str> = Rc::from(x);
        let depth = self.names.len() as u32;
        self.index.entry(x.clone()).or_default().push(depth);
        self.names.push(Some(x));
    }

    fn pop(&mut self) {
        if let Some(Some(x)) = self.names.pop()
            && let Some(depths) = self.index.get_mut(&x)
            && (depths.pop(), depths.is_empty()).1
        {
            self.index.remove(&x);
        }
    }

    fn truncate(&mut self, depth: usize) {
        while self.names.len() > depth {
            self.pop();
        }
    }

    /// The binding of `x` after `past` nearer ones, as a de Bruijn index. `Err(n)`: the locals have
    /// fewer, and `n` more are to be passed over outside them.
    fn index_of(&self, x: &str, past: u32) -> Result<u32, u32> {
        let depths = self.index.get(x).map_or(&[][..], Vec::as_slice);
        match depths.len().checked_sub(1 + past as usize) {
            Some(k) => Ok((self.names.len() - 1 - depths[k] as usize) as u32),
            None => Err(past - depths.len() as u32),
        }
    }
}

/// A point constructor at the head of an application, its spelling, its place and the level arguments written on it.
type WrittenCon = (KnownCon, String, Span, Vec<Level>);

/// A name as a message states it, with its mark if it has one.
fn stated(x: &str, past: u32) -> Cow<'_, str> {
    match past {
        0 => x.into(),
        _ => format!("{x}@{past}").into(),
    }
}

/// One resolved identifier occurrence, for the editor (`crate::ide`): where it is, what kind of
/// thing it names, and the name of the top-level item it refers to when it has one (locals and
/// projections carry none yet — their binding sites come with the elaborator's tables).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ref {
    pub span: Span,
    pub kind: RefKind,
    pub target: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefKind {
    Local,
    Def,
    Con,
    Sort,
    Record,
    Proj,
    LevelParam,
    Hole,
}

/// Where resolved occurrences are collected; shared by every scope a session creates.
pub type RefSink = std::rc::Rc<std::cell::RefCell<Vec<Ref>>>;

/// One constructor as name resolution knows it: its reference; for a POINT constructor its
/// written arity — the number of fields `c t̄` applies it to (`None` for a path constructor, a
/// constant applied by ordinary application); and its sort, by reference and by name, for
/// `X.c` — the constructor written by its sort, as it must be where constructors of several
/// sorts bear one name (`docs/kernel/signatures.md`, "Names") — and for saying which sorts those
/// are when a bare name is ambiguous.
#[derive(Clone, Debug)]
pub struct KnownCon {
    pub name: std::sync::Arc<str>,
    pub cref: ConRef,
    pub arity: Option<usize>,
    pub sort: SortRef,
    pub sort_name: std::sync::Arc<str>,
    /// The declaration's first sort — how a duplicate error names the declaration.
    pub decl_name: std::sync::Arc<str>,
}

impl KnownCon {
    /// The constructor written by its sort: `X.c`.
    pub fn qualified(&self) -> String {
        format!("{}.{}", self.sort_name, self.name)
    }
}

/// Constructors of a data declaration still being read (not yet installed), by name — so that
/// a later constructor's boundary can apply an earlier one (`loop`'s faces are `base`). A map,
/// not a list: every constructor's type is resolved against all the earlier ones, and a scan per
/// name made reading a wide declaration quadratic. One per name: a declaration's constructors
/// take distinct names, which the session checks on the raw names before reading any type.
#[derive(Default, Debug)]
pub struct ProvisionalCons {
    by_name: TextMap<String, KnownCon>,
}

impl ProvisionalCons {
    pub fn insert(&mut self, name: &str, con: KnownCon) {
        let was = self.by_name.insert(name.to_owned(), con);
        debug_assert!(
            was.is_none(),
            "ProvisionalCons::insert: `{name}` twice in one declaration"
        );
    }

    pub fn named(&self, name: &str) -> Option<&KnownCon> {
        self.by_name.get(name)
    }
}

/// What a top-level TYPE or definition name of the file being loaded denotes once its item is
/// PREPARED — its terms built and frozen and its kernel id fixed — though not yet checked
/// (`Session::load` builds the whole file before checking any of it: `docs/parallelism.md`, stage
/// two, Phase A). Exactly what resolving a later item's reference needs, and what it read from the
/// published tables before. Constructors are declared beside these ([`Declared::insert_con`]).
#[derive(Clone, Copy, Debug)]
pub enum DeclaredName {
    Def(DefId),
    Sort(SortRef),
    Record(RecordId),
}

/// The names this load has declared so far, in file order (see [`DeclaredName`], [`KnownCon`]).
/// Registered as each item finishes being prepared — not by a separate syntactic pass, because a
/// constructor's written arity is only known once its type has been built and split, and building
/// needs the earlier names. (A parallel Phase A would have to take the arity from the raw syntax
/// instead.)
#[derive(Default, Debug)]
pub struct Declared {
    names: TextMap<String, DeclaredName>,
    /// Constructors by name: several when constructors of different declarations share one.
    cons: TextMap<String, Vec<KnownCon>>,
}

impl Declared {
    pub fn get(&self, x: &str) -> Option<DeclaredName> {
        self.names.get(x).copied()
    }

    /// Whether a definition, sort, record OR constructor of this load is named `x`.
    pub fn contains(&self, x: &str) -> bool {
        self.names.contains_key(x) || self.cons.contains_key(x)
    }

    /// Register the definition, sort or record `x`. The caller has checked it is free
    /// ([`NameEnv::taken`]).
    pub fn insert(&mut self, x: &str, d: DeclaredName) {
        debug_assert!(
            !self.cons.contains_key(x),
            "Declared::insert: `{x}` is a constructor"
        );
        let was = self.names.insert(x.to_owned(), d);
        debug_assert!(was.is_none(), "Declared::insert: `{x}` registered twice");
    }

    /// Register the constructor `x`. The caller has checked it is free
    /// ([`NameEnv::taken_for_con`], and not another name of its declaration).
    pub fn insert_con(&mut self, x: &str, con: KnownCon) {
        debug_assert!(
            !self.names.contains_key(x),
            "Declared::insert_con: `{x}` is a definition, sort or record"
        );
        self.cons.entry(x.to_owned()).or_default().push(con);
    }

    pub fn cons_named(&self, x: &str) -> &[KnownCon] {
        self.cons.get(x).map_or(&[], Vec::as_slice)
    }
}

/// What names resolve against: this load's declared items first, then what the kernel's table has
/// published (the built-in prelude's three under `Prim`; the items of an earlier load on the same session).
/// A definition, sort or record name is in at most one of the two — duplicates are refused at
/// registration; a constructor name may be in both (constructors of different declarations may
/// share a name).
#[derive(Clone, Copy)]
pub struct NameEnv<'g> {
    pub globals: &'g Globals,
    pub declared: &'g Declared,
}

impl<'g> NameEnv<'g> {
    pub fn lookup_def(&self, x: &str) -> Option<DefId> {
        match self.declared.get(x) {
            Some(DeclaredName::Def(d)) => Some(d),
            Some(_) => None,
            // (of the kernel's own definitions a text can mean the three under `Prim`. The Kan
            // rules' four, `hcom:V` and its like, are taken names and no more: docs/listing.md)
            None => (self.globals.lookup(x))
                .filter(|&d| x.starts_with("Prim.") || !self.globals.is_prelude(d)),
        }
    }

    /// The kernel's built-in definition `Prim.x` (`Fiber`, `IsContr`, `Equiv`:
    /// `docs/kernel/universe.md`) — the outermost scope of every file, as if it began by opening
    /// the built-in module `Prim`: a bare `x` reaches it only when nothing nearer bears the name,
    /// `Prim.x` wherever `Prim` itself is not bound nearer (builtins live in
    /// `Prim`, open by default, shadowable).
    pub fn lookup_builtin(&self, x: &str) -> Option<DefId> {
        let g = self.globals;
        g.lookup(&format!("Prim.{x}")).filter(|&d| g.is_prelude(d))
    }

    /// A sort or record by name, as the kernel's table answers it.
    pub fn lookup_data(&self, x: &str) -> Option<DataName> {
        match self.declared.get(x) {
            Some(DeclaredName::Sort(s)) => Some(DataName::Sort(s)),
            Some(DeclaredName::Record(r)) => Some(DataName::Record(r)),
            Some(DeclaredName::Def(_)) => None,
            None => self.globals.lookup_data(x),
        }
    }

    /// How many constructors are named `x` — this load's plus the published ones — without
    /// building them (name resolution asks this of every name that is not a local or a
    /// definition; the answer is nearly always 0 or 1).
    pub fn con_count(&self, x: &str) -> usize {
        self.declared.cons_named(x).len() + self.globals.cons_named(x).len()
    }

    /// Every constructor named `x` — this load's, then the published ones.
    pub fn cons_named(&self, x: &str) -> Vec<KnownCon> {
        let mut out = self.declared.cons_named(x).to_vec();
        out.extend(self.globals.cons_named(x).iter().map(|&c| {
            let d = self
                .globals
                .data(c.data)
                .expect("a registered constructor's declaration exists");
            let cd = &d.cons[c.con as usize];
            KnownCon {
                name: cd.name.clone(),
                cref: c,
                arity: (cd.dims == 0).then_some(cd.fields.len()),
                sort: SortRef {
                    data: c.data,
                    sort: cd.sort,
                },
                sort_name: d.sorts[cd.sort as usize].name.clone(),
                decl_name: d.sorts[0].name.clone(),
            }
        }));
        out
    }

    /// Sort `s`'s constructor named `x` — what `X.x` denotes for `X` the sort's name.
    pub fn con_of_sort(&self, s: SortRef, x: &str) -> Option<KnownCon> {
        self.cons_named(x).into_iter().find(|k| k.sort == s)
    }

    /// The kernel's duplicate error for `x`, naming what holds it — an item of this load
    /// (which the kernel's own tables cannot describe yet) or an installed one — in the same
    /// words the kernel's doors use (`Globals::duplicate`).
    pub fn duplicate(&self, x: &str) -> antt_terms::Error {
        let held = match self.declared.get(x) {
            Some(DeclaredName::Def(_)) => Some("a definition".to_owned()),
            Some(DeclaredName::Sort(_)) => Some("a data type".to_owned()),
            Some(DeclaredName::Record(_)) => Some("a record".to_owned()),
            None => self
                .declared
                .cons_named(x)
                .first()
                .map(|k| format!("a constructor of `{}`", k.decl_name)),
        };
        match held {
            Some(held) => self.globals.duplicate_held_by(x, &held),
            None => self.globals.duplicate(x),
        }
    }

    /// Whether `x` already denotes something — constructors included: what a new definition,
    /// sort or record may not be named.
    pub fn taken(&self, x: &str) -> bool {
        self.declared.contains(x) || self.globals.name_taken(x)
    }

    /// Whether a definition, sort or record is named `x`: what a new CONSTRUCTOR may not be named
    /// (another sort's constructor may bear the name; the kernel's rule,
    /// [`antt_terms::data::DataSig::first_unavailable_name`]).
    pub fn taken_for_con(&self, x: &str) -> bool {
        self.declared.get(x).is_some() || self.globals.name_taken_for_con(x)
    }
}

pub struct Scope<'g> {
    refs: Option<RefSink>,
    src: &'g str,
    env: NameEnv<'g>,
    level_params: Vec<String>,
    locals: Locals,
    next_meta: u32,
    /// Where each produced term came from, for positioning kernel errors.
    spans: BTreeMap<TmId, Span>,
    sort_markers: Vec<String>,
    /// The earlier constructors of a data declaration being read ([`ProvisionalCons`]).
    provisional_cons: Option<&'g ProvisionalCons>,
    /// How many terms the finished second and later readings of groups' types have resolved ([`Self::group_domains`]).
    read_again: usize,
    /// The outermost such reading in progress: how many terms were resolved before it, and the place of the type that it reads.
    again_from: Option<(usize, Span)>,
}

impl<'g> Scope<'g> {
    pub fn new(src: &'g str, env: NameEnv<'g>, level_params: Vec<String>) -> Scope<'g> {
        Scope {
            src,
            env,
            level_params,
            locals: Locals::default(),
            next_meta: 0,
            spans: BTreeMap::new(),
            sort_markers: Vec::new(),
            provisional_cons: None,
            read_again: 0,
            again_from: None,
            refs: None,
        }
    }

    /// The source span of every term produced so far.
    pub fn into_spans(self) -> BTreeMap<TmId, Span> {
        self.spans
    }

    /// A scope with the given locals already bound (outermost first) — for resolving the pieces
    /// of a data signature, each in exactly the context `signatures.md` R1 allows it.
    pub fn with_locals(
        src: &'g str,
        env: NameEnv<'g>,
        level_params: Vec<String>,
        locals: Vec<String>,
    ) -> Scope<'g> {
        Scope {
            src,
            env,
            level_params,
            locals: Locals::from_names(locals),
            next_meta: 0,
            spans: BTreeMap::new(),
            sort_markers: Vec::new(),
            provisional_cons: None,
            read_again: 0,
            again_from: None,
            refs: None,
        }
    }

    /// With the earlier fields of a declared record bound inside those, outermost first. A field binds whatever its spelling.
    #[must_use]
    pub fn with_fields(mut self, fields: &[String]) -> Scope<'g> {
        for f in fields {
            self.locals.push_label(f);
        }
        self
    }

    /// Inside a data declaration the sorts being declared are bound as local placeholders (so
    /// that shadowing and scoping are the ordinary ones); `X {ℓ̄}` with each level equal to the
    /// declaration's own parameter at that place is then the same as `X` (the printer writes
    /// `X {ᾱ}`), and at any other levels the signature is invalid.
    ///
    /// It binds the sorts `names`, and inside them the declaration's `parameters`, in a scope that has no locals yet. A sort binds whatever its
    /// spelling, `_` too; a parameter `_` binds nothing (docs/listing.md, "What a name means in core text").
    pub fn with_sort_markers(mut self, names: &[String], parameters: &[String]) -> Scope<'g> {
        assert_eq!(
            self.locals.len(),
            0,
            "with_sort_markers needs a scope with no locals: the sorts of a declaration are bound outside everything else"
        );
        for sort in names {
            self.locals.push_label(sort);
        }
        for x in parameters {
            self.locals.push(x);
        }
        self.sort_markers = names.to_vec();
        self
    }

    /// Collect every identifier occurrence this scope resolves into `sink` (for the editor).
    pub fn with_refs(mut self, sink: Option<&RefSink>) -> Scope<'g> {
        self.refs = sink.cloned();
        self
    }

    /// Record an occurrence at exactly `span` (no narrowing).
    fn note_exact(&self, span: Span, kind: RefKind, target: Option<&str>) {
        if let Some(sink) = &self.refs {
            sink.borrow_mut().push(Ref {
                span,
                kind,
                target: target.map(str::to_owned),
            });
        }
    }

    fn note(&self, span: Span, kind: RefKind, target: Option<&str>) {
        self.note_as(span, kind, target, target);
    }

    /// Record an occurrence whose target (the key the editor knows it by) differs from the name
    /// as `written` — a constructor, keyed `X.c`, written `c`.
    fn note_as(&self, span: Span, kind: RefKind, written: Option<&str>, target: Option<&str>) {
        if let Some(sink) = &self.refs {
            // a node wider than the name (`f {ℓ}`, `elim X {ℓ}`) is narrowed to the name itself,
            // its first occurrence in the node's text
            let span = match written {
                Some(x) if span.end - span.start > x.len() => self
                    .src
                    .get(span.start..span.end)
                    .and_then(|s| {
                        // past the keyword of `elim X {…}`, whose letters a sort name may share
                        let from = if s.starts_with("elim") { 4 } else { 0 };
                        s[from..].find(x).map(|k| from + k)
                    })
                    .map_or(span, |k| Span {
                        start: span.start + k,
                        end: span.start + k + x.len(),
                    }),
                _ => span,
            };
            sink.borrow_mut().push(Ref {
                span,
                kind,
                target: target.map(str::to_owned),
            });
        }
    }

    /// Earlier constructors of the declaration being read, usable in boundary terms.
    pub fn with_provisional_cons(mut self, cons: &'g ProvisionalCons) -> Scope<'g> {
        self.provisional_cons = Some(cons);
        self
    }

    /// The constructor a BARE name denotes — among those of the declaration being read, this
    /// load's and the installed ones: `None` if none bears the name, the one that does, or, when
    /// constructors of several sorts bear it, the error saying to write it by its sort
    /// ([`FrontErrorKind::AmbiguousName`]; `docs/kernel/signatures.md`, "Names" — the core format
    /// resolves nothing by type).
    fn con_ref(&self, x: &str, span: Span) -> Result<Option<KnownCon>, FrontError> {
        let provisional = self.provisional_cons.and_then(|p| p.named(x));
        match usize::from(provisional.is_some()) + self.env.con_count(x) {
            0 => Ok(None),
            1 => Ok(provisional
                .cloned()
                .or_else(|| self.env.cons_named(x).pop())),
            _ => {
                // (a candidate whose sort's name ordinary locals hide here is written past them)
                let ordinary =
                    |i: u32| self.locals.len() - 1 - i as usize >= self.sort_markers.len();
                let spellings: Vec<String> = (self.con_candidates(x).iter())
                    .map(|k| {
                        let hidden =
                            |&p: &u32| self.locals.index_of(&k.sort_name, p).is_ok_and(ordinary);
                        match (0..).take_while(hidden).count() {
                            0 => format!("`{}`", k.qualified()),
                            n => format!("`{}@{n}.{x}`", k.sort_name),
                        }
                    })
                    .collect();
                Err(self.err(
                    FrontErrorKind::AmbiguousName,
                    span,
                    format!(
                        "`{x}` names constructors of several data types here — write it by its sort: {}",
                        spellings.join(" or ")
                    ),
                ))
            }
        }
    }

    /// Every constructor named `x` in view, innermost first: the declaration being read's, this
    /// load's, the installed ones.
    fn con_candidates(&self, x: &str) -> Vec<KnownCon> {
        let mut found: Vec<KnownCon> = self
            .provisional_cons
            .and_then(|p| p.named(x))
            .cloned()
            .into_iter()
            .collect();
        found.extend(self.env.cons_named(x));
        found
    }

    /// `x.c` read as a constructor written by its sort (`X.c`): `None` when `x` does not name a
    /// sort here — an ordinary local (which shadows any sort), a definition, a record, nothing —
    /// and the text is a projection after all; otherwise sort `x`'s constructor `c`, or the error
    /// that it has none. A sort of the declaration being read is in scope as a placeholder local
    /// (`sort_markers`); its constructors are the provisional ones read so far.
    fn qualified_con(
        &self,
        x: &str,
        past: u32,
        c: &str,
        span: Span,
    ) -> Option<Result<KnownCon, FrontError>> {
        let no_such = |what: String| Some(Err(self.err(FrontErrorKind::UnboundName, span, what)));
        let head = || stated(x, past);
        let found = self.locals.index_of(x, past);
        if let Ok(i) = found {
            let level = self.locals.len() - 1 - i as usize;
            if level >= self.sort_markers.len() {
                return None;
            }
            return match self.provisional_cons.and_then(|p| p.named(c)) {
                Some(k) if k.sort.sort as usize == level => Some(Ok(k.clone())),
                // a mutual signature's constructor, written by the wrong sort
                Some(k) => no_such(format!(
                    "`{0}.{c}`: `{c}` constructs `{1}`, not `{0}` — it is written `{2}`",
                    head(),
                    k.sort_name,
                    k.qualified()
                )),
                None => no_such(format!(
                    "`{0}.{c}`: no constructor `{c}` of sort `{0}` is declared before this point",
                    head()
                )),
            };
        }
        // (past the top-level item stands no sort: the text is a projection, from whatever that is)
        if found != Err(0) || self.env.lookup_def(x).is_some() {
            return None;
        }
        match self.env.lookup_data(x) {
            Some(DataName::Sort(s)) => match self.env.con_of_sort(s, c) {
                Some(k) => Some(Ok(k)),
                // a mutual signature's constructor written by the wrong sort is said so
                None => match self
                    .env
                    .cons_named(c)
                    .into_iter()
                    .find(|k| k.sort.data == s.data)
                {
                    Some(k) => no_such(format!(
                        "`{0}.{c}`: `{c}` constructs `{1}`, not `{0}` — it is written `{2}`",
                        head(),
                        k.sort_name,
                        k.qualified()
                    )),
                    None => no_such(format!(
                        "`{0}.{c}`: sort `{0}` has no constructor `{c}`",
                        head()
                    )),
                },
            },
            Some(DataName::Record(_)) | None => None,
        }
    }

    /// The term for a resolved constructor reference written `written` (bare or `X.c`) with
    /// level arguments `levels` and, packed by the application arm, fields `args`: a point
    /// constructor applied to exactly its fields (no level arguments — the type supplies them,
    /// R3), or a path constructor, the constant `c{ℓ̄}` (no packed fields: it is applied by
    /// ordinary application).
    fn con_term(
        &mut self,
        k: &KnownCon,
        written: &str,
        span: Span,
        levels: &[Level],
        args: &[TmId],
    ) -> Result<TmId, FrontError> {
        match k.arity {
            Some(n) => self.con((k.cref, n), written, span, levels, args),
            None => {
                assert!(
                    args.is_empty(),
                    "a path constructor's arguments are not packed"
                );
                let ts = self.terms();
                let ls: Vec<_> = levels.iter().map(|l| ts.level(l.clone())).collect();
                let args = ts.level_args(&ls);
                Ok(ts.add(Tm::PathCon(k.cref, args)))
            }
        }
    }

    /// Resolve a list of written level arguments.
    fn levels(&self, ls: &[RawLevel]) -> Result<Vec<Level>, FrontError> {
        ls.iter().map(|l| self.level(l)).collect()
    }

    /// Record `X.c` (the node at `span`, its head `X` at `xspan`) for the editor: the sort at
    /// `X`, the constructor at the `.c` token — whole, dot included, as the editor's lexer sees
    /// it, found after the head.
    fn note_qualified_con(&self, x: &str, xspan: Span, c: &str, span: Span, k: &KnownCon) {
        if self.refs.is_some() {
            self.note_exact(xspan, RefKind::Sort, Some(x));
            let dotted = format!(".{c}");
            if let Some(off) = self
                .src
                .get(xspan.end..span.end)
                .and_then(|s| s.find(&dotted))
            {
                let start = xspan.end + off;
                let dot = Span {
                    start,
                    end: start + dotted.len(),
                };
                self.note_exact(dot, RefKind::Con, Some(&k.qualified()));
            }
        }
    }

    /// Record a constructor occurrence for the editor: the span of the name as WRITTEN (bare `c`,
    /// narrowed out of `c {ℓ̄}`; or the `.c` of `X.c`), its target the constructor by its sort,
    /// `X.c` — the key the editor's tables know it by, unique where the bare name is not.
    fn note_con(&self, span: Span, k: &KnownCon, c: &str) {
        if self.refs.is_some() {
            self.note_as(span, RefKind::Con, Some(c), Some(&k.qualified()));
        }
    }

    fn terms(&self) -> &'g Terms {
        self.env.globals.terms()
    }

    fn err(&self, kind: FrontErrorKind, span: Span, message: String) -> FrontError {
        FrontError {
            kind,
            message,
            pos: Some(line_col(self.src, span.start)),
            span: Some((span.start, span.end)),
            definition: None,
            limit: None,
        }
    }

    /// Resolve a term in the current scope. The descent is as deep as the term's nesting, so it
    /// probes the session's stack budget (`Globals::limits`) once per term and refuses, with a
    /// located [`FrontErrorKind::ResourceLimit`] error, a term nested deeper than the thread can
    /// follow — the parser ahead of it probes too, but reads some shapes in less stack per level
    /// than this pass lowers them in (a nest of projections, `((x).a).a`, measured), so its passing a
    /// term is no guarantee this pass could (`antt_terms::stack`).
    pub fn term(&mut self, r: &Raw) -> Result<TmId, FrontError> {
        if self.env.globals.limits().stack.exhausted() {
            return Err(self.too_deep(r.span()));
        }
        let t = match r {
            Raw::App(..) => self.app(r)?,
            _ => self.term_inner(r)?,
        };
        self.spans.insert(t, r.span());
        Ok(t)
    }

    #[cold]
    #[inline(never)]
    fn too_deep(&self, span: Span) -> FrontError {
        let limit = Some(antt_terms::store::Resource::Stack);
        let refusal = self.err(
            FrontErrorKind::ResourceLimit,
            span,
            format!(
                "deep nesting: resolving the names in this term needs more than the {} MiB of \
                 stack the checker runs with — it is nested deeper than the reader can follow (a \
                 limit of this build of the checker, not a judgment about the input; inputs close \
                 to it may pass on one build and not another)",
                self.env.globals.limits().stack.bytes() >> 20
            ),
        );
        FrontError { limit, ..refusal }
    }

    fn term_inner(&mut self, r: &Raw) -> Result<TmId, FrontError> {
        let ts = self.terms();
        Ok(match r {
            Raw::Var(x, past, span) => self.resolve(x, *past, *span, &[])?,
            Raw::Inst(x, past, levels, span) => self.inst(x, *past, levels, *span)?,
            Raw::Type(l, _) => {
                let l = self.level(l)?;
                let l = ts.level(l);
                ts.add(Tm::Type(l))
            }
            Raw::Pi(x, a, b, _) => {
                let a = self.term(a)?;
                let b = self.under(x, |s| s.term(b))?;
                ts.add(Tm::Pi(ts.name(x), a, b))
            }
            Raw::Pis(xs, a, b, _) => {
                let doms = self.group_domains(xs.len(), a)?;
                let mut t = self.under_all(xs.iter().map(|(x, _)| x), |s| s.term(b))?;
                for ((x, _), dom) in xs.iter().zip(doms).rev() {
                    t = ts.add(Tm::Pi(ts.name(x), dom, t));
                }
                t
            }
            Raw::Lam(sort, x, b, _) => {
                let b = self.under(x, |s| s.term(b))?;
                match sort {
                    BinderSort::Term => ts.add(Tm::Lam(ts.name(x), b)),
                    BinderSort::Interval => ts.add(Tm::ILam(ts.name(x), b)),
                    BinderSort::Cof => ts.add(Tm::CLam(ts.name(x), b)),
                }
            }

            // ---- the cubical forms ----
            Raw::I(_) => ts.add(Tm::IType),
            Raw::I0(_) => ts.add(Tm::I0),
            Raw::I1(_) => ts.add(Tm::I1),
            Raw::CofTy(_) => ts.add(Tm::CofType),
            Raw::CofTop(_) => ts.add(Tm::CofTop),
            Raw::CofBot(_) => ts.add(Tm::CofBot),
            Raw::CofSym(c, at, _) => match self.env.lookup_def(c) {
                Some(d) => {
                    self.note(*at, RefKind::Def, Some(c));
                    ts.add(Tm::CofSym(d))
                }
                None => {
                    return Err(self.err(
                        FrontErrorKind::UnboundName,
                        *at,
                        format!("`Υ {c}`: no definition named `{c}` comes before this point. A proposition symbol names a definition, not a data type or a variable, and a built-in is written with its module, in quotes: `Υ \"Prim.Fiber\"`"),
                    ));
                }
            },
            Raw::Star(_) => ts.add(Tm::Prf),
            Raw::CofEq(a, b, _) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                ts.add(Tm::CofEq(a, b))
            }
            Raw::CofAnd(a, b, _) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                ts.add(Tm::CofAnd(a, b))
            }
            Raw::CofOr(a, b, _) => {
                let (a, b) = (self.term(a)?, self.term(b)?);
                ts.add(Tm::CofOr(a, b))
            }
            Raw::PrfTy(phi, _) => {
                let phi = self.term(phi)?;
                ts.add(Tm::PrfType(phi))
            }
            // λ [φ]. t binds the proof; `*` denotes it, and as a variable it is spelled `"*"`, which is
            // how the printer writes one that means it
            Raw::LamP(phi, b, _) => {
                let phi = self.term(phi)?;
                let b = self.under("*", |s| s.term(b))?;
                ts.add(Tm::LamP(phi, b))
            }
            // Ext (ī. A) [faces]: A and the faces under the binders
            Raw::Ext(xs, a, faces, _) => {
                let (a, sys) = self.under_all(xs, |s| {
