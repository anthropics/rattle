





































            ..Said::default()
            AnnotationMismatch,
            BoundaryMismatch,
            CannotInfer,
            CofibrationNotEntailed,
            ConstructorArity,
            DuplicateDefinition,
            ExpectedCofibration,
            ExpectedComposite,
            ExpectedDataType,
            ExpectedDimension,
            ExpectedFunction,
            ExpectedPath,
            ExpectedRecord,
            ExpectedType,
            ExpectedVType,
            ExtBoundaryScope,
            FieldMismatch,
            IllSorted,
            IndexMismatch,
            Internal,
            InvalidLiteral,
            InvalidRecordType,
            InvalidSeal,
            InvalidSignature,
            kind,
            level_names,
            LevelArity,
            LevelScope,
            LevelTooLarge,
            limit: None,
            MetaInKernel,
            names,
            None => self,
            NotKan,
            NotYetSupported,
            Part::Limit(limit) => write!(f, "{limit:?}"),
            Part::Term(_) => f.write_str("<term>"),
            Part::Words(words) => f.write_str(words),
            parts: vec![part],
            ResourceLimit,
            said: Box::new(said.into()),
            self.said.own = Some(std::sync::Arc::new(own));
            session: self.view().token.clone(),
            Some(found) => found.for_now().having_read(self.said.reads),
            term,
            term: None,
            TypeMismatch,
            UnboundVariable,
            UnknownData,
            UnknownDefinition,
            UnknownField,
        $crate::error::Said::default()$(.then($piece))+
        &self,
        &self.level_names
        &self.names
        &self.said.parts
        &self.said.reads
        (found.said.reads.reads).extend(self.said.reads.reads);
        (self.said.parts, self.said.unworded, self.term) = (parts, false, at);
        // (words alone name nothing that a printer looks up)
        ];
        all.into_iter().find(|it| format!("{it:?}") == name)
        Error {
        Error::saying(kind, words.into())
        found
        if (self.parts().iter()).any(|part| matches!(part, Part::Term(_))) {
        let all = [
        level_names: Vec<std::sync::Arc<str>>,
        match self.is_unworded().then(find).flatten() {
        names: Vec<crate::syntax::Name>,
        Part::Term(Shown {
        Part::Term(term).into()
        Part::Words(words).into()
        Said {
        self
        self
        self
        self
        self
        self
        self
        self
        self.parts().iter().try_for_each(|part| match part {
        self.parts.extend(more.into().parts);
        self.said.parts.extend(words.map(Part::Words));
        self.said.parts.insert(0, Part::Words(words));
        self.said.reads = reads;
        self.said.unworded
        self.said.unworded = true;
        self.term
        self.term = Some(t);
        term: crate::syntax::TmId,
        use ErrorKind::*;
        words.to_string().into()
        write!(f, "{:?}: ", self.kind)?;
        }
        }
        }
        }
        })
        })
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ($($piece:expr),+ $(,)?) => {
    ) -> Part {
    // ---- data types ----
    // ---- resources ----
    // ---- the cubical fragment ----
    /// ([`crate::Globals::bind_native_op`]).
    /// ([`crate::published::Showing`]).
    /// (`docs/kernel/extension-types.md` §1).
    /// (The front ends produce it, for surface forms to come, and a door of a session with no kernel behind it.)
    /// [`Error::is_unworded`]
    /// [`Error::new`] of what may show terms.
    /// [`Error::parts`]. (Behind one pointer: every function that can refuse keeps room for an `Error` in its stack
    /// [`Error::reads`]
    /// [`Error::seen_with`]
    /// `coe`/`hcom` at something that is not a Kan type (a pretype).
    /// `c{ℓ̄}` with the wrong number of level arguments.
    /// `e @ r̄` on, or `⟨i⟩ t` against, something that is not an extension type (path types are
    /// `found`, which says what is wrong, in place of this refusal, of the reads of both.
    /// `Showing::of` can tell a refusal's session
    /// A `?m` reached a door (`docs/kernel/interface.md`).
    /// A `box`/`cap` whose type is not a formal composite type at the stated dimensions.
    /// A `DataId`/sort/constructor handle that does not exist in this `Globals`.
    /// A `DefId` names no admitted definition.
    /// A `vin`/`vproj` whose type is not a V type at the stated dimension.
    /// A cofibration term where something else is expected, or the reverse.
    /// A constructor is applied to the wrong number of fields.
    /// A constructor is checked against a type that is not its sort applied to its parameters
    /// A constructor is checked against its sort at indices other than the ones its fields
    /// A data signature violates R1–R6 or its shape rules (empty, dangling sort reference, a
    /// A de Bruijn index points past the context.
    /// A definition with this name already exists.
    /// A dimension term where a term of another sort is expected, or the reverse; an interval or
    /// A feature of the design the kernel does not implement yet: refused, never approximated.
    /// A level mentions a parameter the enclosing definition does not have.
    /// A level written in a term is beyond the kernel's input bound (`Level::INPUT_MAX`, 2²⁴).
    /// A native literal of an extension this session
    /// A path abstraction, `in_s`, system component or tube whose boundary does not agree with
    /// A projection from something whose type is not a record type, or a record literal
    /// A record literal's fields do not match the record type's: different names, order or
    /// A record type with a repeated field name.
    /// A sealed constant whose type is not `A [ψ ↦ u]` with `ψ` a conjunction of proposition
    /// a share of the session's token: while the refusal is kept no later session can get the same id, so
    /// A split `[φ₁ ↦ … | …]` whose disjunction the context does not entail, or `*` passed
    /// A term of this session for a refusal to show ([`Error::worded`]), under those variables and level parameters.
    /// Also: a `tcoe`'s index tuple has more or fewer components than the sort's telescope.
    /// An error that says `words` and shows no term.
    /// An extension type whose boundary cofibration mentions an interval variable other than the
    /// An invariant was found broken, or a kernel refused with a kind that has no name here.
    /// and indices; or the line of an `fcoe`/`tcoe` is not an indexed data sort (at its
    /// ascribe it with `the`.
    /// asked (`docs/kernel/raw-terms.md`). The walk's, so it is met before anything is typed.
    /// caller can bring it about by misuse: for one, a native binding made twice
    /// checked against a non-record type.
    /// Checking this one item met a limit (`store::Resource` says which). A clean refusal of
    /// cofibration variable used as a term.
    /// convertible with the type's.
    /// count.
    /// determine (`vnil ⇐ Vec A (suc n)`): the target's index terms, instantiated, are not
    /// dimensions it binds, or a cofibration variable: such a type would not be Kan
    /// emptied or its region closed, and is refused with a panic afterward. Any other handle lasts as long as the session.
    /// field type outside the sort's universe, …); the message says which.
    /// For a [`ErrorKind::ResourceLimit`], where it is known: which limit was met.
    /// frame.)
    /// has not enabled or whose sort it has not bound, or whose payload is not canonical.
    /// If this is unworded, what `find` finds in its place, with this one's reads, and unworded too.
    /// It comes of a kernel's no, which gives a kind alone, and nobody has typed the refused terms to say where and why.
    /// may admit it — the one error kind that does not mean the input is wrong.
    /// Nothing is published. Of an item given to a door this is a bug,
    /// parameters and indices / at exactly its parameters).
    /// Projection of a field the record type does not have.
    /// Something used as a type does not have type `Type ℓ`.
    /// symbols (`docs/kernel/sealed.md`).
    /// term where a dimension or a cofibration is asked, a pretype by its shape where a term is
    /// Text of another class than its place asks for: `𝕀` or a dimension where a term is asked, a
    /// the derived declaration, from the moment the check had it in view
    /// The head of an application does not have a Π type, or a λ is checked against a non-Π.
    /// The inferred and expected types are not convertible.
    /// the item in place of the process being killed; nothing is published. Raising the limit
    /// The kind of this name, if there is one.
    /// The limit that was met, with its figures. The kernel has no sentence for it.
    /// The names of the level parameters in scope there.
    /// The names of the variables in scope where the term stands, outermost first.
    /// The same error with `words` put after what it says.
    /// The same error with `words` put before what it says.
    /// The same error, located at subterm `t`.
    /// The same error, of a check that had `own` in view ([`crate::published::Showing::of`]).
    /// The same error, of a task that has read `reads`.
    /// The same refusal, of the same reads, as `parts` say it, located at `at`.
    /// The same, marked [`Error::is_unworded`].
    /// The term's form gives no type to infer (a λ or record literal in inferring position):
    /// The term: a handle into the arena of the session that made the part. A scratch handle is good until its arena is
    /// The type data that a `vin` or a `box` carries differ from what the type that it is checked against prescribes.
    /// the unary instance) — or one of another arity.
    /// This, then `more`.
    /// unless an item admitted on trust is ill-typed ([`crate::trust::Admission::Trusted`]). A Rust
    /// What it says, in order: words, and the terms that it shows, which whoever gets the refusal prints
    /// What the task that ended in this error had read, be it a refused check or a task that a limit stopped. Empty if no task ended in it, or a scope pass, which keeps no reads.
    /// what the type or the cap prescribes (incl. tubes disagreeing on an overlap).
    /// where `[φ]` is expected and `φ` does not hold.
    AnnotationMismatch,
    BoundaryMismatch,
    CannotInfer,
    CofibrationNotEntailed,
    ConstructorArity,
    DuplicateDefinition,
    ExpectedCofibration,
    ExpectedComposite,
    ExpectedDataType,
    ExpectedDimension,
    ExpectedFunction,
    ExpectedPath,
    ExpectedRecord,
    ExpectedType,
    ExpectedVType,
    ExtBoundaryScope,
    FieldMismatch,
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn from(part: Part) -> Said {
    fn from(term: Shown) -> Said {
    fn from(words: &str) -> Said {
    fn from(words: String) -> Said {
    IllSorted,
    IndexMismatch,
    Internal,
    InvalidLiteral,
    InvalidRecordType,
    InvalidSeal,
    InvalidSignature,
    LevelArity,
    LevelScope,
    LevelTooLarge,
    Limit(crate::store::ResourceLimitExceeded),
    MetaInKernel,
    NotKan,
    NotYetSupported,
    parts: Vec<Part>,
    pub fn as_found(self, mut found: Error) -> Error {
    pub fn is_unworded(&self) -> bool {
    pub fn level_names(&self) -> &[std::sync::Arc<str>] {
    pub fn names(&self) -> &[crate::syntax::Name] {
    pub fn new(kind: ErrorKind, words: impl Into<String>) -> Error {
    pub fn parts(&self) -> &[Part] {
    pub fn reads(&self) -> &crate::trace::Trace {
    pub fn shown(
    pub fn term(&self) -> crate::syntax::TmId {
    pub fn worded(mut self, parts: Vec<Part>, at: Option<crate::syntax::TmId>) -> Error {
    pub kind: ErrorKind,
    pub limit: Option<crate::store::Resource>,
    pub term: Option<crate::syntax::TmId>,
    pub(crate) cons: Vec<crate::data::ConSig>,
    pub(crate) decl: Option<crate::data::DataDecl>,
    pub(crate) fn after(mut self, words: String) -> Error {
    pub(crate) fn and(mut self, words: Option<String>) -> Error {
    pub(crate) fn at(mut self, t: crate::syntax::TmId) -> Error {
    pub(crate) fn for_now(mut self) -> Error {
    pub(crate) fn having_read(mut self, reads: crate::trace::Trace) -> Error {
    pub(crate) fn named(name: &str) -> Option<ErrorKind> {
    pub(crate) fn or_for_now(self, find: impl FnOnce() -> Option<Error>) -> Error {
    pub(crate) fn saying(kind: ErrorKind, said: impl Into<Said>) -> Error {
    pub(crate) fn seen_with(mut self, own: Own) -> Error {
    pub(crate) fn then(mut self, more: impl Into<Said>) -> Said {
    pub(crate) id: crate::syntax::DataId,
    pub(crate) level_names: Vec<std::sync::Arc<str>>,
    pub(crate) names: Vec<crate::syntax::Name>,
    pub(crate) own: Option<std::sync::Arc<Own>>,
    pub(crate) said: Box<Said>,
    pub(crate) session: crate::value::SessionToken,
    pub(crate) term: crate::syntax::TmId,
    reads: crate::trace::Trace,
    ResourceLimit,
    Term(Shown),
    TypeMismatch,
    UnboundVariable,
    UnknownData,
    UnknownDefinition,
    UnknownField,
    unworded: bool,
    Words(String),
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! error says is prose for people and is never matched on.
//! Kernel errors. The *kind* is an enum and is what fixtures pin (`fixtures/README.md`); what an
/// A kernel error: a kind, what it says, and the offending subterm when there is
/// A term that a refusal shows, with what it takes to print it. The kernel prints none.
/// nothing else holds it, and the refusal's terms may name its sorts and constructors.
/// one (a front end that remembers where each term came from can point at the source).
/// One part of what a refusal says.
/// panic's message. A front end prints the terms and puts the limit into words ([`Error::parts`]).
/// renaming one edits every fixture that names it.
/// The kind and the words, with `<term>` where a term is shown and a limit as its `Debug` writes it: for a log or a
/// What a refusal says, in order.
/// What the check of a data declaration had in view of the declaration itself. Once the declaration is refused
/// What the pieces given say, in order: each is words or a shown term.
/// What went wrong, coarsely. Reject fixtures name one of these; adding a kind is cheap,
impl Error {
impl ErrorKind {
impl fmt::Display for Error {
impl From<&str> for Said {
impl From<Part> for Said {
impl From<Shown> for Said {
impl From<String> for Said {
impl Globals {
impl Said {
impl Shown {
impl std::error::Error for Error {}
macro_rules! words {
pub enum ErrorKind {
pub enum Part {
pub struct Error {
pub struct Shown {
pub(crate) struct Own {
pub(crate) struct Said {
pub(crate) use words;
use crate::Globals;
use std::fmt;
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
