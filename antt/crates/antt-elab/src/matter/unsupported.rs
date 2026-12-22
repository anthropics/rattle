




                    "` has no `discrete_by_fields`: a recursive field of it, or of a type that it holds, is a function, and equality of functions cannot be decided",
                    .advice()
                    .advice()
                    .advice()
                    .advice()
                    .clause(&**entry)
                    .clause(&**entry)
                    .name(member)
                    .name(member)
                    .name(member)
                    .term(one)
                    .term(other)
                    .words(", and take it apart in the body");
                    .words(": its type is a pretype (a cubical subtype, say)")
                    .words("` before the block if it mentions no type of the block; otherwise declare the types without this parameter or index, then define predicates that say which values are well formed");
                    .words("` is a type of this `mutual` block, so the type of a parameter or index here cannot mention it")
                    .words("` refers to a member of its own declaration group here; the sort being declared may occur only as the target of a constructor field, and a function refers to itself only by a structural call — an application, inside a clause that has split some argument by a constructor pattern, to that constructor's field (its name alone is read as a call only where it is no member of a `mutual` block, begins with implicit arguments, and the clause decides them)");
                    .words("` versus `")
                    .words("`), and the two cannot be joined: they disagree where the faces meet")
                    .words("antt has no inductive-inductive types: declare `")
                    .words("match on a type that is declared before this one");
                    .words("name ")
                    .words("write out what antt fills in there (an implicit argument, a `_`, a tactic's term), so that it is the same under every face, or agrees where the faces meet");
                    false => "an implicit binder `{x : A}`",
                    true => "an instance binder `⦃x : A⦄`",
                );
                .words(" may stand only in the leading telescope of a declared type — the signature of a definition, a `where` function or a constructor, the type of a declared record's field — or among the parameters of `data`, `record` or `mod _`, or the indices of `data`; inside another type write `(x : A)` (implicitness is not part of a type)");
                to.words("`")
                to.words("`")
                to.words("`").name(sort).words(
                to.words("a constructor, tuple or record pattern cannot stand at ")
                to.words("a pattern cannot name a constructor of the group that is being declared, since nothing can match on a type inside its own declaration")
                to.words("this type comes out differently under the different faces assumed here (`")
                to.words(match binder.as_ref().is_some_and(NamedItem::is_instance) {
                })
            _ => None,
            Finding::ImplicitBinderInsideAType { binder } => {
            Finding::InductionInduction { member } => {
            Finding::MatchPatternAtAPretype { entry, .. } => {
            Finding::MatchPatternAtAPretype { of, .. } => Some(of),
            Finding::NoDecisionOverAFunctionField { sort } => {
            Finding::PatternOnAConstructorBeingDeclared => {
            Finding::RefersToItsOwnDeclarationGroup { member } => {
            Finding::TypeDiffersUnderTheFaces { one, other } => {
            }
            }
            }
            }
            }
            }
            }
        /// as it comes out under the first face
        /// as it comes out under the first face that gives another
        /// the argument at which the pattern stands
        /// the binder's name, as it is written
        /// the type that is named
        binder: Option<NamedItem>,
        entry: Box<Entry>,
        match self {
        match self {
        member: NamedItem,
        of: Box<Of>,
        one: ShownTerm,
        other: ShownTerm,
        }
        }
    /// `discrete_by_fields` of a sort is named, which reaches a recursive field that is a function.
    /// A constructor pattern or a tuple pattern stands at an argument whose type is a pretype, a cubical subtype say (the matches specification, 15.5).
    /// A member of the group being elaborated is named where that is no structural call, and no target of a constructor's field.
    /// A pattern names a constructor of the group of declarations that is being declared.
    /// A type that is read once under each of several faces comes out differently, and the readings disagree where two faces meet. (The two may print alike: what differs may be an implicit argument, which is not printed.)
    /// An implicit binder `{x : A}` stands in a function type that is no leading part of a declared signature.
    /// The match that this finding refuses, if the finding is one of the compiler of matches' refusals ([`super::Matter::of_a_match`]).
    /// The type of a parameter or an index of a `data` declaration mentions a type of the same `mutual` block.
    fn word(&self, to: &mut Wording) {
    ImplicitBinderInsideAType = "implicit-binder-inside-a-type" {
    InductionInduction = "induction-induction" {
    MatchPatternAtAPretype = "match-pattern-at-a-pretype" {
    NoDecisionOverAFunctionField = "no-decision-over-a-function-field" { sort: NamedItem },
    PatternOnAConstructorBeingDeclared = "pattern-on-a-constructor-being-declared",
    pub(super) fn of_a_match(&self) -> Option<&Of> {
    RefersToItsOwnDeclarationGroup = "refers-to-its-own-declaration-group" { member: NamedItem },
    TypeDiffersUnderTheFaces = "type-differs-under-the-faces" {
    }
    }
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Unsupported`: a form that antt refuses by design. A form that is to be built belongs in [`super::not_yet_supported`].
/// What is found.
impl Finding {
impl Worded for Finding {
pub enum Finding in Unsupported {
shaped! {
use super::matches::{Entry, Of};
use super::{NamedItem, ShownTerm, Worded, Wording};
}
}
}
}
