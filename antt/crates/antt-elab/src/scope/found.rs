// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The scope checker's findings as data (`crate::matter::scope`; docs/elaborator/messages-as-data.md): how an error is made of a finding, and the makers of a finding's data.
//!
//! EACH MAKER TAKES THE THING that it makes a datum of: a module's table, a row, a word of a line, an item. None takes a sentence. This is the one file of the scope checker that calls
//! the raw makers (`matter::tests::the_makers_of_a_datum_are_called_in_six_files`).

use super::*;
use crate::matter::scope::{self as home, Finding};
use crate::matter::{NamedItem, NamedModule};

impl ScopeError {
    /// The error of `finding`, found at `span`: its words are the finding's. It takes the home's own type, so that the error's kind and the finding's agree whoever calls. (The other
    /// three kinds get a maker each with their first finding.)
    pub fn of(span: Span, finding: Finding) -> ScopeError {
        ScopeError {
            span,
            message: crate::message::Message::of(finding),
            kind: ScopeErrorKind::Scope,
        }
    }

    /// [`ScopeError::of`] in a change that converts a place: `old` is the expression that made the message before ([`crate::elab::error::ElabError::of_checked`], which looks).
    pub(crate) fn of_checked(
        span: Span,
        finding: Finding,
        old: impl FnOnce() -> crate::message::Message,
    ) -> ScopeError {
        ScopeError {
            span,
            message: crate::elab::error::ElabError::of_checked(span, finding, old).message,
            kind: ScopeErrorKind::Scope,
        }
    }
}

/// A part of an operator's name. (A free function, and known as `crate::scope::name_part`, so that another file which finds something of an operator can call it.)
pub(crate) fn name_part(part: &str) -> crate::matter::NamePart {
    crate::matter::NamePart::of(part)
}

/// Puts `note` after `message`, and notes it as data ([`crate::matter::Added::NotedByTheScopeChecker`]).
pub(super) fn noting(message: &mut crate::message::Message, note: home::Note) {
    let added = crate::matter::Added::NotedByTheScopeChecker { note };
    message.adding(|| Some(added.clone()), |message| added.apply(message));
}

/// `name` as a text writes it, escaped where it must be: how a finding states every name of the language.
fn written(name: &str) -> String {
    crate::names::shown(name).into_owned()
}

/// An operator, by the name that the table of operators keeps for it (`fixity::Operators::name`), by its spelling alone. The operator parser does not ask what the name denotes where it
/// refuses: it knows an operator by its number in the table.
pub(crate) fn operator_named(kept: &str) -> NamedItem {
    let behind = (kept.strip_prefix("package.")).map(crate::names::written_behind_package);
    NamedItem::made(None, None, behind.unwrap_or_else(|| written(kept)), false)
}

/// [`operator_named`] with no escape added: one sentence of the operator parser's prints the name so.
pub(crate) fn operator_as_kept(kept: &str) -> NamedItem {
    NamedItem::made(None, None, kept.to_string(), false)
}

/// A finding with no data, named by one byte, which goes where a sentence went: `self.err(span, Plain::…)`, `self.is_no_pattern(span, Plain::…)`. The finding is made out of line. For a
/// place that hands its message on, to `is_no_pattern` or into a [`ScopeError`] that it builds by hand, where [`Scoper::finds_cold`], which makes the whole refusal, does not fit.
#[derive(Clone, Copy)]
pub(super) enum Plain {
    ConstructorExpectedAtTheHead,
    NameBeingDeclaredInAPattern,
    BoundVariableInAPattern,
    ItemInAPattern,
    ModuleBlockDeclaresNothing,
    UnfoldingLineOfAMember,
    UnfoldingLineOutOfPlace,
    SecondUnfoldingLine,
    NumeralInAPattern,
    QuotedTextInAPattern,
    RestInARecordsValue,
    ListOfATacticInSquareBrackets,
    NestedActionInAPattern,
    NestedActionWhereTheArrowIsAName,
    NestedActionCannotBeLifted,
    NestedActionWithNoDoBlock,
    GoesOnBehindADoBlock,
    NotAPattern,
    PatternExpected,
    ImplicitPatternOfAnotherForm,
    InstanceArgumentWithNoValue,
    HypothesisPatternOfAnotherForm,
    HypothesisPatternInATuple,
    ComponentOfATuplePatternIsNoPattern,
    PatternOfALambdaOrALetOfAnotherForm,
}

impl From<Plain> for crate::message::Message {
    #[inline(never)]
    fn from(which: Plain) -> Self {
        let finding = match which {
            Plain::ConstructorExpectedAtTheHead => Finding::ConstructorExpectedAtTheHead,
            Plain::NameBeingDeclaredInAPattern => Finding::NameBeingDeclaredInAPattern,
            Plain::BoundVariableInAPattern => Finding::BoundVariableInAPattern,
            Plain::ItemInAPattern => Finding::ItemInAPattern,
            Plain::ModuleBlockDeclaresNothing => Finding::ModuleBlockDeclaresNothing,
            Plain::UnfoldingLineOfAMember => Finding::UnfoldingLineOfAMember,
            Plain::UnfoldingLineOutOfPlace => Finding::UnfoldingLineOutOfPlace,
            Plain::SecondUnfoldingLine => Finding::SecondUnfoldingLine,
            Plain::NumeralInAPattern => Finding::NumeralInAPattern,
            Plain::QuotedTextInAPattern => Finding::QuotedTextInAPattern,
            Plain::RestInARecordsValue => Finding::RestInARecordsValue,
            Plain::ListOfATacticInSquareBrackets => Finding::ListOfATacticInSquareBrackets,
            Plain::NestedActionInAPattern => Finding::NestedActionInAPattern,
            Plain::NestedActionWhereTheArrowIsAName => Finding::NestedActionWhereTheArrowIsAName,
            Plain::NestedActionCannotBeLifted => Finding::NestedActionCannotBeLifted,
            Plain::NestedActionWithNoDoBlock => Finding::NestedActionWithNoDoBlock,
            Plain::GoesOnBehindADoBlock => Finding::GoesOnBehindADoBlock,
            Plain::NotAPattern => Finding::NotAPattern,
            Plain::PatternExpected => Finding::PatternExpected,
            Plain::ImplicitPatternOfAnotherForm => Finding::ImplicitPatternOfAnotherForm,
            Plain::InstanceArgumentWithNoValue => Finding::InstanceArgumentWithNoValue,
            Plain::HypothesisPatternOfAnotherForm => Finding::HypothesisPatternOfAnotherForm,
            Plain::HypothesisPatternInATuple => Finding::HypothesisPatternInATuple,
            Plain::ComponentOfATuplePatternIsNoPattern => {
                Finding::ComponentOfATuplePatternIsNoPattern
            }
            Plain::PatternOfALambdaOrALetOfAnotherForm => {
                Finding::PatternOfALambdaOrALetOfAnotherForm
            }
        };
        ScopeError::of(Span::default(), finding).message
    }
}

impl Scoper<'_, '_> {
    /// [`Self::err`] of a finding.
    pub(super) fn finds<T>(&self, span: Span, finding: Finding) -> SResult<T> {
        Err(ScopeError::of(span, finding))
    }

    /// [`Self::finds`] in the change that converts the place. `old`: [`ScopeError::of_checked`].
    pub(super) fn found<T>(
        &self,
        span: Span,
        finding: Finding,
        old: impl FnOnce() -> crate::message::Message,
    ) -> SResult<T> {
        Err(ScopeError::of_checked(span, finding, old))
    }

    /// [`Self::finds`] with the finding made OUT OF LINE. A finding is built by value, at the size of the largest variant, and so are its words' temporaries: inlined, they would lie in
    /// the frame of the function that refuses. Many functions of the scope checker recurse as deep as the text nests, and how deep a text may nest hangs on their frames
    /// (docs/elaborator/messages-as-data.md, section 6).
    #[cold]
    #[inline(never)]
    pub(super) fn finds_cold<T>(
        &self,
        span: Span,
        finding: impl FnOnce(&Self) -> Finding,
    ) -> SResult<T> {
        self.finds(span, finding(self))
    }

    /// [`Self::finds_cold`] in the change that converts the place. `old`: [`ScopeError::of_checked`].
    #[expect(
        dead_code,
        reason = "kept for the next refusal that moves from words to data, where it compares the old words with the new"
    )]
    #[cold]
    #[inline(never)]
    pub(super) fn found_cold<T>(
        &self,
        span: Span,
        finding: impl FnOnce(&Self) -> Finding,
        old: impl FnOnce(&Self) -> crate::message::Message,
    ) -> SResult<T> {
        self.found(span, finding(self), || old(self))
    }

    /// The name that the author wrote at the token `tok`, by its spelling alone: a binder's, a label's, that of something which is being declared, or one that stands where another kind of
    /// thing is read. What it names, if anything, is not looked at.
    pub(super) fn named_at(&self, tok: TokIx) -> NamedItem {
        match self.toks.kind(tok) {
            crate::token::TokKind::Name => Self::name_spelling(self.text(tok)),
            _ => Self::label_spelling(self.text(tok)),
        }
    }

    /// A record's label ([`crate::names::label`]).
    pub(super) fn label_spelling(label: &str) -> NamedItem {
        Self::as_it_is_kept(&crate::names::label(label))
    }

    /// The name in scope that is spelled as `part`, a part of an operator's name, and that was found to be `visible`: the item, where it is one.
    pub(super) fn name_that_a_part_hides(&self, part: &str, visible: &Visible) -> NamedItem {
        match visible {
            Visible::Global(g) => self.item(*g, written(part)),
            // (a constructor that shares its spelling with no other is held so too)
            Visible::Cons(one) if one.len() == 1 => self.item(one[0], written(part)),
            _ => Self::name_spelling(part),
        }
    }

    /// The spelling `name` of one name, no path, which a sentence states and which is not looked up.
    pub(super) fn name_spelling(name: &str) -> NamedItem {
        NamedItem::made(None, None, written(name), false)
    }

    /// A name of the prelude or a symbol of the syntax, with no escape.
    pub(super) fn word_of_antts(word: &str) -> NamedItem {
        NamedItem::made(None, None, word.to_string(), false)
    }

    /// The name by which a call names its tactic, bare or by a path, as antt keeps it. (With no escape: a path may begin with the keyword `package`, which the writer of names would
    /// take for a segment and escape. So a tactic that is brought in as `«in»` is still shown as `in`.)
    pub(super) fn tactic_as_called(written: &str) -> NamedItem {
        NamedItem::made(None, None, written.to_string(), false)
    }

    /// A fixity as data, if there is one.
    pub(super) fn fixity_declared(fixity: Option<Fixity>) -> Option<home::Fixity> {
        fixity.map(|Fixity { assoc, level }| home::Fixity {
            assoc: match assoc {
                cst::Assoc::Non => home::Assoc::Non,
                cst::Assoc::Left => home::Assoc::Left,
                cst::Assoc::Right => home::Assoc::Right,
            },
            level,
        })
    }

    /// A string that a host gave where a name was wanted: kept exactly as given, with no escape added, because the string itself is what is wrong.
    pub(super) fn as_the_host_gave_it(given: &str) -> NamedItem {
        NamedItem::made(None, None, given.to_string(), false)
    }

    /// A name or a key as the caller holds it, with nothing added: the sentence prints it so.
    pub(super) fn as_it_is_kept(name: &str) -> NamedItem {
        NamedItem::made(None, None, name.to_string(), false)
    }

    /// A word of a tactic's own syntax, such as an option's `depth`. It is no name of the language: a call writes it bare, and it is spelled as it is.
    pub(super) fn word_of_a_tactic(word: &str) -> NamedItem {
        NamedItem::made(None, None, word.to_string(), false)
    }

    /// The module that declares `g`, by its whole name, where this check knows it: as [`Self::notes_the_home_of`] finds it, by what the session says of the item's file
    /// ([`Self::with_homes`]), or else by a module at hand that is that file. NOT KNOWN of an item that a module passes on from another which is not at hand, in the check of a term that a
    /// host hands over: `Entry::term` says of no file which module it is. (To say it there would also move what [`Self::field_refused`] and the list of what names led to go by.)
    pub(super) fn home_of(&self, g: GlobalId) -> Option<&str> {
        let file = self.globals.file_of(g);
        if file == self.file {
            // (Rows are added in order, and what `GlobalTable::rewind` takes out again was added within one module. So the item is the module's that was begun last at or before its row.)
            let begun = (self.modules_begun.iter().rev()).find(|(from, _)| *from <= g.0);
            return begun
                .map(|(_, module)| module.as_str())
                .or(self.module_name.as_deref());
        }
        if file == crate::session::PRIM_FILE {
            return Some(crate::session::PRIM_MODULE_NAME);
        }
        self.module_of_the_file(file)
    }

    /// The item `g`, which the sentence spells `spelled`. Its whole name is its module's name and then its own ([`crate::session::Checked::kernel_name`]): the name by which the kernel
    /// holds it, or would if it held such a thing (of a `ruleset` and a tactic it never hears). It has one where this check knows the module.
    pub(super) fn item(&self, g: GlobalId, spelled: String) -> NamedItem {
        let (home, row) = (self.home_of(g), self.globals.get(g));
        let whole = home.map(|home| match row.kind {
            // (a field's row has the field's name alone; the kernel holds its projection function behind the record's name)
            GlobalKind::Field { record, .. } => {
                format!("{home}.{}.{}", self.globals.get(record).name, row.name)
            }
            _ => format!("{home}.{}", row.name),
        });
        NamedItem::made(whole.as_deref(), home, spelled, false)
    }

    /// The item `g`, which the sentence spells by its own name, with no module before it.
    pub(super) fn item_by_its_own_name(&self, g: GlobalId) -> NamedItem {
        self.item(g, written(self.globals.get(g).name))
    }

    /// [`OwnerBehind`] as data.
    pub(super) fn owner(&self, of: &OwnerBehind<'_>) -> home::Owner {
        home::Owner {
            kind: of.kind.clone(),
            item: self.item(of.item, of.written.to_string()),
        }
    }

    /// The name `step`, which a line writes and a table was asked for, and to which the table's rows `rows` answer. Where one row does, the name is that item's. Where none does, or
    /// several constructors share the spelling, it is a spelling alone.
    pub(super) fn named_by(&self, step: &str, rows: &[&Import]) -> NamedItem {
        match rows {
            [one] => self.item(one.global, written(step)),
            _ => NamedItem::made(None, None, written(step), false),
        }
    }

