





                        .number(*columns as u64)
                        .number(*most as u64)
                        .words(" (which says nothing about whether the text type-checks)");
                        .words(" columns, past the formatter's limit of ")
                    .advice()
                    .name(&module.0)
                    .name(&module.0)
                    .name(set)
                    .not_yet(why)
                    .not_yet(why);
                    .number(*most as u64)
                    .number(*stack_mib)
                    .number(*stack_mib)
                    .words(" entries, with the sets that it lists written out (a fixed limit of antt, not a judgment about the input)")
                    .words(" MiB of stack the checker runs with — it is nested deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)");
                    .words(" MiB of stack the checker runs with — they nest deeper than the reader can follow (a limit of this build of the checker, not a judgment about the input; inputs close to it may pass on one build and not another)");
                    .words(". Give this run those limits, or run the lower steps under this run's");
                    .words("` stands for more than ")
                    .words("`: taking in what a lower step of the build wrote of it went over one of this run's limits: ")
                    .words("`: what a lower step of the build wrote of it was made under other limits than this run's, and the module cannot be checked again here: ")
                    .words("name smaller sets in this list");
                    .words(crate::build::NUMBERS_FOR_BLOCKS);
                    to.words("deep nesting: formatting would indent the line that holds this by ")
                    to.words("nest what stands around it less deeply");
                .advice()
                .english(|to| {
                quotes_the_sentence_of(to, *limit);
                quotes_the_sentence_of(to, Some(*limit));
                to.english(|to| {
                to.words("`")
                to.words("deep nesting: reading this needs more than the ")
                to.words("deep nesting: resolving the operators in this needs more than the ")
                to.words("deep nesting: the checker's stack ran out on a first reading of this file, so antt cannot tell which modules the file names (a limit of this build of the checker, not a judgment about the input)");
                to.words("module `")
                to.words("module `")
                to.words("the front end's builder has no number left for a `mod _` block (a fixed limit of antt, not a judgment about the input): ")
                })
                });
            _ => Limit::Stack,
            Finding::FormattingWouldIndentTooFar { columns, most } => {
            Finding::NoNumberLeftForABlock => Limit::Ids,
            Finding::NoNumberLeftForABlock => {
            Finding::OperatorsNestTooDeep { stack_mib } => {
            Finding::SetStandsForTooManyEntries { .. } => Limit::Rows,
            Finding::SetStandsForTooManyEntries { set, most } => {
            Finding::StackRanOutOnAFirstReadingOfAFile => {
            Finding::TakingInTheWorkOfALowerStepMetALimit { module, limit, why } => {
            Finding::TextNestsTooDeepToRead { stack_mib } => {
            Finding::WorkOfALowerStepMadeUnderHigherLimits { module, limit, why } => {
            }
            }
            }
            }
            }
            }
            }
            }
        /// by so many columns the line would be indented
        /// the limit that does not fit: of steps, of memory, or of the arena
        /// the most entries that a name may stand for
        /// the most that the formatter indents a line by
        /// the stack that the checker runs with, in whole MiB
        /// the stack that the checker runs with, in whole MiB
        _ => Limit::Stack,
        _ => to,
        columns: usize,
        limit: Limit,
        limit: Option<Limit>,
        match self {
        module: Box<NamedModule>,
        module: Box<NamedModule>,
        most: usize,
        most: usize,
        set: Box<NamedItem>,
        Some(Limit::Bytes) => to.speaks_of_raising(RunLimit::Memory),
        Some(Limit::Steps | Limit::Toil) => to.speaks_of_raising(RunLimit::Steps),
        Some(Matter::ResourceLimit(found)) => match **found {
        stack_mib: u64,
        stack_mib: u64,
        why: Box<NotYet>,
        why: Box<NotYet>,
        }
        },
    /// A front end's builder has no number left for a `mod _` block.
    /// A set in a tactic's list stands for more entries than antt writes out. The error's place is the set's name.
    /// Taking in what a lower step of the build wrote of a module went over one of this run's limits. There is no text to check in its place.
    /// The checker's stack ran out where a file was read with nothing elaborated, to find which modules it names. The error's place is the start of the text.
    /// The formatter would indent a line by more columns than it may (`fmt::MAX_INDENT`). It says nothing of whether the text type-checks. The error's place is the line's first token or comment.
    /// The operators of an expression nest deeper than the stack lets the operator parser follow. The error's place is the item at which it gave out, or the whole expression.
    /// The text is nested deeper than the stack lets the reader follow: the lexer where plug-ins' syntaxes nest, the parser, the formatter, or the walk that lists a term's names.
    /// What a lower step of the build wrote of a module was made under another step limit than this run's, with more memory or arena, or for one memory limit alone (which may be lower than this run's), and there is no text to check again under these.
    fn word(&self, to: &mut Wording) {
    FormattingWouldIndentTooFar = "formatting-would-indent-too-far" {
    match limit {
    match refusal.matter() {
    NoNumberLeftForABlock = "no-number-left-for-a-block",
    OperatorsNestTooDeep = "operators-nest-too-deep" {
    SetStandsForTooManyEntries = "set-stands-for-too-many-entries" {
    StackRanOutOnAFirstReadingOfAFile = "stack-ran-out-on-a-first-reading-of-a-file",
    TakingInTheWorkOfALowerStepMetALimit = "taking-in-the-work-of-a-lower-step-met-a-limit" {
    TextNestsTooDeepToRead = "text-nests-too-deep-to-read" {
    WorkOfALowerStepMadeUnderHigherLimits = "work-of-a-lower-step-made-under-higher-limits" {
    }
    }
    },
    },
    },
    },
    },
    },
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `ResourceLimit`: a limit was met, and antt could not tell whether the text is right. So far: a refusal after a try that a limit cut short; what the session finds where it takes in what a lower step of the build wrote of a module, and on a first reading of a file; the reader's and the operator parser's limit, the stack; the formatter's own; and two fixed counts.
//! antt may set, the wording notes which (`Wording::speaks_of_raising`).
//! error's may be set anew afterward, where a module stops for want of an import: `session::for_want_of_an_import`.) Where the words speak of raising a limit that whoever runs
//! Which limit it was is the error's own (`ElabError::limit`), and a field here too where it can be one of several, so that the matter says it by itself: the limit that the WORDS are of. (The
/// The limit that a refusal from before the elaboration has met.
/// The words quote the sentence of `limit`, which calls the limit by its name: so they speak of raising it, if it is one that whoever runs antt may set.
/// What is found.
impl Worded for Finding {
pub enum Finding in ResourceLimit {
pub(crate) fn met_by(refusal: &Message) -> Limit {
pub(super) fn quotes_the_sentence_of(to: &mut Wording, limit: Option<Limit>) {
shaped! {
use crate::elab::error::Limit;
use crate::message::{Message, RunLimit};
use super::{Matter, NamedItem, NamedModule, NotYet, Worded, Wording};
}
}
}
}
}
