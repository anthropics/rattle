



                    .clause(opener)
                    .number((*block_column).into())
                    .number((*block_column).into())
                    .number((*block_column).into())
                    .number((*column).into())
                    .number((*column).into())
                    .number((*column).into())
                    .number((*column).into())
                    .number((*enclosing_column).into())
                    .number((*enclosing_column).into())
                    .number((*first_column).into())
                    .number((*items_column).into())
                    .number((*items_column).into())
                    .number((*items_column).into());
                    .place(*header_at)
                    .place(*opened_at)
                    .words(" (only the matching closing bracket may stand at column ")
                    .words(" as a member would be, but that header does not end in `where`; write `mod _ (…) where` and put the members under it");
                    .words(" behind a bracket of several lines, and not of the block around it. Begin the inner block on a line of its own, indented past column ")
                    .words(" is still open; indent it past column ")
                    .words(" opened at ")
                    .words(") but left of those items; a new declaration of the enclosing block starts at column ")
                    .words(")");
                    .words("); top-level declarations all start at that column");
                    .words(", a continuation line is indented past column ")
                    .words(", at or left of the enclosing block's column ")
                    .words(", but the ")
                    .words(", inside the block it follows (whose items start at column ")
                    .words(", left of the file's first declaration (column ")
                    .words(", would be read as part of the inner block above, which begins at column ")
                    .words("; a `do` block may also stand in parentheses");
                block_column,
                column,
                column,
                column,
                column,
                enclosing_column,
                enclosing_column,
                first_column,
                items_column,
                items_column,
                opened_at,
                opener,
                to.words("this line is indented under the header at ")
                to.words("this line starts at column ")
                to.words("this line starts at column ")
                to.words("this line starts at column ")
                to.words("this line, at column ")
            Finding::LineBetweenTwoBlocks {
            Finding::LineInABlockOpenedTooFarLeft {
            Finding::LineLeftOfTheFirstDeclaration {
            Finding::LineUnderAModuleHeaderWithNoWhere { header_at } => {
            Finding::LineWithABracketOpen {
            }
            }
            }
            }
            }
            } => {
            } => {
            } => {
            } => {
        /// where the items of the block around that one begin
        /// where the items of the block that it follows begin
        /// where the items of the block that it would go on begin
        /// where the items of the enclosing block begin
        block_column: u32,
        column: u32,
        column: u32,
        column: u32,
        column: u32,
        enclosing_column: u32,
        enclosing_column: u32,
        first_column: u32,
        header_at: crate::message::Place,
        items_column: u32,
        items_column: u32,
        match self {
        opened_at: crate::message::Place,
        opener: Token,
        }
    /// A line begins at or left of the enclosing block's column while a bracket is open.
    /// A line begins inside the block that it follows, left of that block's items and right of the enclosing block's.
    /// A line begins left of the file's first declaration.
    /// A line is indented under a `mod` header that does not end in `where`.
    /// A line would go on a block that was opened at or left of a block around it, and does not begin right of that one's items.
    fn word(&self, to: &mut Wording) {
    LineBetweenTwoBlocks = "line-between-two-blocks" {
    LineInABlockOpenedTooFarLeft = "line-in-a-block-opened-too-far-left" {
    LineLeftOfTheFirstDeclaration = "line-left-of-the-first-declaration" {
    LineUnderAModuleHeaderWithNoWhere = "line-under-a-module-header-with-no-where" {
    LineWithABracketOpen = "line-with-a-bracket-open" {
    }
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `Layout`: a line begins at a column where no line may begin.
/// What is found. The error's place is the line's first token. Columns are counted from 1.
impl Worded for Finding {
pub enum Finding in Layout {
shaped! {
use super::parse::Token;
use super::{Worded, Wording};
}
}
}
