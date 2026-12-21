// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Layout`: a line begins at a column where no line may begin.

use super::parse::Token;
use super::{Worded, Wording};

shaped! {
/// What is found. The error's place is the line's first token. Columns are counted from 1.
pub enum Finding in Layout {
    /// A line begins inside the block that it follows, left of that block's items and right of the enclosing block's.
    LineBetweenTwoBlocks = "line-between-two-blocks" {
        column: u32,
        /// where the items of the block that it follows begin
        items_column: u32,
        /// where the items of the enclosing block begin
        enclosing_column: u32,
    },
    /// A line would go on a block that was opened at or left of a block around it, and does not begin right of that one's items.
    LineInABlockOpenedTooFarLeft = "line-in-a-block-opened-too-far-left" {
        column: u32,
        /// where the items of the block that it would go on begin
        items_column: u32,
        /// where the items of the block around that one begin
        enclosing_column: u32,
    },
    /// A line begins left of the file's first declaration.
    LineLeftOfTheFirstDeclaration = "line-left-of-the-first-declaration" {
        column: u32,
        first_column: u32,
    },
    /// A line is indented under a `mod` header that does not end in `where`.
    LineUnderAModuleHeaderWithNoWhere = "line-under-a-module-header-with-no-where" {
        header_at: crate::message::Place,
    },
    /// A line begins at or left of the enclosing block's column while a bracket is open.
    LineWithABracketOpen = "line-with-a-bracket-open" {
        column: u32,
        block_column: u32,
        opener: Token,
        opened_at: crate::message::Place,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::LineBetweenTwoBlocks {
                column,
                items_column,
                enclosing_column,
            } => {
                to.words("this line starts at column ")
                    .number((*column).into())
                    .words(", inside the block it follows (whose items start at column ")
