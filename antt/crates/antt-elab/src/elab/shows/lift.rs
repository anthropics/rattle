// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `where` functions of a declaration (spec §4.12), as prints and messages know them.

use super::Elab;
use super::determined::How;
use super::meta::Lifted;
use crate::ast::ImplicitBinder;
use crate::token::TokIx;

/// A `where`-bound function, lifted: what a `Head::Where` naming it needs.
#[derive(Clone, Debug)]
pub struct WhereFn {
    pub name: String,
    pub lifted: Lifted,
    /// its own signature's implicit skeleton and determinedness (spec §4.11), for its arguments
    pub telescope: Vec<Option<ImplicitBinder>>,
    pub determined: Vec<Option<How>>,
    /// the token of its name
    pub at: TokIx,
    /// How many binders its block stands beneath. `None`: a print does not name it, since its name stands in no text, or the clause with its blocks declares that name again.
    pub shown_from: Option<u32>,
}

/// What the name of each `where`-bound function means at one place in a declaration, by the token of its signature's name. A block under a
/// disjunction, `[ i = 1 ∨ j = 0 ]`, is elaborated once in each branch, and its functions are lifted anew each time. So text that is read
/// later than the text around it needs the table of its own place. A copy is one pointer.
#[derive(Clone, Default)]
pub struct WhereFns(super::idmap::IdMap<std::rc::Rc<WhereFn>>);

