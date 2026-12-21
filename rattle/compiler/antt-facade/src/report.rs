// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The result of a check.

use std::collections::BTreeSet;
use std::collections::HashMap;
use std::ops::Range;

use antt_elab::elab::error::ElabError;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::report::INTERNAL_NOTE;
use antt_elab::report::is_a_warning;
use antt_elab::session::ModuleReport;
use antt_elab::session::Placed;
use antt_elab::session::Status;
use antt_elab::span::Handle;
use antt_elab::span::Span;

use crate::explain::explain;
use crate::explain::explain_hole;
use crate::handles::Handles;
use crate::outline::Names;
use crate::pieces::without_pieces;
use crate::project::JOINER;

/// The location id of an error that isn't in a file, a snippet or a definition.
pub const NO_LOCATION: u32 = u32::MAX;

/// Marks the error for a generated term that cites a missing item.
pub(crate) const UNDEFINED: Handle = Handle(0);

/// A generated term leaves the level of a snippet to antt, so only the author can write it.
const OPEN_LEVEL: &str = "the text here leaves a universe level open";

pub struct Report(pub(crate) Result<Accepted, Vec<Error>>);

#[derive(Default)]
pub(crate) struct Accepted {
    pub(crate) interface: Vec<u8>,
    pub(crate) computed: Vec<Vec<u8>>,
    pub(crate) axioms: Vec<String>,
}

impl Report {
    pub fn is_accepted(&self) -> bool {
        self.0.is_ok()
    }

    /// It is empty only if the check linked the build. Of whole folders, it is the sum of what the cache has.
    pub fn interface(&self) -> &[u8] {
        self.0.as_ref().map_or(&[], |it| it.interface.as_slice())
    }

    pub fn computed_count(&self) -> usize {
        self.0.as_ref().map_or(0, |it| it.computed.len())
    }

    /// It is empty if the definition doesn't compute to some bytes.
    pub fn computed(&self, index: usize) -> &[u8] {
        let bytes = self.0.as_ref().ok().and_then(|it| it.computed.get(index));
        bytes.map_or(&[], Vec::as_slice)
    }

    /// Each accepted axiom's name, where its library is, and its statement. A check gives none.
    pub fn axioms(&self) -> Names {
        Names(self.0.as_ref().map_or(Vec::new(), |it| it.axioms.clone()))
    }

    pub fn error_count(&self) -> usize {
        self.errors().len()
    }

    pub fn error(&self, index: usize) -> Error {
        self.errors()[index].clone()
    }

    fn errors(&self) -> &[Error] {
        self.0.as_ref().err().map_or(&[], Vec::as_slice)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct Error {
    location_id: u32,
    /// The bytes at fault, if the error is in a file or a snippet.
    range: Option<Range<u32>>,
    is_undefined: bool,
    message: String,
}

impl Error {
    pub fn location_id(&self) -> u32 {
        self.location_id
    }

    pub fn has_range(&self) -> bool {
        self.range.is_some()
    }

    pub fn start(&self) -> u32 {
        self.range.as_ref().map_or(0, |range| range.start)
    }

    pub fn end(&self) -> u32 {
        self.range.as_ref().map_or(0, |range| range.end)
    }

    pub fn is_undefined(&self) -> bool {
        self.is_undefined
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub(crate) fn has_location(&self) -> bool {
        self.location_id != NO_LOCATION
    }

    pub(crate) fn in_file(location_id: u32, range: Range<u32>, message: &str) -> Error {
        Error {
            location_id,
            range: Some(range),
            is_undefined: false,
            message: message.to_string(),
        }
    }

    pub(crate) fn without_location(message: String) -> Error {
        Error {
            location_id: NO_LOCATION,
            range: None,
            is_undefined: false,
            message,
        }
    }
}

