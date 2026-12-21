// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The refusals of a module that stands as judged. Its line in the record (`crate::judged`) says them, in place of the `skipped` line of its file's head, and so
//! they hold under the line's deep mark: the build, the limits, and the texts of all that the module reaches.

use super::*;
use crate::artifact::{Head, Says};
use crate::wire::Wire;

pub(crate) struct KeptRefusals {
    /// the `head` line of the checked file that was written with them
    head: Vec<u8>,
    /// the reports of all that was not admitted, as they stood when the check was over
    pub rows: Vec<DeclReport>,
}

crate::wire!(struct KeptRefusals { head, rows });

/// What such a saying begins with. The bytes follow, a character for each: eight for [`room`], the value, and eight for a checksum.
const MARK: &str = "kept ";

/// The note on a kept refusal at the step limit.
pub(crate) const MET_EARLIER: &str = "an earlier check met this limit, and antt did not try again: nothing that the declaration reaches has changed. To try again, check without the cache, or under a higher step limit";

fn sum(bytes: &[u8]) -> [u8; 8] {
    let mut sum = crate::checksum::Xxh64::new();
    sum.update(bytes);
    sum.finish().to_le_bytes()
}

/// How much room the process's address-space limit leaves a term arena. No key holds it. A display that meets it says less, so words serve no run with more room than their maker's.
pub(crate) fn room() -> u64 {
    antt_terms::syntax::ArenaCapacity::for_this_process().nodes as u64
}

/// `value` as a line says it, behind `mark`.
fn said_as<T: Wire>(mark: &str, value: &T) -> Option<String> {
    let bytes = [&room().to_le_bytes()[..], &crate::wire::bytes_of(value)?].concat();
    let bytes = bytes.iter().copied().chain(sum(&bytes)).map(char::from);
    Some(mark.chars().chain(bytes).collect())
}

fn read_as<T: Wire>(mark: &str, saying: &str) -> Option<T> {
    let bytes = (saying.strip_prefix(mark)?.chars()).map(|c| u8::try_from(c).ok());
    let bytes = bytes.collect::<Option<Vec<u8>>>()?;
    let (bytes, stated) = bytes.split_last_chunk::<8>()?;
    let (made_in, value) = bytes.split_first_chunk::<8>()?;
    let holds = sum(bytes) == *stated && u64::from_le_bytes(*made_in) >= room();
    holds.then(|| crate::wire::value_of(value))?
}

/// What stopped a root before its first declaration. Such a module has no checked file, so its line says all that its report has.
pub(super) struct KeptStop {
    /// the paths that led to no module that could be had, and the children that it declares: each run asks about them again ([`super::what_is_at`])
    pub lost: Vec<String>,
    pub stopped: ElabError,
    pub walked: Vec<crate::scope::Walked>,
    pub handles: Vec<crate::span::Handle>,
}

crate::wire!(struct KeptStop { lost, stopped, walked, handles });

const STOPPED: &str = "stopped ";

impl KeptStop {
    pub(super) fn read(says: Option<[&str; crate::artifact::SAID]>) -> Option<KeptStop> {
        read_as(STOPPED, says?[6])
    }

    /// What the line of `report`'s module says. `None`: the report has more than that, or the error cannot be read back.
    pub(super) fn saying(report: &ModuleReport, lost: Vec<String>) -> Option<Says> {
        let nothing_else = report.decls.is_empty()
            && report.caught.is_empty()
            && report.unused.is_empty()
            && report.header_warnings.is_empty()
            && report.rests_on.is_empty();
        let kept = KeptStop {
            lost,
            stopped: report.stopped.clone().filter(|_| nothing_else)?,
            walked: report.walked.clone(),
            handles: report.handles.clone(),
        };
        let mut says = Says::default();
        says[6] = said_as(STOPPED, &kept)?;
        read_as::<KeptStop>(STOPPED, &says[6]).map(|_| says)
    }
}

impl KeptRefusals {
    pub(crate) fn is_said_by(saying: &str) -> bool {
        saying.starts_with(MARK)
    }

    pub(crate) fn read(saying: &str) -> Option<KeptRefusals> {
        read_as(MARK, saying).filter(|kept: &KeptRefusals| !kept.rows.is_empty())
    }

    /// Whether the checked file that begins with `file` is the one that they were written with.
    pub(in crate::session) fn go_with(&self, file: &[u8]) -> bool {
        crate::artifact::seal_of(file) == Some(&self.head)
    }

    /// Of a file that a lower step of a build wrote, and that this check cannot make again ([`crate::carried`]): the names that it states as refused, without the words, and what was skipped.
    pub(in crate::session) fn of_a_lower_step(head: Head<'_>, src: &str) -> Option<KeptRefusals> {
        let mut rows = head.skipped_rows(src).ok()?;
        rows.extend(head.refused().iter().map(|name| {
            let (kind, at) = (crate::report::DeclKind::Definition, Span::default());
            let mut row = DeclReport::new(name.clone(), kind, at, Status::Rejected);
            let why = crate::matter::scope::Finding::RefusedInALowerStep;
            row.errors.push(ElabError::of(at, why));
            row
        }));
