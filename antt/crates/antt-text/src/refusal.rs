// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a kernel refusal says, printed from its parts (`antt_terms::Error::parts`).

use crate::print::{Printer, SHOWN_BYTES};
use antt_terms::error::{Part, Shown};
use antt_terms::published::Showing;
use antt_terms::store::Resource;
use antt_terms::syntax::TmId;
use antt_terms::{Error, ErrorKind};

/// What `refused` says. `over` is the `Showing` of whatever refused: `Globals::showing` after one of a session's
/// admitting calls, `Worker::last_check` after a worker's check. At most
/// [`SHOWN_BYTES`] of each term are printed, and a term that nests too deep for the stack reads
/// [`crate::session::TOO_DEEP`]: the refusal stands whether or not it can be shown. Call it while the refusal's handles
/// are good (`antt_terms::error::Shown::term`).
///
/// # Panics
/// On a handle that is no longer good. If `refused` is another session's. If the calling thread is not the one that
/// checked.
#[cold]
#[inline(never)]
pub fn words(refused: &Error, over: Showing<'_>) -> String {
    let over = over.of(refused);
    let printer = |shown: &Shown| {
        Printer::new(over.terms(), over.items(), over.stack())
            .with_level_names(shown.level_names().to_vec())
            .with_output_cap(SHOWN_BYTES)
    };
    let all: Vec<&Shown> = (refused.parts().iter())
        .filter_map(|part| match part {
            Part::Term(shown) => Some(shown),
            _ => None,
        })
        .collect();
    // One name for each variable in all the terms, if each term's context is a prefix of the deepest. The nearest binder of a name has it, as in the text at the shallowest term.
    let deepest = (all.iter().max_by_key(|shown| shown.names().len()))
        .filter(|deepest| (all.iter()).all(|shown| deepest.names().starts_with(shown.names())));
    let scope = deepest.and_then(|deepest| {
        let hints: Vec<_> = deepest.names().iter().copied().map(Some).collect();
        let named = |k: &usize| !matches!(&*over.terms().name_str(deepest.names()[*k]), "" | "_");
        let shared = all.iter().map(|shown| shown.names().len()).min()?;
        let first: Vec<usize> = (0..shared).rev().filter(named).collect();
        let late: Vec<usize> = (0..hints.len()).filter(|k| !named(k)).collect();
        let terms: Vec<TmId> = all.iter().map(|shown| shown.term()).collect();
        let scope = || printer(deepest).scope(&hints, &first, &late, &[], &terms);
        antt_terms::store::catch_resource_limit(scope).ok()
    });
    let one = |part: &Part| match part {
        Part::Words(words) => words.clone(),
        Part::Limit(limit) => crate::words::in_words(limit).to_string(),
        Part::Term(shown) => antt_terms::store::catch_resource_limit(|| match &scope {
            Some(scope) => printer(shown).term_in_at(scope, shown.names().len(), shown.term()),
            None => printer(shown).term(shown.names(), shown.term()),
        })
        .unwrap_or_else(|limit| match limit.resource {
            Resource::Stack => crate::session::TOO_DEEP.to_string(),
            // (the printer raises no other; whatever does is not this function's to swallow)
            _ => std::panic::resume_unwind(Box::new(limit)),
        }),
    };
    refused.parts().iter().map(one).collect()
}

/// A kernel refusal with its words printed: the public fields of [`antt_terms::Error`], and `message` as [`words`] gives it.
/// It holds no handle that is needed to read it, so it can be kept, sent and reworded. The front ends also make
/// their own, for what they refuse in the kernel's kinds.
#[derive(Clone, Debug)]
pub struct Refusal {
    pub kind: ErrorKind,
