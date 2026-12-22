









                     Showing of what refused it: {refused}"
                    "Refusal::of_words was given a refusal that shows a term; print it with Refusal::of and the \
                ),
                Part::Limit(limit) => message.push_str(&crate::words::in_words(limit).to_string()),
                Part::Term(_) => panic!(
                Part::Words(words) => message.push_str(words),
            .with_level_names(shown.level_names().to_vec())
            .with_output_cap(SHOWN_BYTES)
            // (the printer raises no other; whatever does is not this function's to swallow)
            _ => None,
            _ => std::panic::resume_unwind(Box::new(limit)),
            kind,
            kind: refused.kind,
            kind: refused.kind,
            limit: None,
            limit: refused.limit,
            limit: refused.limit,
            match part {
            message,
            message: message.into(),
            message: words(&refused, over),
            None => printer(shown).term(shown.names(), shown.term()),
            None => self.message.clone(),
            Part::Term(shown) => Some(shown),
            Resource::Stack => crate::session::TOO_DEEP.to_string(),
            Some(flag) => format!("{}; {flag}", self.message),
            Some(scope) => printer(shown).term_in_at(scope, shown.names().len(), shown.term()),
            term: None,
            term: refused.term,
            term: refused.term,
            }
        .collect();
        .filter(|deepest| (all.iter()).all(|shown| deepest.names().starts_with(shown.names())));
        .filter_map(|part| match part {
        .unwrap_or_else(|limit| match limit.resource {
        antt_terms::store::catch_resource_limit(scope).ok()
        for part in refused.parts() {
        let first: Vec<usize> = (0..shared).rev().filter(named).collect();
        let hints: Vec<_> = deepest.names().iter().copied().map(Some).collect();
        let late: Vec<usize> = (0..hints.len()).filter(|k| !named(k)).collect();
        let mut message = String::new();
        let named = |k: &usize| !matches!(&*over.terms().name_str(deepest.names()[*k]), "" | "_");
        let scope = || printer(deepest).scope(&hints, &first, &late, &[], &terms);
        let shared = all.iter().map(|shown| shown.names().len()).min()?;
        let terms: Vec<TmId> = all.iter().map(|shown| shown.term()).collect();
        match self.limit.and_then(crate::words::the_commands_flag) {
        Part::Limit(limit) => crate::words::in_words(limit).to_string(),
        Part::Term(shown) => antt_terms::store::catch_resource_limit(|| match &scope {
        Part::Words(words) => words.clone(),
        Printer::new(over.terms(), over.items(), over.stack())
        Refusal {
        Refusal {
        Refusal {
        write!(f, "{:?}: {}", self.kind, self.message)
        }
        }
        }
        }
        }
        })
        })
        }),
    #[cold]
    #[inline(never)]
    // One name for each variable in all the terms, if each term's context is a prefix of the deepest. The nearest binder of a name has it, as in the text at the shallowest term.
    ///
    /// # Panics
    /// ([`crate::words::the_commands_flag`]): what the command shows its user.
    /// `refused`, printed at once ([`words`], which says what `over` is and when this panics).
    /// A refusal that shows no term: a task's own limit, a name taken twice, what the scope pass refuses.
    /// for an [`ErrorKind::ResourceLimit`], where it is known: which limit was met
    /// If it shows one.
    /// The message, and after it the flag of the `antt` command that sets the limit which was met, if one does
    /// the offending subterm, if the kernel named one
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let all: Vec<&Shown> = (refused.parts().iter())
    let deepest = (all.iter().max_by_key(|shown| shown.names().len()))
    let one = |part: &Part| match part {
    let over = over.of(refused);
    let printer = |shown: &Shown| {
    let scope = deepest.and_then(|deepest| {
    pub fn for_the_command(&self) -> String {
    pub fn new(kind: ErrorKind, message: impl Into<String>) -> Refusal {
    pub fn of(refused: Error, over: Showing<'_>) -> Refusal {
    pub fn of_words(refused: Error) -> Refusal {
    pub kind: ErrorKind,
    pub limit: Option<Resource>,
    pub message: String,
    pub term: Option<TmId>,
    refused.parts().iter().map(one).collect()
    }
    }
    }
    }
    }
    });
    };
    };
#[cold]
#[derive(Clone, Debug)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a kernel refusal says, printed from its parts (`antt_terms::Error::parts`).
///
/// # Panics
/// [`crate::session::TOO_DEEP`]: the refusal stands whether or not it can be shown. Call it while the refusal's handles
/// [`SHOWN_BYTES`] of each term are printed, and a term that nests too deep for the stack reads
/// A kernel refusal with its words printed: the public fields of [`antt_terms::Error`], and `message` as [`words`] gives it.
/// admitting calls, `Worker::last_check` after a worker's check. At most
/// are good (`antt_terms::error::Shown::term`).
/// checked.
/// It holds no handle that is needed to read it, so it can be kept, sent and reworded. The front ends also make
/// On a handle that is no longer good. If `refused` is another session's. If the calling thread is not the one that
/// their own, for what they refuse in the kernel's kinds.
/// What `refused` says. `over` is the `Showing` of whatever refused: `Globals::showing` after one of a session's
impl Refusal {
impl std::error::Error for Refusal {}
impl std::fmt::Display for Refusal {
pub fn words(refused: &Error, over: Showing<'_>) -> String {
pub struct Refusal {
use antt_terms::error::{Part, Shown};
use antt_terms::published::Showing;
use antt_terms::store::Resource;
use antt_terms::syntax::TmId;
use antt_terms::{Error, ErrorKind};
use crate::print::{Printer, SHOWN_BYTES};
}
}
}
}
