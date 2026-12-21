















            ..TaskState::default()
            0 => ItemRef::Def(DefId(self.id)),
            1 => ItemRef::Data(DataId(self.id)),
            _ => ItemRef::Record(RecordId(self.id)),
            crate::store::table::room_in_set(&mut self.seen);
            ItemRef::Data(x) => (1, x.0),
            ItemRef::Def(d) => (0, d.0),
            ItemRef::Record(r) => (2, r.0),
            self.seen.insert(read);
            self.trace.reads.push(read);
            session,
        &self.trace
        (self.reads.iter().filter(|r| r.kind == ReadKind::Answer)).map(|r| r.item())
        h.write_u64((self.kind as u64) << 40 | u64::from(self.table) << 32 | u64::from(self.id));
        if !self.untraced && !self.seen.contains(&read) {
        let (table, id) = match item {
        let read = Read::of(item, kind);
        match self.table {
        Read { id, table, kind }
        self.session
        self.untraced = true;
        std::mem::take(&mut self.trace)
        TaskState {
        }
        }
        }
        };
    /// (definitions only).
    /// A native extension's code ANSWERED for it. Of a definition: `reduce` was taken in place of
    /// A position in the tables of the session that recorded the read: an id is issued once, so while
    /// content (formation types, constructor telescopes, eliminator types, computation rules).
    /// empty trace.
    /// Its body was looked through (definitions only). Of a symbol: it was assumed, so the interfaces of all that it entails were read.
    /// its body. Of a data declaration: the task met a literal of one of its sorts, written, evaluated,
    /// Its interface: a definition's type and level arity; a data declaration's whole derived
    /// Its rank was compared with another definition's, to choose which of the two to unfold
    /// Listed by [`crate::globals::TrustReport::native_answers`].
    /// opened by `peel` or closed by `construct`. The ordinary read is recorded beside it.
    /// Record a read of `item` — once per (item, kind) per task, in first-read order.
    /// Record no read of this task. Only for a task whose trace nobody takes: an item that was checked and has an empty
    /// Set by `keep_no_trace`: reads are not recorded.
    /// that session lives it finds that item or nothing. Whoever keeps a read for another session keeps the item's name
    /// The [`crate::Globals`] this task was opened for; `View::ev_in` checks it.
    /// The items for which a native extension's code answered ([`ReadKind::Answer`]).
    /// The reads already in `trace`, to record each once. Never iterated: its order must not reach a trace.
    /// The state of a task opened for `session`.
    /// The trace so far, of a task that a limit has stopped. It allocates nothing.
    /// The trace so far.
    /// trace would never be checked again by a cache that goes by traces. Admission on trust calls it: it publishes an
    /// with it ([`crate::published::Items::name_of`]).
    Answer,
    Body,
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
    id: u32,
    Interface,
    pub fn item(self) -> ItemRef {
    pub fn of(item: ItemRef, kind: ReadKind) -> Read {
    pub kind: ReadKind,
    pub reads: Vec<Read>,
    pub(crate) fn answers(&self) -> impl Iterator<Item = ItemRef> + '_ {
    pub(crate) fn keep_no_trace(&mut self) {
    pub(crate) fn new(session: SessionId) -> TaskState {
    pub(crate) fn record(&mut self, item: ItemRef, kind: ReadKind) {
    pub(crate) fn session(&self) -> SessionId {
    pub(crate) fn trace(&self) -> &Trace {
    pub(crate) fn what_was_read(&mut self) -> Trace {
    Rank,
    seen: HashSet<Read, crate::store::FixedState>,
    session: SessionId,
    table: u8,
    trace: Trace,
    untraced: bool,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
#[derive(Clone, Default, PartialEq, Eq, Debug)]
#[derive(Debug, Default)]
#[repr(C, packed)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`Def::trace`, `DataDecl::trace`, `RecordDecl::trace`). A cache outside this crate keys a verdict on them, with a
//! A [`Trace`] lists what a task read of OTHER admitted items, each [`Read`] an item and a kind of read. A kernel reports
//! content hash of each item read (`antt_text::digest`). This crate's own walks record theirs through
//! the accessors of `scope/reads.rs`.
//! The read recorder (`docs/parallelism.md`).
//! the reads on which its answer rests ([`crate::behind::Answer::reads`]), and they are stored with what is admitted
/// One recorded read: which of [`ItemRef`]'s tables, the id there (a `u32` in each, held whole), and the kind. Packed to six bytes, since every checked item keeps its reads.
/// One round of the hasher for the three fields: every traced read is looked up.
/// The reads of one task, deduplicated, in first-read order.
/// The session that a task serves and the trace that it records.
/// What was read of a dependency.
impl Read {
impl std::hash::Hash for Read {
impl TaskState {
impl Trace {
pub enum ReadKind {
pub struct Read {
pub struct Trace {
pub(crate) struct TaskState {
use crate::globals::ItemRef;
use crate::syntax::{DataId, DefId, RecordId};
use crate::value::SessionId;
use std::collections::HashSet;
}
}
}
}
}
}
}
}
