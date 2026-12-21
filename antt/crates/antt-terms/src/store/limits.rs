





















                None => (rest.iter().rev()).fold(0, |word, &b| word << 8 | u64::from(b)),
                Some(last) => u64::from_le_bytes(*last) >> (64 - 8 * rest.len()),
            ..self
            arena: None,
            arena: Some(arena),
            Err(other) => std::panic::resume_unwind(other),
            max_bytes: Limits::DEFAULT_MAX_BYTES,
            max_steps: Limits::DEFAULT_MAX_STEPS,
            Ok(limit) => Err(*limit),
            self.write_u64(match bytes.last_chunk::<8>() {
            self.write_u64(u64::from_le_bytes(*c));
            stack,
            });
        (self.arena).unwrap_or_else(crate::syntax::ArenaCapacity::for_this_process)
        // cannot read as a longer key's): string keys — the elaborator's names — cost a round
        // eight bytes a round, the tail zero-padded, then the length (so that a padded tail
        // per eight bytes rather than one per byte
        bytes,
        Err(payload) => match payload.downcast::<ResourceLimitExceeded>() {
        for c in chunks {
        if !rest.is_empty() {
        let (chunks, rest) = bytes.as_chunks::<8>();
        let max_steps = max_steps.min(Limits::MOST_STEPS);
        let max_steps = u64::MAX;
        limit,
        Limits {
        Limits {
        Limits { max_bytes, ..self }
        Limits { max_steps, ..self }
        Limits { max_steps, ..self }
        Limits { stack, ..self }
        Ok(r) => Ok(r),
        resource,
        self.0
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
        self.write_u64(u64::from(x));
        self.write_u64(u64::from(x));
        self.write_u64(x as u64);
        self.write_usize(bytes.len());
        steps: 0,
        u64::from(self.rows) * u64::from(self.row_bytes)
        }
        }
        }
        }
        },
    #[inline]
    /// (`table::refuse_growth`): the process has met its address-space or memory limit (`ulimit -v`,
    /// 8 GiB.
    /// [`Limits::DEFAULT_MAX_BYTES`], [`Limits::DEFAULT_MAX_STEPS`] steps, and an arena sized for the
    /// [`ResourceLimitExceeded`] (`Resource::Steps`), so that a computation that would not
    /// [`ResourceLimitExceeded`], so that a definition too big for the machine is a clean rejection
    /// `ArenaCapacity::for_this_process` gives when the session opens ([`Limits::arena_capacity`]).
    /// `bytes` is 0, and `steps` too outside a task.
    /// `bytes` is 0, and `steps` too outside a task. A full table of the session's is met by later tasks too; a full
    /// `bytes` is what that structure had room for (what it asked for, if new); `limit` is 0, and
    /// `limit` is in rows: [`TOIL_PER_STEP`] for each step of [`Limits::max_steps`].
    /// `limit` is the arena's reserved NODE capacity (the figure `--arena-nodes` sets) when a table
    /// `steps` too outside a task. Raised instead of the allocator's abort, so that the declaration gets its refusal.
    /// `u32::MAX` when a table met the `u32` id space, and 3 × 2³⁰ when the session's scratch ids of one
    /// a container's cap), the one limit here that is the machine's rather than the kernel's.
    /// a rejection of that item, not a process abort. [`StackBudget::UNLIMITED`] probes nothing; the
    /// At most [`Limits::MOST_STEPS`].
    /// below its floor, so that a term nested deeper than the thread's stack can take is
    /// below what was taken already). A refusal raised outside any task says 0.
    /// ceiling that a caller had set: [`super::Tables::set_step_ceiling`]), or what [`Resource`] says.
    /// entries (`table::next_id`; `limit` is in entries). The list knows nothing of the task, so
    /// fewer when one charge of several steps at once would have crossed it; more when a caller had set a ceiling
    /// Fifty million steps.
    /// finish in reasonable time is a rejection of that item, located at it. The count does not
    /// For antt's own fixed text.
    /// How much address space the session's term arena reserves (`syntax::ArenaCapacity`);
    /// is full, 0 when the operating system would not commit more of the reservation,
    /// kind are spent. The arena knows nothing of the task, so
    /// of that definition, not an OOM kill.
    /// One value table's row capacity (`limit` is in rows).
    /// past it an item is refused with `Resource::TermArena`. `None`: what
    /// probe it ([`super::Tables::probe_stack`]) and unwind with [`ResourceLimitExceeded`]
    /// process when the session opens. It takes the budget so that no caller gets an unchecked stack
    /// process.
    /// scratch table goes with its region or its task's arena.
    /// The allocator refused to grow a structure of the task
    /// The body of a definition that is in by its type alone (`globals::DefBody::Withheld`). The figures are 0.
    /// The bytes that the task held (for the byte budget: the count that crossed it).
    /// The bytes that the task holds ([`Limits::max_bytes`]).
    /// The checking thread's stack ([`Limits::stack`]).
    /// The default limits for work on the thread whose budget `stack` is:
    /// The end of the `u32` ids by which a list of the task's, or of the session's, names its
    /// The limit crossed: [`Limits::max_bytes`], the stack's size in bytes, [`Limits::max_steps`] (or the lower
    /// The most bytes a task may hold ([`super::Tables::holds_outside`]): past it the task unwinds with
    /// The most steps a task may take ([`super::Tables::step`]): the step past it unwinds with
    /// The most that [`Limits::with_max_steps`] sets. No task comes to it but by one charge, and counts that reach it can still be added up and shared out.
    /// The session arena's reservation (`syntax::ArenaCapacity`).
    /// The session's term arena (`syntax::SharedTerms`) cannot take more; the payload says how.
    /// The steps the task had taken when the limit — whichever — fired (for the step limit itself: exactly `limit`;
    /// The task's steps ([`Limits::max_steps`]).
    /// The task's toil: rows copied or read again by loops that no step counts.
    /// thread that knows its own size supplies a real one (`with_large_stack`, the parallel checker's
    /// vary with the machine, the build or the thread schedule (`docs/tooling.md`).
    /// What a second look may take that only puts a refusal into words, however high the limit is.
    /// What the arena of a session opened under these limits reserves.
    /// Where the stack of the thread running this task ends ([`StackBudget`]): deep recursions
    /// without saying so: under [`StackBudget::UNLIMITED`], input nested deeply enough aborts the
    /// workers).
    Body,
    fn finish(&self) -> u64 {
    fn write(&mut self, bytes: &[u8]) {
    fn write_u32(&mut self, x: u32) {
    fn write_u64(&mut self, x: u64) {
    fn write_u8(&mut self, x: u8) {
    fn write_usize(&mut self, x: usize) {
    Ids,
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
    Memory,
    pub arena: Option<crate::syntax::ArenaCapacity>,
    pub bytes: u64,
    pub const DEFAULT_MAX_BYTES: u64 = 8 << 30;
    pub const DEFAULT_MAX_STEPS: u64 = 50_000_000;
    pub const fn on(stack: StackBudget) -> Limits {
    pub const fn with_arena(self, arena: crate::syntax::ArenaCapacity) -> Limits {
    pub const fn with_max_bytes(self, max_bytes: u64) -> Limits {
    pub const fn with_no_step_limit(self) -> Limits {
    pub const fn with_stack(self, stack: StackBudget) -> Limits {
    pub const MOST_STEPS: u64 = 10_000_000_000_000_000;
    pub const STEPS_FOR_WORDS: u64 = Limits::DEFAULT_MAX_STEPS / 8;
    pub fn arena_capacity(&self) -> crate::syntax::ArenaCapacity {
    pub fn bytes(&self) -> u64 {
    pub fn with_max_steps(self, max_steps: u64) -> Limits {
    pub limit: u64,
    pub max_bytes: u64,
    pub max_steps: u64,
    pub resource: Resource,
    pub row_bytes: u32,
    pub rows: u32,
    pub stack: StackBudget,
    pub steps: u64,
    pub table: &'static str,
    Rows,
    Stack,
    std::panic::panic_any(ResourceLimitExceeded {
    Steps,
    StoreBytes,
    TermArena(crate::syntax::ArenaFull),
    Toil,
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
    }
    }
    }
    }
    }
    })
#[cold]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Default, Clone, Copy)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A task's limits, the unwind past them, and the hasher of the crate's tables.
/// ([`catch_resource_limit`]), the doors report it as `ErrorKind::ResourceLimit`, and anything else
/// `Err`, resume any other panic untouched. For whatever opens a task, for a ceiling that a task's
/// `f` captured is either discarded on the `Err` path or restored by `f`'s own unwind handling.
/// A fixed, in-crate hasher (Fx-style multiply–rotate): `std`'s `RandomState` is seeded per
/// A task's resource limits. They are passed as a value when the task opens; not a flag, not a static.
/// caller's obligation (this is what the `AssertUnwindSafe` inside asserts on its behalf): whatever
/// else. In this crate: one declaration's names, checked for repeats. Outside it, the tables of `antt_text::hashed`
/// How many rows of toil ([`Resource::Toil`]) a task may do for each step of its step limit.
/// it can unwind where nothing catches it.
/// its seeded one, where some twenty of the elaborator's have yet to go.
/// One table's share of what a task held.
/// owner set inside it, and for a caller of something that raises the payload outside any task. The
/// panicked" line. The same payload raised by code that also runs outside a task (the term arena, a
/// process's panic hook, so a program that links this crate sees the returned error and no "thread
/// process, and nothing here may depend on the process (an iteration over a table must be
/// refused allocation, the end of a list's ids) can unwind where nothing catches it, and does call
/// reproducible run to run). Not for adversarial keys; most keys are the crate's own ids.
/// Run `f`; if it unwinds with [`ResourceLimitExceeded`] — whichever limit's — return that as
/// Some keys are the text's to choose, where a text made to collide would cost time and nothing
/// take this hasher by default, for antt's own ids; those keyed on a text's names are meant for
/// the hook, inside a task too. A kernel reports its own limits in this form ([`crate::behind::Said::Limit`]).
/// The payload with which a task unwinds past a limit. Whatever opens a task catches exactly this payload
/// Unwind with a limit that code met which has no store in hand, and so says no steps. It calls the process's panic hook, since
/// unwinding is raised again. The limits that a store raises itself (bytes, steps, stack) do not call the
/// Which limit a [`ResourceLimitExceeded`] is about.
impl Hasher for FixedHasher {
impl Limits {
impl TableCensus {
pub const TOIL_PER_STEP: u64 = 32;
pub enum Resource {
pub fn catch_resource_limit<R>(f: impl FnOnce() -> R) -> Result<R, ResourceLimitExceeded> {
pub struct FixedHasher(u64);
pub struct Limits {
pub struct ResourceLimitExceeded {
pub struct TableCensus {
pub type FixedState = BuildHasherDefault<FixedHasher>;
pub(crate) fn raise_loudly(resource: Resource, bytes: u64, limit: u64) -> ! {
use crate::stack::StackBudget;
use std::hash::{BuildHasherDefault, Hasher};
}
}
}
}
}
}
}
}
}
