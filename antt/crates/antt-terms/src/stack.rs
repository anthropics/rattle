// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The stack budget: how far down the running thread's stack reaches, so that recursion as deep
//! as the input is refused with an error while there is still stack left, instead of running into
//! the guard page, which Rust can only report by aborting the whole process.
//!
//! The policy is a thread with a large reserved stack ([`crate::with_large_stack`]); this module is
//! what happens at its end. The thread measures, in its first frame, where its stack starts
//! ([`StackBudget::at_thread_entry`]). The budget travels as a value, a field of the task's
//! [`crate::store::Limits`], to the deep recursions, which compare the address of a local against its
//! floor ([`StackBudget::exhausted`]).
//!
//! Every recursion whose depth follows a term probes at least once per level, because any probed
//! recursion can be padded by syntax alone to within the margin of the floor. The sites in this crate
//! are the scope walk, which counts a step there and unwinds with `store::ResourceLimitExceeded`, and
//! the two readers of a boundary face (`data.rs`), which keep counts of their own against the step
//! limit and return a refusal. The other walkers over a caller's terms are worklists. What reads a cofibration
//! as a formula (`Terms::fold_cof`, `CofF::fold`, a formula's drop, comparison and printing) uses an
//! amount of stack that does not grow with the formula's nesting.
//!
//! The floor is not exact. It is derived from an address near the top of the stack, not at it, and
//! the recursion between two probes, the panic machinery and the drop guards that run during an
//! unwind all need room below the last probe that passed; [`StackBudget::MARGIN`] covers both. So an
//! input within a margin's worth of frames of the limit may pass on one build and be refused on another.

/// Where the current thread's usable stack ends. `Copy`; compare with
/// [`StackBudget::exhausted`]. It has no default: the caller chooses. [`StackBudget::UNLIMITED`] never
/// reports exhaustion. It is for callers on a thread whose size they do not know (unit tests on the
/// harness's threads), who are left with the operating system's guard page.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StackBudget {
    /// Addresses below this are off limits (0: no limit).
    floor: usize,
    /// The stack size this budget was made for, for the error message.
    bytes: usize,
    /// Whose stack this is: a budget is only meaningful on the thread it was measured on, and a
    /// task opened, a data declaration prepared or a printer made with another thread's
    /// ([`StackBudget::check_thread`]) is a plumbing bug, caught there rather than as a
    /// spurious refusal or a missed one.
    thread: Option<std::thread::ThreadId>,
}

impl StackBudget {
    /// No probe ever fires.
    pub const UNLIMITED: StackBudget = StackBudget {
        floor: 0,
        bytes: 0,
        thread: None,
    };

    /// Kept free below the floor: room for the deepest stretch of recursion between two probe
    /// sites, for raising and unwinding the panic, and for the distance between the first frame's
    /// address and the mapping's true top. Generous on purpose; it is taken from a 1 GiB reservation.
    pub const MARGIN: usize = 1 << 20;

    /// The budget of the CURRENT thread, whose stack is `stack_bytes` long, measured from here:
    /// call it in the thread's first frame (as [`crate::with_large_stack`] does) — called deeper,
    /// it OVER-estimates what is left by the depth it is called at, eating into the margin.
    /// Stacks grow downward on every target the kernel is built for, which is the one assumption
    /// made. A stack not comfortably larger than [`StackBudget::MARGIN`] has no room to run in.
    #[inline(never)]
    #[must_use]
    pub fn at_thread_entry(stack_bytes: usize) -> StackBudget {
        debug_assert!(
            stack_bytes >= 2 * Self::MARGIN,
            "a {stack_bytes}-byte stack leaves nothing after the probe's margin"
        );
        let here = stack_address();
        StackBudget {
            floor: here
                .saturating_sub(stack_bytes)
                .saturating_add(Self::MARGIN),
            bytes: stack_bytes,
            thread: Some(std::thread::current().id()),
        }
    }

    /// Panic unless this budget is unlimited or was measured on the current thread (see the
    /// field). It looks up the current thread, so call it once where a budget is taken up, never
    /// at each probe.
    #[inline]
    pub fn check_thread(self) {
        if let Some(t) = self.thread {
            assert_eq!(
                t,
                std::thread::current().id(),
