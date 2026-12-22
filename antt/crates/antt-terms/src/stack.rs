












                 on the thread that uses it (StackBudget::at_thread_entry, as with_large_stack does)"
                "StackBudget::check_thread: this budget was measured on another thread; measure one \
                (descend(budget, 0, &mut pad), unlimited)
                .saturating_add(Self::MARGIN),
                .saturating_sub(stack_bytes)
                // a short descent (a thousand frames) that no budget stops
                assert!(budget.is_limited() && !budget.exhausted());
                let budget = StackBudget::at_thread_entry(STACK);
                let mut pad = 0;
                let unlimited = descend(StackBudget::UNLIMITED, 199_000, &mut pad);
                return None;
                return Some(depth);
                std::thread::current().id(),
                t,
            "a {stack_bytes}-byte stack leaves nothing after the probe's margin"
            );
            *pad = pad.wrapping_add(local[(depth % 32) as usize]);
            *pad = pad.wrapping_add(local[0]);
            .join()
            .spawn(|| {
            .stack_size(STACK)
            .unwrap()
            .unwrap();
            // a frame of some size, so that a bounded depth exhausts 4 MiB − margin
            assert_eq!(
            bytes: stack_bytes,
            floor: here
            if budget.exhausted() {
            if depth == 200_000 {
            let local = [depth as u64; 32];
            let r = descend(budget, depth + 1, pad);
            panic!("{fired:?}")
            r
            stack_bytes >= 2 * Self::MARGIN,
            thread: Some(std::thread::current().id()),
            }
            }
            })
        );
        // (4 MiB − 1 MiB of margin) over frames of a few hundred bytes: thousands of levels
        assert!(depth > 1_000, "fired at depth {depth}");
        bytes: 0,
        const STACK: usize = 4 << 20;
        debug_assert!(
        floor: 0,
        fn descend(budget: StackBudget, depth: u32, pad: &mut u64) -> Option<u32> {
        if let Some(t) = self.thread {
        let (Some(depth), None) = fired else {
        let fired = std::thread::Builder::new()
        let here = stack_address();
        self.bytes
        self.floor
        self.floor != 0
        stack_address() < self.floor
        StackBudget {
        thread: None,
        }
        }
        }
        };
    #[inline(always)]
    #[inline(never)]
    #[inline]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[must_use]
    #[test]
    /// ([`StackBudget::check_thread`]) is a plumbing bug, caught there rather than as a
    /// a local whose address escapes makes LLVM give up sibling-call optimization in that
    /// address and the mapping's true top. Generous on purpose; it is taken from a 1 GiB reservation.
    /// Addresses below this are off limits (0: no limit).
    /// and well after it started; the unlimited budget never does.
    /// at each probe.
    /// call it in the thread's first frame (as [`crate::with_large_stack`] does) — called deeper,
    /// field). It looks up the current thread, so call it once where a budget is taken up, never
    /// frame's address, one compare. The address is deliberately NOT taken in the caller's frame:
    /// function. The leaf's frame is a few bytes below the caller's, which only makes the probe that
    /// it OVER-estimates what is left by the depth it is called at, eating into the margin.
    /// Kept free below the floor: room for the deepest stretch of recursion between two probe
    /// made. A stack not comfortably larger than [`StackBudget::MARGIN`] has no room to run in.
    /// much more conservative.
    /// No probe ever fires.
    /// On a small thread, a recursion that probes reports exhaustion long before the guard page,
    /// Panic unless this budget is unlimited or was measured on the current thread (see the
    /// sites, for raising and unwinding the panic, and for the distance between the first frame's
    /// spurious refusal or a missed one.
    /// Stacks grow downward on every target the kernel is built for, which is the one assumption
    /// task opened, a data declaration prepared or a printer made with another thread's
    /// The address below which the stack is off limits (0: no limit).
    /// The budget of the CURRENT thread, whose stack is `stack_bytes` long, measured from here:
    /// The stack size this budget polices (0 for [`StackBudget::UNLIMITED`]).
    /// The stack size this budget was made for, for the error message.
    /// Whether the stack is already past the floor here. One call to a leaf that reports its own
    /// Whether this budget ever fires.
    /// Whose stack this is: a budget is only meaningful on the thread it was measured on, and a
    bytes: usize,
    floor: usize,
    fn the_probe_fires_inside_the_stack_and_only_when_limited() {
    let marker = 0u8;
    pub const MARGIN: usize = 1 << 20;
    pub const UNLIMITED: StackBudget = StackBudget {
    pub fn at_thread_entry(stack_bytes: usize) -> StackBudget {
    pub fn bytes(self) -> usize {
    pub fn check_thread(self) {
    pub fn exhausted(self) -> bool {
    pub fn floor(self) -> usize {
    pub fn is_limited(self) -> bool {
    std::ptr::from_ref(&marker).addr()
    thread: Option<std::thread::ThreadId>,
    use super::StackBudget;
    }
    }
    }
    }
    }
    }
    }
    };
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! ([`StackBudget::at_thread_entry`]). The budget travels as a value, a field of the task's
//! [`crate::store::Limits`], to the deep recursions, which compare the address of a local against its
//! amount of stack that does not grow with the formula's nesting.
//! are the scope walk, which counts a step there and unwinds with `store::ResourceLimitExceeded`, and
//! as a formula (`Terms::fold_cof`, `CofF::fold`, a formula's drop, comparison and printing) uses an
//! as the input is refused with an error while there is still stack left, instead of running into
//! Every recursion whose depth follows a term probes at least once per level, because any probed
//! floor ([`StackBudget::exhausted`]).
//! input within a margin's worth of frames of the limit may pass on one build and be refused on another.
//! limit and return a refusal. The other walkers over a caller's terms are worklists. What reads a cofibration
//! recursion can be padded by syntax alone to within the margin of the floor. The sites in this crate
//! The floor is not exact. It is derived from an address near the top of the stack, not at it, and
//! the guard page, which Rust can only report by aborting the whole process.
//! The policy is a thread with a large reserved stack ([`crate::with_large_stack`]); this module is
//! the recursion between two probes, the panic machinery and the drop guards that run during an
//! The stack budget: how far down the running thread's stack reaches, so that recursion as deep
//! the two readers of a boundary face (`data.rs`), which keep counts of their own against the step
//! unwind all need room below the last probe that passed; [`StackBudget::MARGIN`] covers both. So an
//! what happens at its end. The thread measures, in its first frame, where its stack starts
/// [`StackBudget::exhausted`]. It has no default: the caller chooses. [`StackBudget::UNLIMITED`] never
/// got to. Out of line on purpose — see [`StackBudget::exhausted`].
/// harness's threads), who are left with the operating system's guard page.
/// reports exhaustion. It is for callers on a thread whose size they do not know (unit tests on the
/// The address of this function's own frame (a local in it), as an integer: where the stack has
/// Where the current thread's usable stack ends. `Copy`; compare with
fn stack_address() -> usize {
impl StackBudget {
mod tests {
pub struct StackBudget {
}
}
}
}
