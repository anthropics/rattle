// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The library behind `nat` knows nothing of the kernel's stack budget. So a call that starts just above
//! the budget's floor must fit into `StackBudget::MARGIN`.
//!
//! The test fills a stretch of its own thread's stack with one byte, makes the call, and reads the stretch back through
//! `/proc/self/mem`. The thread's stack is eight margins long, so a call that takes too much is reported, not a crash.
#![cfg(target_os = "linux")]

use antt_native::nat::{DIV, MOD, MUL, Nat, OPS, POW};
use antt_terms::StackBudget;
use antt_terms::native::ScalarLiterals;
use std::hint::black_box;
use std::os::unix::fs::FileExt;

const FILL: u8 = 0xA5;
const FILLED: usize = StackBudget::MARGIN;

/// Fills the stack below the caller's frame, and gives the lowest address filled.
#[inline(never)]
fn fill() -> usize {
    let mut stretch = [FILL; FILLED];
    black_box(&mut stretch).as_ptr().addr()
}

/// How many bytes of stack `call` wrote to, to within a frame or two; `FILLED` if it took them all.
#[inline(never)]
fn stack_taken(call: &mut dyn FnMut()) -> usize {
    let memory = std::fs::File::open("/proc/self/mem")
        .expect("cannot open /proc/self/mem, through which this test reads its stack");
    let mut read = vec![0; FILLED];
    let lowest = fill();
    call();
    (memory.read_exact_at(&mut read, lowest as u64))
        .expect("cannot read the stretch of stack back through /proc/self/mem");
    FILLED - read.iter().take_while(|byte| **byte == FILL).count()
}

/// A number of `limbs` 64-bit words whose highest bit is clear, so that a division has to shift its operands.
fn number(limbs: usize, seed: u64) -> Vec<u8> {
    let mut state = seed;
    let mut bytes: Vec<u8> = (0..limbs * 8)
        .map(|_| {
            state = (state.wrapping_mul(6_364_136_223_846_793_005))
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 56) as u8
        })
        .collect();
    bytes[limbs * 8 - 1] = 1;
    bytes
}

#[test]
