






                        black_box(Nat.reduce(POW, &[&x, &[exponent]]));
                    black_box(Nat.parse(&text));
                    black_box(Nat.reduce(op, &[&x, &y]));
                    measure(format!("{m} limbs to the power {exponent}"), &mut || {
                    });
                .wrapping_add(1_442_695_040_888_963_407);
                for exponent in [2, 3, 5, 10] {
                let mut text = String::new();
                measure(format!("parsing {m} limbs"), &mut || {
                measure(format!("printing {m} limbs"), &mut || text = Nat.print(&x));
                measure(format!("{} on {m} and {n} limbs", OPS[op]), &mut || {
                }
                });
                });
            "the measure is off, so this test shows nothing: a frame of 100,000 bytes was read as {known}"
            (100_000..110_000).contains(&known),
            (state >> 56) as u8
            black_box(&mut [0u8; 100_000]);
            for op in [MUL, DIV, MOD] {
            if n == 1 || n == m {
            let (x, y) = (number(m, 1), number(n, 2));
            most = std::mem::take(&mut most).max((stack_taken(call), what));
            sizes().flat_map(|m| sizes().take_while(move |n| *n <= m).map(move |n| (m, n))),
            state = (state.wrapping_mul(6_364_136_223_846_793_005))
            std::iter::successors(Some(64usize), |n| Some(n + n / 5)).take_while(|n| *n < 20_000)
            }
            }
         the kernel's last check of the stack. Find out why the need grew, or raise the margin.",
        "`nat` took {bytes} bytes of stack for {what}, a third or more of `StackBudget::MARGIN` ({} bytes), the room kept free below \
        );
        );
        .collect();
        .expect("cannot open /proc/self/mem, through which this test reads its stack");
        .expect("cannot read the stretch of stack back through /proc/self/mem");
        .expect("the measuring thread panicked; its message stands above");
        .map(|_| {
        // (one pair with a divisor of one word, which the sizes below don't hold)
        assert!(
        bytes < StackBudget::MARGIN / 3,
        for (m, n) in pairs {
        let known = stack_taken(&mut || {
        let mut measure = |what: String, call: &mut dyn FnMut()| {
        let mut most = (0, String::new());
        let mut pairs = vec![(4000, 1)];
        let sizes = || {
        most
        pairs.extend(
        StackBudget::MARGIN
        }
        })
        });
        };
        };
    (memory.read_exact_at(&mut read, lowest as u64))
    );
    assert!(
    black_box(&mut stretch).as_ptr().addr()
    bytes
    bytes[limbs * 8 - 1] = 1;
    call();
    eprintln!("the most stack: {bytes} bytes, for {what}");
    FILLED - read.iter().take_while(|byte| **byte == FILL).count()
    let (bytes, what) = (measured.unwrap().join())
    let lowest = fill();
    let measured = on_a_long_stack.spawn(|| {
    let memory = std::fs::File::open("/proc/self/mem")
    let mut bytes: Vec<u8> = (0..limbs * 8)
    let mut read = vec![0; FILLED];
    let mut state = seed;
    let mut stretch = [FILL; FILLED];
    let on_a_long_stack = std::thread::Builder::new().stack_size(8 * StackBudget::MARGIN);
    });
#![cfg(target_os = "linux")]
#[inline(never)]
#[inline(never)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `/proc/self/mem`. The thread's stack is eight margins long, so a call that takes too much is reported, not a crash.
//! the budget's floor must fit into `StackBudget::MARGIN`.
//! The library behind `nat` knows nothing of the kernel's stack budget. So a call that starts just above
//! The test fills a stretch of its own thread's stack with one byte, makes the call, and reads the stretch back through
/// A number of `limbs` 64-bit words whose highest bit is clear, so that a division has to shift its operands.
/// Fills the stack below the caller's frame, and gives the lowest address filled.
/// How many bytes of stack `call` wrote to, to within a frame or two; `FILLED` if it took them all.
const FILL: u8 = 0xA5;
const FILLED: usize = StackBudget::MARGIN;
fn fill() -> usize {
fn no_call_takes_a_third_of_the_margin() {
fn number(limbs: usize, seed: u64) -> Vec<u8> {
fn stack_taken(call: &mut dyn FnMut()) -> usize {
use antt_native::nat::{DIV, MOD, MUL, Nat, OPS, POW};
use antt_terms::native::ScalarLiterals;
use antt_terms::StackBudget;
use std::hint::black_box;
use std::os::unix::fs::FileExt;
}
}
}
}
