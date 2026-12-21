




                ..CheckOptions::on(stack)
                allow_holes: true,
                for_a_report: true,
            "{:?}",
            && b.time < a.time * 2 * times + Duration::from_millis(100),
            && within(a.bytes, b.bytes, 1 << 21)
            (watch.elapsed(), c)
            bytes: [d.memory.elaboration_peak_bytes, d.memory.kernel_peak_bytes],
            first.is_none_or(|e| e.limit.is_none()),
            first.map(|e| e.words())
            let c = check_file_with(&text, options);
            let options = CheckOptions {
            let watch = super::OnCpu::start();
            steps: [d.steps.elaboration, d.steps.kernel],
            time: one.min(two),
            };
        "[needs a calm machine] {a:?} at {small}, {b:?} at {large}: {times} times or more"
        (a.iter().zip(b)).all(|(a, b)| b < u64::from(times) * floor.max(*a))
        );
        assert!(
        assert_eq!(d.status, want, "{}: {:?}", d.name, first.map(|e| e.words()));
        Cost {
        let ((one, _), (two, c)) = (run(), run());
        let d = c.decls.last().expect("a declaration");
        let first = d.errors.first();
        let run = || {
        within(a.steps, b.steps, 50)
        }
        };
    );
    [small, large]: [usize; 2],
    antt_terms::with_large_stack(move |stack| {
    assert!(
    let (a, b) = (cost(text(small), want), cost(text(large), want));
    let within = |a: [u64; 2], b: [u64; 2], floor: u64| {
    println!("{a:?} at {small}, {b:?} at {large}");
    pub(crate) bytes: [u64; 2],
    pub(crate) steps: [u64; 2],
    pub(crate) time: Duration,
    text: impl Fn(usize) -> String,
    times: u32,
    want: Status,
    })
    };
#[derive(Debug)]
#[track_caller]
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How the cost of a text grows with its size, for tests that guard a cliff.
/// From `text(small)` to `text(large)` steps and bytes grow less than `times`-fold, and the time, which also holds what no step counts, less than twice that.
/// Of one declaration: the steps and the peak bytes of its elaboration and of the kernel's check; and the processor time of the whole text.
/// What the last declaration of `text` costs, which must end as `want` with no limit met. Holes are allowed.
pub(crate) fn cost(text: String, want: Status) -> Cost {
pub(crate) fn grows_less_than(
pub(crate) struct Cost {
use crate::session::{CheckOptions, Status, check_file_with};
use std::time::Duration;
}
}
}
