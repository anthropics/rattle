











                    "{what}: children is not what was put in"
                    "{what}: sys_parts is not what was put in"
                    ts.children(system) == args,
                    ts.sys_parts(system) == clauses,
                "{what}: arg_vec is not what was put in"
                );
                );
                // (a system's run is a cofibration and a term for each clause; nothing here is typed)
                assert!(
                assert!(
                assert_eq!(level, level_args[i], "{what}: level_arg_id {i}");
                assert_eq!(ts.arg(run, i), args[i], "{what}: arg {i}");
                assert_eq!(ts.field(field_run, i), fields[i], "{what}: field {i}");
                let clauses: Vec<_> = args.chunks(2).map(|c| (c[0], c[1])).collect();
                let level = ts.level_arg_id(level_run, i);
                ts.arg_vec(run) == args,
            "{what}: (is_scratch, len, is_empty) of the run that args made"
            "{what}: (is_scratch, len, is_empty) of the run that fields made"
            "{what}: (is_scratch, len, is_empty) of the run that level_args made"
            );
            .collect();
            .map(|i| (names[i % names.len()], nodes[(i + 1) % nodes.len()]))
            // (not assert_eq!, which would print both sides: up to two million handles)
            assert!(
            field_run.is_empty(),
            field_run.is_scratch(),
            field_run.len(),
            for i in places(n) {
            if let Some(system) = system {
            let what = format!("{what}, read by {who}");
            level_run.is_empty(),
            level_run.is_scratch(),
            level_run.len(),
            made, due,
            made, due,
            made, due,
            Some((ts, "its writer", system)),
            task.as_ref().map(|t| (t, "a task", None)),
            }
            }
        );
        );
        );
        );
        );
        // (`settle` publishes every run, but of the nodes only those below the arena's open segment,
        // (whether it is scratch, its length, whether it is empty)
        // and the system's node lies in it: a task does not see it)
        ];
        assert_eq!(
        assert_eq!(
        assert_eq!(
        for (ts, who, system) in readers.into_iter().flatten() {
        let args: Vec<_> = (0..n).map(|i| nodes[i % nodes.len()]).collect();
        let due = (scratch, n, n == 0);
        let field_run = ts.fields(&fields);
        let fields: Vec<_> = (0..n)
        let level_args: Vec<_> = (0..n).map(|i| levels[i % levels.len()]).collect();
        let level_run = ts.level_args(&level_args);
        let made = (
        let made = (
        let made = (run.is_scratch(), run.len(), run.is_empty());
        let readers = [
        let run = ts.args(&args);
        let system = (n % 2 == 0).then(|| ts.add(Tm::Sys(run)));
        let task = a_task.map(|open| open());
        let what = format!("{place}, {n} entries");
        Terms::over(ts.shared())
        ts.settle();
        }
    (0..n).step_by(997).chain(n.checked_sub(1))
    0,
    1 << 20,
    1,
    131_074,
    255,
    256,
    257,
    65_535,
    65_536,
    65_537,
    drop(region);
    for n in LENGTHS {
    law(&Terms::over(driver.shared()), "a task's arena", true, None);
    law(&ts, "the driver's scratch region", true, None);
    law(&ts, "the final tables", false, Some(&a_task_opened_now));
    let a_task_opened_now = || {
    let driver = Terms::new();
    let levels: Vec<_> = (0..61).map(|k| ts.level(Level::constant(k))).collect();
    let names: Vec<_> = (0..1_009).map(|i| ts.name(&format!("f{i}"))).collect();
    let nodes: Vec<_> = (0..1_009).map(|i| ts.add(Tm::Var(Ix(i)))).collect();
    let region = ts.scratch();
    let ts = Terms::new();
    let ts = Terms::new();
    }
    };
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`Terms::fields`) and level arguments (`Terms::level_args`). The law of a run: what was put in
//! comes out, as long as it was and in its order. It is held here on both sides of 2⁸ and 2¹⁶, just
//! past 2¹⁷ and at 2²⁰, in each of the three places where a run can be written.
//! The term arena keeps a node's many parts in a RUN: arguments (`Terms::args`), named fields
/// before it, and a length or an index cut to fewer bits gives a wrong answer. `scratch`: whether the
/// Neither number divides a power of two, so an entry differs from the one 2⁸, 2¹⁶ or 2¹⁷ places
/// runs are to be scratch ones. `a_task` opens a second reader, where another arena can read them.
/// snapshot of the shared tables, as every parallel check does.
/// The driver writes final runs. A task opened after they are published reads them through its
/// The first place of a run of `n`, the last, and every 997th between.
/// The law, for runs that `ts` writes now. Entries repeat every 1,009 places (levels: every 61).
];
const LENGTHS: [usize; 10] = [
fn in_a_tasks_arena() {
fn in_the_drivers_scratch_region() {
fn in_the_final_tables() {
fn law(ts: &Terms, place: &str, scratch: bool, a_task: Option<&dyn Fn() -> Terms>) {
fn places(n: usize) -> impl Iterator<Item = usize> {
use antt_terms::level::Level;
use antt_terms::syntax::{Ix, Terms, Tm};
}
}
}
}
}
