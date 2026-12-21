













            _ = thread.join();
            drop(jobs);
            None => slot = reply.1.wait(slot).unwrap_or_else(PoisonError::into_inner),
            Some(outcome) => break outcome,
        *held = start();
        *lock(&theirs.0) = Some(catch_unwind(AssertUnwindSafe(|| work(stack))));
        drop(held);
        if let Some(Parser { jobs, thread }) = lock(parser).take() {
        let stack = StackBudget::at_thread_entry(STACK_BYTES);
        match slot.take() {
        queue.into_iter().for_each(|job| job(stack));
        return antt_terms::with_large_stack(work);
        theirs.1.notify_one();
        }
        }
    drop(held);
    for parser in &PARSERS {
    free.unwrap_or_else(|| lock(&PARSERS[TURN.fetch_add(1, Ordering::Relaxed) % MOST_PARSERS]))
    if held.is_none() {
    jobs: Sender<Job>,
    let (jobs, queue) = channel::<Job>();
    let free = PARSERS.iter().find_map(|it| it.try_lock().ok());
    let job = move |stack| {
    let mut held = hold_one();
    let mut slot = lock(&reply.0);
    let outcome = loop {
    let reply = Arc::new((Mutex::new(None), Condvar::new()));
    let run = move || {
    let sent = parser.jobs.send(Box::new(job));
    let Some(parser) = &*held else {
    let theirs = reply.clone();
    let thread = std::thread::Builder::new().stack_size(STACK_BYTES).spawn(run).ok()?;
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
    outcome.unwrap_or_else(|panic| resume_unwind(panic))
    sent.expect("a parser runs until its sender is dropped");
    Some(Parser { jobs, thread })
    static TURN: AtomicUsize = AtomicUsize::new(0);
    thread: JoinHandle<()>,
    work: impl FnOnce(StackBudget) -> T + Send + 'static,
    }
    }
    };
    };
    };
    };
) -> T {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! costs more than parsing most texts does.
//! Runs antt's parser on threads that have a large stack. They stay until a check begins, since starting one
/// A caller holds one while its job runs, so a job mustn't call `on_large_stack` or begin a check.
/// Each stack takes 1 GiB of address space, which `ulimit -v` counts.
/// Like `antt_terms::with_large_stack`.
/// The first that is free. If none is, waiting callers are spread evenly among them.
/// The system may refuse the thread.
/// Waits for running jobs, then ends the threads to give back their address space.
const MOST_PARSERS: usize = 4;
fn hold_one() -> MutexGuard<'static, Option<Parser>> {
fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
fn start() -> Option<Parser> {
pub(crate) fn end_parsers() {
pub(crate) fn on_large_stack<T: Send + 'static>(
static PARSERS: [Mutex<Option<Parser>>; MOST_PARSERS] = [const { Mutex::new(None) }; MOST_PARSERS];
struct Parser {
type Job = Box<dyn FnOnce(StackBudget) + Send>;
use antt_terms::STACK_BYTES;
use antt_terms::StackBudget;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::Condvar;
use std::sync::mpsc::channel;
use std::sync::mpsc::Sender;
use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::PoisonError;
use std::thread::JoinHandle;
}
}
}
}
}
}
