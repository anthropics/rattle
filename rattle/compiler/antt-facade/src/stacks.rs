// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs antt's parser on threads that have a large stack. They stay until a check begins, since starting one
//! costs more than parsing most texts does.

use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;
use std::panic::resume_unwind;
use std::sync::Arc;
use std::sync::Condvar;
use std::sync::Mutex;
use std::sync::MutexGuard;
use std::sync::PoisonError;
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::Ordering;
use std::sync::mpsc::Sender;
use std::sync::mpsc::channel;
use std::thread::JoinHandle;

use antt_terms::STACK_BYTES;
use antt_terms::StackBudget;

type Job = Box<dyn FnOnce(StackBudget) + Send>;

struct Parser {
    jobs: Sender<Job>,
    thread: JoinHandle<()>,
}

/// Each stack takes 1 GiB of address space, which `ulimit -v` counts.
const MOST_PARSERS: usize = 4;

/// A caller holds one while its job runs, so a job mustn't call `on_large_stack` or begin a check.
static PARSERS: [Mutex<Option<Parser>>; MOST_PARSERS] = [const { Mutex::new(None) }; MOST_PARSERS];

/// Like `antt_terms::with_large_stack`.
pub(crate) fn on_large_stack<T: Send + 'static>(
    work: impl FnOnce(StackBudget) -> T + Send + 'static,
) -> T {
    let mut held = hold_one();
    if held.is_none() {
        *held = start();
    }
    let Some(parser) = &*held else {
        drop(held);
        return antt_terms::with_large_stack(work);
    };

    let reply = Arc::new((Mutex::new(None), Condvar::new()));
