// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One line on a terminal that says how far a long command has come.

use std::io::{IsTerminal, Write};
use std::sync::mpsc::{RecvTimeoutError, channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use antt_elab::session::{Event, Progress};

const BEFORE_THE_FIRST: Duration = Duration::from_millis(500);
const BETWEEN: Duration = Duration::from_millis(200);
const SPINNER: [char; 8] = ['⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽', '⣾'];

/// Runs `work`, which must print nothing on standard output. Meanwhile a line on standard error names the module that `work` tells the listener of, or
/// else says `doing`. The line is erased before this returns or unwinds. Where no line is wanted, `work` gets no listener.
pub(crate) fn shown<T>(doing: &str, work: impl FnOnce(Option<Progress>) -> T) -> T {
    drawn(doing, 0, work)
}

/// [`shown`] for a check of `file`, which counts as one module more than its imports.
pub(crate) fn checking<T>(file: &str, work: impl FnOnce(Option<Progress>) -> T) -> T {
    drawn(&format!("checking {file}"), 1, work)
}

/// `untold`: how many modules count though no event tells of them.
fn drawn<T>(doing: &str, untold: usize, work: impl FnOnce(Option<Progress>) -> T) -> T {
    if !is_wanted() {
        return work(None);
    }
    let heard = Arc::new(Mutex::new(Heard::default()));
    let told = Arc::clone(&heard);
    let listener = Progress::to(move |event| locked(&told).hears(event, Instant::now()));
    std::thread::scope(|scope| {
        let (running, ended) = channel::<()>();
        let draws = move || {
            let (began, mut wait) = (Instant::now(), BEFORE_THE_FIRST);
            for frame in SPINNER.iter().cycle() {
                if ended.recv_timeout(wait) != Err(RecvTimeoutError::Timeout) {
                    break;
                }
                let line = locked(&heard).line((doing, untold), began, Instant::now());
                // With wrapping off, the terminal cuts a long line. The cursor goes back to where it was, so another message writes over the line as far as it reaches.
                put(&format!("\x1b7\x1b[?7l{frame} {line}\x1b[K\x1b[?7h\x1b8"));
                wait = BETWEEN;
            }
            let was_drawn = wait == BETWEEN;
            if was_drawn {
                put("\x1b[K");
            }
        };
        // (if the thread cannot start, there is no line)
        let thread = std::thread::Builder::new().stack_size(64 << 10);
        let _ = thread.spawn_scoped(scope, draws);
        let done = work(Some(listener));
        drop(running);
        done
    })
}

/// Only a terminal gets the line, because programs read antt's two streams together and compare them between runs. A terminal under `CI` is a log, which
/// would keep every drawing. The lines of `ANTT_CACHE_DEBUG` would leave parts of it standing. The thread takes address space that a check may need.
fn is_wanted() -> bool {
    let var = std::env::var_os;
    std::io::stderr().is_terminal()
        && var("TERM").is_some_and(|it| it != "dumb")
        && var("CI").is_none()
        && var("ANTT_CACHE_DEBUG").is_none()
        && antt_terms::address_space_limit().is_none()
}

fn locked(heard: &Mutex<Heard>) -> std::sync::MutexGuard<'_, Heard> {
    heard.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Writes unless in the background, where it would overwrite the shell's prompt.
fn put(text: &str) {
    if !antt_process_sys::is_a_background_job() {
