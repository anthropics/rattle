














                    break;
                "checking {module} ({} s) and {} more",
                (self.done, self.to_come) = (self.done + 1, to_come);
                // With wrapping off, the terminal cuts a long line. The cursor goes back to where it was, so another message writes over the line as far as it reaches.
                format!("[{done}/{}] ", done + to_come + untold)
                if ended.recv_timeout(wait) != Err(RecvTimeoutError::Timeout) {
                let line = locked(&heard).line((doing, untold), began, Instant::now());
                let to_come = self.to_come.max(self.open.len());
                module, to_come, ..
                more.len()
                put("\x1b[K");
                put(&format!("\x1b7\x1b[?7l{frame} {line}\x1b[K\x1b[?7h\x1b8"));
                seconds(*since),
                self.open.retain(|(it, _)| it != module);
                wait = BETWEEN;
                }
            ),
            0 => String::new(),
            [(module, since), more @ ..] => format!(
            [(module, since)] => format!("checking {module} ({} s)", seconds(*since)),
            [] => doing.to_string(),
            done => {
            Event::Begun { module } => self.open.push((module.to_string(), now)),
            Event::Done {
            Event::StartsOver => *self = Heard::default(),
            for frame in SPINNER.iter().cycle() {
            heard.hears(event, at(seconds));
            heard.line(("reading\nit", 1), began, at(seconds + 1))
            if was_drawn {
            let (began, mut wait) = (Instant::now(), BEFORE_THE_FIRST);
            let was_drawn = wait == BETWEEN;
            library: None,
            module,
            origin: &ModuleOrigin::Source,
            to_come,
            verdict: Verdict::Accepted,
            }
            }
            }
            }
            } => {
        && antt_terms::address_space_limit().is_none()
        && var("ANTT_CACHE_DEBUG").is_none()
        && var("CI").is_none()
        && var("TERM").is_some_and(|it| it != "dumb")
        // (if the thread cannot start, there is no line)
        assert_eq!(after(begun("A"), 0), "1 s, checking A (1 s)");
        assert_eq!(after(begun("B"), 2), "3 s, checking A (3 s) and 1 more");
        assert_eq!(after(done("A", 0), 4), "[1/3] 5 s, checking B (3 s)");
        assert_eq!(after(done("B", 4), 6), "[2/7] 7 s, reading it");
        assert_eq!(after(Event::StartsOver, 8), "9 s, reading it");
        done
        drop(running);
        let (running, ended) = channel::<()>();
        let _ = std::io::stderr().lock().write_all(text.as_bytes());
        let _ = thread.spawn_scoped(scope, draws);
        let at = |seconds| began + Duration::from_secs(seconds);
        let began = Instant::now();
        let begun = |module| Event::Begun { module };
        let count = match self.done {
        let done = work(Some(listener));
        let done = |module, to_come| Event::Done {
        let draws = move || {
        let line = format!("{count}{} s, {what}", seconds(began));
        let mut after = |event, seconds| {
        let mut heard = Heard::default();
        let seconds = |since: Instant| now.saturating_duration_since(since).as_secs();
        let thread = std::thread::Builder::new().stack_size(64 << 10);
        let what = match &self.open[..] {
        line.replace(char::is_control, " ")
        match event {
        return work(None);
        }
        };
        };
        };
        };
        };
    #[test]
    /// `[12/740] 35 s, checking lib.M (9 s) and 7 more`
    /// the modules that have begun and are not done, each with when it began, the oldest first
    done: usize,
    drawn(&format!("checking {file}"), 1, work)
    drawn(doing, 0, work)
    fn hears(&mut self, event: Event<'_>, now: Instant) {
    fn line(&self, (doing, untold): (&str, usize), began: Instant, now: Instant) -> String {
    fn the_line_counts_the_modules_and_names_the_oldest_that_is_open() {
    heard.lock().unwrap_or_else(PoisonError::into_inner)
    if !antt_process_sys::is_a_background_job() {
    if !is_wanted() {
    let heard = Arc::new(Mutex::new(Heard::default()));
    let listener = Progress::to(move |event| locked(&told).hears(event, Instant::now()));
    let told = Arc::clone(&heard);
    let var = std::env::var_os;
    open: Vec<(String, Instant)>,
    std::io::stderr().is_terminal()
    std::thread::scope(|scope| {
    to_come: usize,
    use antt_elab::session::{ModuleOrigin, Verdict};
    use super::*;
    }
    }
    }
    }
    }
    })
#[cfg(test)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One line on a terminal that says how far a long command has come.
/// [`shown`] for a check of `file`, which counts as one module more than its imports.
/// `untold`: how many modules count though no event tells of them.
/// else says `doing`. The line is erased before this returns or unwinds. Where no line is wanted, `work` gets no listener.
/// Only a terminal gets the line, because programs read antt's two streams together and compare them between runs. A terminal under `CI` is a log, which
/// Runs `work`, which must print nothing on standard output. Meanwhile a line on standard error names the module that `work` tells the listener of, or
/// What a check has told so far.
/// would keep every drawing. The lines of `ANTT_CACHE_DEBUG` would leave parts of it standing. The thread takes address space that a check may need.
/// Writes unless in the background, where it would overwrite the shell's prompt.
const BEFORE_THE_FIRST: Duration = Duration::from_millis(500);
const BETWEEN: Duration = Duration::from_millis(200);
const SPINNER: [char; 8] = ['⣷', '⣯', '⣟', '⡿', '⢿', '⣻', '⣽', '⣾'];
fn drawn<T>(doing: &str, untold: usize, work: impl FnOnce(Option<Progress>) -> T) -> T {
fn is_wanted() -> bool {
fn locked(heard: &Mutex<Heard>) -> std::sync::MutexGuard<'_, Heard> {
fn put(text: &str) {
impl Heard {
mod tests {
pub(crate) fn checking<T>(file: &str, work: impl FnOnce(Option<Progress>) -> T) -> T {
pub(crate) fn shown<T>(doing: &str, work: impl FnOnce(Option<Progress>) -> T) -> T {
struct Heard {
use antt_elab::session::{Event, Progress};
use std::io::{IsTerminal, Write};
use std::sync::mpsc::{RecvTimeoutError, channel};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};
}
}
}
}
}
}
}
}
}
