// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `try_with_large_stack` where the thread cannot be started: it returns the operating system's reason and does not
//! call its closure, and `with_large_stack` panics. The thread's stack is 1 GiB of address space, so under a limit
//! of less (`ulimit -v`) the start always fails. The limit holds for a whole process, so this program runs
//! itself under it. `harness = false`, because libtest would catch `with_large_stack`'s panic. Linux only: the
//! limit is set through the shell's `ulimit -v`, which macOS does not honor.

use std::process::Command;

/// The environment variable by which this program tells a run of itself which of the two functions to call.
const CALLS: &str = "ANTT_NO_ROOM_FOR_THE_LARGE_STACK";

/// Less than [`antt_terms::STACK_BYTES`], and room enough for this program to start.
const LIMIT_KIB: usize = antt_terms::STACK_BYTES / 1024 / 2;

/// Calls the function that `calls` names, and prints how the call ended.
fn call(calls: &str) {
    let called = || println!("the closure was called");
    match calls {
        "try_with_large_stack" => match antt_terms::try_with_large_stack(move |_| called()) {
            Ok(()) => println!("Ok"),
            Err(why) => println!("Err: {:?}", why.kind()),
        },
        _ => antt_terms::with_large_stack(move |_| called()),
    }
}

/// This program again, under the limit if `limited`: its exit status, and what it printed to stdout and to stderr.
fn run_again(calls: &str, limited: bool) -> (Option<i32>, String, String) {
    let this = std::env::current_exe().expect("this program");
    let this = this.to_str().expect("a path in UTF-8");
    let limit = match limited {
        true => format!("ulimit -v {LIMIT_KIB} && "),
        false => String::new(),
    };
    let out = Command::new("sh")
        .arg("-c")
        .arg(format!("{limit}exec '{}'", this.replace('\'', "'\\''")))
        .env(CALLS, calls)
