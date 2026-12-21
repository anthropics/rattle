






            Err(why) => println!("Err: {:?}", why.kind()),
            Ok(()) => println!("Ok"),
        !err.contains("ulimit:"),
        "the shell could not set ulimit -v {LIMIT_KIB}: {err}"
        "try_with_large_stack" => match antt_terms::try_with_large_stack(move |_| called()) {
        "under the limit, try_with_large_stack is to return Err and not call its closure: {said}{err}"
        "under the limit, with_large_stack is to panic as it did: {said}{err}"
        "with no limit: {err}"
        (code, said.as_str()),
        (Some(0), "the closure was called\nOk\n"),
        .arg("-c")
        .arg(format!("{limit}exec '{}'", this.replace('\'', "'\\''")))
        .env(CALLS, calls)
        .expect("sh runs");
        .output()
        _ => antt_terms::with_large_stack(move |_| called()),
        false => String::new(),
        return call(&calls);
        return;
        said.is_empty() && err.contains("spawning the kernel thread"),
        said.starts_with("Err: ") && said.lines().count() == 1,
        true => format!("ulimit -v {LIMIT_KIB} && "),
        },
    (out.status.code(), said, err)
    );
    );
    );
    );
    // (a harness that itself runs under a hard limit below this one cannot raise it)
    // (with room, so that an `Err` below is the limit's doing)
    assert!(
    assert!(
    assert!(
    assert_eq!(
    assert_eq!(code, Some(0), "under the limit: {said}{err}");
    assert_eq!(code, Some(101), "under the limit: {said}{err}");
    if !cfg!(target_os = "linux") {
    if let Ok(calls) = std::env::var(CALLS) {
    let (code, said, err) = run_again("try_with_large_stack", false);
    let (code, said, err) = run_again("try_with_large_stack", true);
    let (code, said, err) = run_again("with_large_stack", true);
    let (said, err) = (text(&out.stdout), text(&out.stderr));
    let called = || println!("the closure was called");
    let limit = match limited {
    let out = Command::new("sh")
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    let this = std::env::current_exe().expect("this program");
    let this = this.to_str().expect("a path in UTF-8");
    match calls {
    println!("no_room_for_the_large_stack: ok");
    }
    }
    }
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `try_with_large_stack` where the thread cannot be started: it returns the operating system's reason and does not
//! call its closure, and `with_large_stack` panics. The thread's stack is 1 GiB of address space, so under a limit
//! itself under it. `harness = false`, because libtest would catch `with_large_stack`'s panic. Linux only: the
//! limit is set through the shell's `ulimit -v`, which macOS does not honor.
//! of less (`ulimit -v`) the start always fails. The limit holds for a whole process, so this program runs
/// Calls the function that `calls` names, and prints how the call ended.
/// Less than [`antt_terms::STACK_BYTES`], and room enough for this program to start.
/// The environment variable by which this program tells a run of itself which of the two functions to call.
/// This program again, under the limit if `limited`: its exit status, and what it printed to stdout and to stderr.
const CALLS: &str = "ANTT_NO_ROOM_FOR_THE_LARGE_STACK";
const LIMIT_KIB: usize = antt_terms::STACK_BYTES / 1024 / 2;
fn call(calls: &str) {
fn main() {
fn run_again(calls: &str, limited: bool) -> (Option<i32>, String, String) {
use std::process::Command;
}
}
}
