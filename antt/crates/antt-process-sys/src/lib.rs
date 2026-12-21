






                libc::_exit(i32::from(*code));
                libc::write(2, says.as_ptr().cast(), says.len());
            // cell); `says` is a static string, read for its own length; _exit never returns.
            // SAFETY: write and _exit are async-signal-safe (OnceLock::get is an acquire load of an initialized
            libc::raise(libc::SIGABRT);
            libc::signal(libc::SIGABRT, libc::SIG_DFL);
            unsafe {
            }
        // (it reads the calling thread's errno and allocates nothing)
        // SAFETY: signal and raise are async-signal-safe. The signal takes its default course.
        // SAFETY: the call takes and returns plain numbers and touches no memory of ours.
        if refused && let Some((code, says)) = ENDS.get() {
        let (on, unused): (libc::c_ulong, libc::c_ulong) = (1, 0);
        let refused = std::io::Error::last_os_error().raw_os_error() == Some(libc::ENOMEM);
        libc::SIGABRT,
        on_abort as extern "C" fn(libc::c_int) as libc::sighandler_t,
        return false;
        return false;
        return;
        unsafe {
        unsafe { libc::prctl(libc::PR_SET_THP_DISABLE, on, unused, unused, unused) };
        }
        }
    #[cfg(target_os = "linux")]
    );
    // (what a HANDLER may do is argued where the handler is defined).
    // SAFETY: _exit never returns and touches no Rust state.
    // SAFETY: both calls take and return plain numbers and touch no memory of ours.
    // SAFETY: kill with signal 0 performs only the existence and permission check.
    // SAFETY: signal(2) with a valid disposition; installing one has no memory preconditions
    debug_assert_ne!(previous, libc::SIG_ERR, "signal({sig}) refused");
    extern "C" fn on_abort(_: libc::c_int) {
    if ENDS.set((code, says)).is_err() {
    if pid <= 0 {
    in_front != -1 && in_front != own
    let (in_front, own) = unsafe { (libc::tcgetpgrp(libc::STDERR_FILENO), libc::getpgrp()) };
    let Ok(pid) = libc::pid_t::try_from(pid) else {
    let previous = unsafe { libc::signal(sig, handler) };
    let r = unsafe { libc::kill(pid, 0) };
    r == 0 || std::io::Error::last_os_error().raw_os_error() == Some(libc::EPERM)
    set_signal(
    static ENDS: std::sync::OnceLock<(u8, &'static str)> = std::sync::OnceLock::new();
    unsafe { libc::_exit(i32::from(code)) }
    {
    }
    }
    }
    }
    };
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn, clippy::undocumented_unsafe_blocks)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`exit_where_memory_ran_out`]), no huge pages ([`no_huge_pages`]), an exit that runs nothing more ([`exit_now`]), and two
//! questions about processes. Each unsafe block carries its safety argument; nothing here touches antt's own data.
//! The process-level system calls that std does not offer safely: an exit status in place of an abort where memory runs out
///
///
///
///
/// "memory allocation of N bytes failed" and aborts. Stable Rust offers no hook there, so the abort's signal is caught.
/// `abort(3)` raises it on the thread that calls it. What tells this abort from another is that thread's `errno`: the
/// and ends the process with status `code`, where the process would die of SIGABRT (a shell shows that as 134).
/// Any other abort kills the process by the signal, as before: a bug in the program, a SIGABRT sent from outside.
/// Children inherit this. Where the system refuses the call, or is not Linux, nothing changes.
/// End this process NOW with `code`: no destructors, no atexit handlers, no flushing beyond what
/// for want of memory if nothing has set it in between. Rust's own line above `says`, or its absence, still tells the
/// Forked children inherit the handler, and the forking thread's `errno`. Call it once; a second call changes nothing.
/// From now on the system gives this process no transparent huge pages, even where its allocator asks for them.
/// From now on, a thread that aborts the process while its `errno` says "out of memory" writes `says` to standard error
/// Install `handler` for `sig` (SIG_IGN, SIG_DFL or a function), asserting in debug builds that the
/// instruction in a hundred more, in every run.
/// kernel accepted it.
/// of another user's counts as existing (EPERM).
/// process dies of the signal as before. And it can take too much: `errno` keeps its value until something else on the
/// reader has gone), or Rust prints a backtrace after it (RUST_BACKTRACE is set), or the allocator refuses a size without asking the system, `errno` says something else, and the
/// rule only writes its line. To look at each allocation's result instead can be made exact, and was measured: about one
/// system call that refused the allocator memory left ENOMEM there, and between the refusal and the abort Rust as a
/// the caller did. For a thread that must end the whole process (the watcher of what the process holds).
/// The test is not exact, either way. It can miss: if Rust's line cannot be written (standard error is closed, or its
/// thread sets it, so an abort after a refusal that the thread recovered from (a `try_reserve` that failed) is taken
/// two apart.
/// Where code that cannot go on without memory is refused it (a `Vec` that grows, a `Box`, a `String`), Rust prints
/// Whether a process with this id exists right now (`kill(pid, 0)`: no signal is sent). A process
/// Whether another process group is in the foreground of standard error's terminal.
fn set_signal(sig: libc::c_int, handler: libc::sighandler_t) {
pub fn exit_now(code: u8) -> ! {
pub fn exit_where_memory_ran_out(code: u8, says: &'static str) {
pub fn is_a_background_job() -> bool {
pub fn no_huge_pages() {
pub fn pid_alive(pid: u32) -> bool {
}
}
}
}
}
}
