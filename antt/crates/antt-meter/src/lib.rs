







































                    .count();
                    .inspect(|_| std::thread::sleep(LOOK))
                    .take_while(|_| !seen())
                "memory.limit_in_bytes",
                "memory.usage_in_bytes",
                &[b"total_active_file ", b"total_inactive_file "],
                (held, slept)
                .checked_add(u64::from(d - b'0'))?,
                .checked_mul(10)?
                .unwrap_or(0u64)
                // (Gives a waiter that the hold fails to keep out time to call `over`. One that it keeps out cannot, however long this sleep
                // (the work's own call of `during` is the first)
                // lasts: so on a busy machine this sleep may be too short to show a fault, but it never causes a false failure.)
                cached,
                given_up: Mutex::new(None),
                let held = vec![1u8; 64 << 20];
                let seen = || hold.1.load(SeqCst) > 1 || asks.load(SeqCst) != NOT_CALLED;
                let slept = (0..TURNS)
                limit,
                root.join("memory"),
                stat: open("memory.stat"),
                std::fs::write(dir.join(format!("memory.{file}")), text).expect("written");
                std::thread::sleep(30 * LOOK);
                used: open(used),
                writes.store(WRITING, SeqCst);
                writes.store(WRITTEN, SeqCst);
             took 32 MB meanwhile. Does a test that takes tens of MB lack `alone_with_what_is_resident`?"
             waiter neither came to the hold nor called `over`"
            "" => (root.into(), "memory.max", "memory.current", CACHED_V2),
            "`over` was called before the work took its hold, so this run shows nothing: something else in this process \
            "`over` was called while the work was writing under its hold"
            "the waiter came to the hold, and `over` was never called"
            "the work held 64 MB where the limit left room for 32 MB, and slept {TURNS} times for {LOOK:?}; in that time the \
            "{:?}",
            (left, groups.as_ptr())
            ),
            .downcast::<&str>()
            .expect("its words");
            .expect_err("a panic")
            .filter(|(_, at)| unused >= limit / 4 && at.elapsed() < a_while);
            .fold(available, |least, it| it.leaves(least, A_WHILE)),
            .iter()
            _ => continue,
            assert!(copy.0.try_lock().is_err(), "a copy of the hold is free");
            assert!(other.0.try_lock().is_ok(), "another hold is taken");
            began.elapsed()
            began.elapsed() < Duration::from_secs(10),
            break;
            c if c.split(',').any(|c| c == "memory") => (
            continue;
            done.expect("no panic");
            for (file, text) in [("max", limit), ("current", used), ("stat", &stat)] {
            found, NOT_BEGUN,
            found, NOT_CALLED,
            found, WRITING,
            groups.extend(open(limit).map(|limit| Group {
            held_off.during(|| over(held));
            hold.during(|| {
            kib_after(b"VmRSS: 99999999999999999999999 kB", b"VmRSS:"),
            let a_while = if later { Duration::ZERO } else { Duration::MAX };
            let dir = root.join(group);
            let done = run(Builder::new(), u64::MAX, never, |_| ()).expect("a thread");
            let groups = kept_or_opened(&mut found, a_while, || named.into(), &root);
            let left = (groups.iter()).fold(u64::MAX, |least, it| it.leaves(least, Duration::MAX));
            let mut stat = vec![0u8; 1 << 15];
            let n = said(self.stat.as_ref()?, &mut stat)?;
            let never = |held: u64| panic!("{held} bytes are under any limit");
            let open = |file: &str| File::open(dir.join(file)).ok();
            let stat = format!("active_file {cached}\n");
            None
            number
            return least;
            return least;
            return least;
            slept < TURNS,
            Some((given_up(&stat[..n], self.cached), Instant::now()))
            std::fs::create_dir_all(&dir).expect("a folder");
            }
            })
            }));
        #[cfg(test)]
        && at.elapsed() < a_while
        &std::fs::read("/proc/self/limits").ok()?,
        );
        );
        );
        );
        );
        );
        );
        *before == named && *looks < 60 && groups.iter().all(is_there)
        .ok()?
        .read(&mut text))
        // (Near the limit the system takes cached pages back while `used` stands still, so a kept figure is too high. A lock that was held at a `fork` stays held in the child.)
        // a group above gets its files
        // a limit comes where there was none
        // with room to spare the statistics of a moment ago serve, and near the limit they do not
        assert!(
        assert!(
        assert!(after >= before + (48 << 20), "{before} {after}");
        assert!(copy.0.try_lock().is_ok(), "the hold was not given up");
        assert!(default_limit().is_some_and(|l| l > after));
        assert!(left(near).is_some_and(|left| left <= 128 << 20));
        assert!(left(u64::MAX) < default_limit() && left(0) == Some(0));
        assert_eq!(
        assert_eq!(*words, "it broke");
        assert_eq!(copy.during(|| 7), 7);
        assert_eq!(done.ok(), Some(7));
        assert_eq!(first.0, 600);
        assert_eq!(given_up(stat, CACHED_V2), 330);
        assert_eq!(kib_after(b"VmRSS: kB", b"VmRSS:"), None);
        assert_eq!(kib_after(text, b"VmHWM:"), None);
        assert_eq!(kib_after(text, b"VmRSS:"), Some(1234));
        assert_eq!(left("0::/a/b\n", false), (100, first.1));
        assert_eq!(left("0::/a/b\n", true), (500, first.1));
        assert_eq!(left("0::/a/b\n", true), (500, first.1));
        assert_eq!(left("0::/c\n", false).0, 100);
        assert_eq!(left("0::/c\n", true).0, 50);
        assert_eq!(looks.count(), 60);
        assert_eq!(rest(0, 64 * gib), Duration::from_secs(1));
        assert_eq!(rest(0, u64::MAX), Duration::from_secs(1));
        assert_eq!(rest(63 * gib, 64 * gib), Duration::from_nanos(gib / 16));
        assert_eq!(rest(64 * gib - 1, 64 * gib), LOOK);
        assert_eq!(rest(65 * gib, 64 * gib), LOOK);
        assert_ne!(
        assert_ne!(
        assert_ne!(
        b"Max address space",
        const NOT_BEGUN: u8 = 0;
        const NOT_CALLED: u8 = 3;
        const TURNS: usize = 3_000;
        const WRITING: u8 = 1;
        const WRITTEN: u8 = 2;
        drop(held);
        Err(_) => opened(&named(), root),
        for _ in 0..300 {
        for dir in dir.ancestors().take_while(|it| it.starts_with(&root)) {
        groups()
        hold.during(|| {
        if held > limit {
        if unused >= least {
        kept.iter_mut().for_each(|it| **it = Some(given_up));
        least.min(limit.saturating_sub(used.saturating_sub(given_up.0)))
        let (_held, slept) = done.expect("a thread").expect("no panic");
        let (finds, asks) = (over_found.clone(), over_found.clone());
        let (hold, other) = (Hold::default(), Hold::default());
        let (root, limit, used, cached): (_, _, _, &[&[u8]]) = match controllers {
        let (sees, writes) = (state.clone(), state);
        let (Some(controllers), Some(group)) = (parts.next(), parts.next()) else {
        let _alone = alone_with_what_is_resident();
        let _alone = alone_with_what_is_resident();
        let _alone = alone_with_what_is_resident();
        let _held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let _wake = wake;
        let after = resident().expect("Linux says");
        let before = resident().expect("Linux says");
        let began = std::time::Instant::now();
        let breaks = std::panic::AssertUnwindSafe(|| hold.during(|| panic!("it broke")));
        let broke = run(Builder::new(), u64::MAX, never, |_| panic!("it broke")).expect("a thread");
        let copy = hold.clone();
        let dir = root.join(group.trim_start_matches('/'));
        let done = run(Builder::new(), limit, over, move |hold: Hold| {
        let done = run(Builder::new(), u64::MAX, never, |_| 7).expect("a thread");
        let first = left("0::/a/b\n", false);
        let found = over_found.load(SeqCst);
        let gib = 1u64 << 30;
        let held = resident().unwrap_or(0);
        let held = vec![1u8; 64 << 20];
        let is_there = |it: &Group| said(&it.limit, &mut [0; 64]).is_some();
        let lately = (kept.as_deref().copied().flatten())
        let limit = resident().expect("Linux says") + (32 << 20);
        let looks = (0..100).take_while(|_| left("0::/c\n", true).0 == 50);
        let mut found = None;
        let mut kept = self.given_up.try_lock().ok();
        let mut left = |named: &str, later: bool| {
        let mut parts = line.splitn(3, ':').skip(1);
        let near = resident().expect("Linux says") + (64 << 20);
        let never = |held: u64| panic!("{held} bytes are under any limit");
        let never = |held: u64| panic!("{held} bytes are under any limit");
        let now = || {
        let over = move |_| finds.store(sees.load(SeqCst), SeqCst);
        let over_found = Arc::new(AtomicU8::new(NOT_CALLED));
        let put = |group: &str, [limit, used, cached]: [&str; 3]| {
        let root = std::env::temp_dir().join(format!("antt-meter-{}", std::process::id()));
        let Some((limit, used)) = self.limit().zip(self.used.as_ref().and_then(number)) else {
        let Some(given_up) = lately.or_else(now) else {
        let stat = b"anon 1000\nfile 700\nshmem 400\ninactive_file 200\nactive_file 100\nslab_reclaimable 30\nslab_unreclaimable 4\nslab 34\n";
        let state = Arc::new(AtomicU8::new(NOT_BEGUN));
        let text = b"Name:\tantt\nRssVmRSS: 7 kB\nVmRSS:\t   1234 kB\nVmRSS: 5 kB\n";
        let unused = limit.saturating_sub(used);
        let words = broke
        number = Some(
        number(&self.limit)
        Ok(mut found) => kept_or_opened(&mut found, A_WHILE, named, root),
        ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner)
        put("", ["20\n", "0\n", "0"]);
        put("a", ["1000\n", "900\n", "0"]);
        put("a", ["max\n", "900\n", "0"]);
        put("a/b", ["1000\n", "500\n", "100"]);
        put("a/b", ["1000\n", "600\n", "300"]);
        put("a/b", ["1000\n", "800\n", "300"]);
        put("c", ["50\n", "0\n", "0"]);
        return Arc::clone(groups);
        self.0.unpark();
        self.1.fetch_add(1, Ordering::SeqCst);
        self.1.store(true, Ordering::Release);
        static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());
        std::fs::remove_dir_all(&root).expect("removed");
        std::panic::catch_unwind(breaks).expect_err("a panic");
        std::thread::park_timeout(rest(held, limit));
        use std::sync::atomic::{AtomicU8, Ordering::SeqCst};
        work(hold)
        write()
        }
        }
        }
        }
        });
        });
        };
        };
        };
        };
        };
        };
        };
    #[cfg(target_os = "linux")]
    #[cfg(target_os = "linux")]
    #[cfg(target_os = "linux")]
    #[cfg(target_os = "linux")]
    #[cfg(test)]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    )
    )?;
    .ok()?;
    // (one for the process, since hosts call `left`, `free` and `default_limit`, which take no state)
    /// ("max", and v1's number near 2^63, limit nothing.)
    /// `over` is called, but never while the work is inside its hold. The work passes the limit inside the hold and stays there
    /// A test holds this lock while it relies on [`resident`] or changes it by tens of MB. All the tests here run in one process
    /// and [`resident`] counts them all, so memory that one takes or frees between another's two readings spoils its sums.
    /// For a test: how many calls of [`Hold::during`] have begun, counting those still waiting for the lock.
    /// how `stat` names what the group can give up
    /// on time, and a wide one: 300 such runs take a tenth of a second.)
    /// second, and when the waiter went by `is_finished` some 6 runs in 100 took it: 18 s here. (A bound
    /// The files stay open while what they say is read anew, and the groups are found anew after a move or sixty looks.
    /// The waiter does not rest once more after the work has ended. Far from the limit a rest is a
    /// then for one fixed sleep. A busy machine cannot fail a sound hold, unless the waiter gets no processor for all of the `TURNS` sleeps.
    /// until the thread in [`run`] that watches the limit (the waiter) reaches [`Hold::during`], or `over` has been called, and
    /// what it could give up, and when that was read
    /// What the group has left, if that is less than `least`; else `least`. `a_while`: how long a read of `stat` serves while the group has room to spare.
    /// What the system says moves with what the process touches.
    a_while: Duration,
    Arc::clone(&found.insert((groups, named, Instant::now(), looks)).0)
    Arc<AtomicU32>,
    Arc<Mutex<()>>,
    cached.iter().filter_map(|key| kib_after(stat, key)).sum()
    cached: &'static [&'static [u8]],
    fills_in.clamp(LOOK, Duration::from_secs(1))
    fn a_group_gives_up_its_files_and_the_caches_of_them() {
    fn a_hold_is_had_by_one_at_a_time_and_outlasts_a_panic() {
    fn a_number_is_read_after_its_key_at_the_start_of_a_line() {
    fn alone_with_what_is_resident() -> std::sync::MutexGuard<'static, ()> {
    fn drop(&mut self) {
    fn groups_are_kept_open_and_read_again() {
    fn leaves(&self, least: u64, a_while: Duration) -> u64 {
    fn limit(&self) -> Option<u64> {
    fn the_end_of_the_work_is_seen_at_once() {
    fn the_nearer_the_limit_the_shorter_the_rest() {
    fn the_work_is_waited_for_and_its_result_or_its_panic_handed_on() {
    fn what_is_held_is_finished_before_the_process_is_given_up() {
    fn what_is_left_goes_by_the_limit_and_by_the_machine() {
    fn what_is_touched_is_seen() {
    for d in digits.take_while(|b| b.is_ascii_digit()) {
    for line in named.lines() {
    found: &mut Option<Found>,
    given_up: Mutex<Option<(u64, Instant)>>,
    groups.into()
    if let Some((groups, _, at, _)) = found
    kib_after(&std::fs::read("/proc/meminfo").ok()?, key)?.checked_mul(1024)
    kib_after(&text[..n], b"")
    kib_after(&text[..n], b"VmRSS:")?.checked_mul(1024)
    let (ended, hold) = (Arc::new(AtomicBool::new(false)), Hold::default());
    let (groups, looks) = kept.unwrap_or_else(|| (opened(&named, root), 0));
    let (wake, held_off) = (Wake(std::thread::current(), ended.clone()), hold.clone());
    let addresses = address_space_left().map_or(u64::MAX, |left| left.saturating_sub(1 << 30) / 4);
    let available = of_the_machine(b"MemAvailable:")?;
    let digits = (line[key.len()..].iter()).skip_while(|b| b.is_ascii_whitespace());
    let fills_in = Duration::from_nanos(limit.saturating_sub(held) / 16);
    let free = free()?.saturating_sub(spared);
    let groups = groups();
    let kept = found.take().filter(stay).map(|it| (it.0, it.3 + 1));
    let limit = kib_after(
    let limits = groups.iter().filter_map(Group::limit);
    let line = text.split(|&b| b == b'\n').find(|l| l.starts_with(key))?;
    let mut groups = Vec::new();
    let mut number = None;
    let mut text = [0u8; 4096];
    let mut text = [0u8; 64];
    let n = (std::fs::File::open("/proc/self/status")
    let n = said(file, &mut text)?;
    let named = named();
    let named = || std::fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
    let root = Path::new("/sys/fs/cgroup");
    let spared = default_limit().map_or(0, |most| most / 9);
    let stay = |(groups, before, _, looks): &Found| {
    let taken = kib_after(&std::fs::read("/proc/self/status").ok()?, b"VmSize:")?;
    let working: JoinHandle<T> = thread.spawn(move || {
    limit: File,
    limit: u64,
    match FOUND.try_lock() {
    named: impl FnOnce() -> String,
    number
    Ok(working.join())
    over: impl FnOnce(u64),
    pub fn during<R>(&self, write: impl FnOnce() -> R) -> R {
    root: &Path,
    Some(
    Some(free.min(addresses).min(limit.saturating_sub(resident()?)))
    Some(limit.saturating_sub(taken * 1024))
    Some(limits.fold(of_the_machine(b"MemTotal:")?, u64::min) / 10 * 9)
    stat: Option<File>,
    static FOUND: Mutex<Option<Found>> = Mutex::new(None);
    std::os::unix::fs::FileExt::read_at(file, text, 0).ok()
    thread: Builder,
    use super::*;
    used: Option<File>,
    while !ended.load(Ordering::Acquire) {
    work: impl FnOnce(Hold) -> T + Send + 'static,
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })?;
    };
#![forbid(unsafe_code)]
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Default)]
) -> Arc<[Group]> {
) -> std::io::Result<std::thread::Result<T>> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! A program that links antt and runs its work by `antt_terms::with_large_stack` calls [`run`] in its
//! allocator's overhead included, so it is asked, again and again ([`rest`]), by a thread that has
//! counts for itself: steps, the bytes of its values. What the elaborator's tables, the scope checker,
//! does not go on to read its own state torn. That is never a verdict on a text.
//! Linux alone ([`resident`]): elsewhere nothing is watched.
//! nothing else to do. Past the limit the caller's `over` is called, which ends the process: the work
//! Nothing is counted here either. The system knows what the process holds, arena, stacks and
//! One limit on what the PROCESS holds. antt's own limits count what a task
//! place.
//! the formatter and the allocator hold beside that, nothing counted, so a small text could take all
//! the machine's memory, and the system then killed the process.
///
/// (`JoinHandle::is_finished` would not do: it turns true only after this has been dropped, so the
/// A control group, by its open files. To open one takes a lock that all processes of the machine share.
/// and at most a second. So a process far from its limit, an idle server say, is woken once a second.
/// Handed to the work by [`run`]. What runs in [`Hold::during`] is not cut off by `over`: for a write
/// held. `None` where the system does not say how much memory the machine has.
/// How long a watcher rests after a look that found `held` bytes: as long as it would take to fill the
/// How long it is taken as true which groups the process stands in, and what a group with room to spare would give up.
/// How many bytes this process may still take: up to `limit`, and so that a tenth of all that it can have stays free. Under a limit on its address space (`ulimit -v`), a quarter of what
/// How much more memory this process could have now: what the machine has available or, if that is less, what such a group has left.
/// is to end the process. (If `over` returns, the work is waited for and nothing more is looked at.)
/// is what it can touch in this time, or in as long as the system keeps the watcher from running.
/// It allocates nothing and takes no lock, so a host's `fork` on another thread cannot catch it holding one.
/// it waits, this thread looks at what the process holds. Once that is more than `limit` bytes it calls `over` with the figure, which
/// least limit on a control group that it stands in (cgroup v2 or v1), which is how a container is
/// Nine tenths of what this process can have: of the machine's memory or, if that is less, of the
/// one more thread's stack of 1 GiB would leave of that: a refusal there can fall on any thread, so most of that room is kept back.
/// over a user's file, which must not end half-way.
/// Pages of files, and the kernel's caches of their names and places, as cgroup v2 names them.
/// Reads `file` from its start into `text`, and says how many bytes came.
/// room that is left at 16 GiB a second, which is more than a few threads touch; at least [`LOOK`]
/// Runs `work` on a new thread made by `thread` and waits for it, as `spawn` and `join` do. While
/// Tells the thread that waits in [`run`] that the work has ended, however it ended, and wakes it.
/// The bytes of memory that this process holds resident, if the system says.
/// The control groups that this process stands in. They are opened again if the process has moved, if one of them has gone, after sixty looks (a file may have come, or failed to open), and by a thread that finds `FOUND` held.
/// The groups that `named` names, a line for each hierarchy: `0::/a/b` (v2), `9:memory:/a/b` (v1). With each, every group above it.
/// The groups that were found, the text that named them, when that was read, and how often it has been read since they were opened.
/// The least that a watcher rests between two looks. What the process comes to hold past its limit
/// The number after the first `key` that begins a line of `text`: `/proc` gives these in KiB, a control group in bytes.
/// Until then this thread allocates nothing and takes no lock, so a host's work may `fork`.
/// waiter, woken, would find it false and rest again.)
/// What a control group gives up when memory is wanted, by its statistics `stat`.
const A_WHILE: Duration = Duration::from_secs(1);
const CACHED_V2: &[&[u8]] = &[b"active_file ", b"inactive_file ", b"slab_reclaimable "];
fn address_space_left() -> Option<u64> {
fn given_up(stat: &[u8], cached: &[&[u8]]) -> u64 {
fn groups() -> Arc<[Group]> {
fn kept_or_opened(
fn kib_after(text: &[u8], key: &[u8]) -> Option<u64> {
fn number(file: &File) -> Option<u64> {
fn of_the_machine(key: &[u8]) -> Option<u64> {
fn opened(named: &str, root: &Path) -> Arc<[Group]> {
fn said(file: &File, text: &mut [u8]) -> Option<usize> {
impl Drop for Wake {
impl Group {
impl Hold {
mod tests {
pub const LOOK: Duration = Duration::from_millis(10);
pub fn default_limit() -> Option<u64> {
pub fn free() -> Option<u64> {
pub fn left(limit: u64) -> Option<u64> {
pub fn resident() -> Option<u64> {
pub fn rest(held: u64, limit: u64) -> Duration {
pub fn run<T: Send + 'static>(
pub struct Hold(
struct Group {
struct Wake(Thread, Arc<AtomicBool>);
type Found = (Arc<[Group]>, String, Instant, u32);
use std::fs::File;
use std::io::Read;
use std::path::Path;
use std::sync::atomic::AtomicU32;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::thread::{Builder, JoinHandle, Thread};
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
}
}
}
}
}
}
}
}
}
}
}
