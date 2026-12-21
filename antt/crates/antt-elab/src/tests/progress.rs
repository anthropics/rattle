// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check tells while it runs ([`Progress`], [`Event`]): which events, in which order, on which thread; that what is told
//! of a module is what the check's answer says of it; and that a check says and writes the same with a listener and without. Then what a check
//! that started over says of the file that made it ([`crate::session::FirstAttempt`]). (On threads, and over every fixture:
//! crates/antt/tests/walks_oracle.rs.)

use super::axioms::{Room, over, run_over};
use crate::artifact::{Refused, Validity};
use crate::hash::Map;
use crate::session::entry::{Entry, ImportLine};
use crate::session::{
    Cache, CheckOptions, CheckedFile, Event, LibraryChecked, MemoryModules, ModuleOrigin,
    ModuleReport, Progress, Verdict, check_modules, check_with, print_modules,
};
use std::sync::{Arc, Mutex};

/// What was told of a module at its `Done`.
#[derive(Debug, PartialEq)]
pub(super) struct Told {
    module: String,
    library: Option<String>,
    origin: ModuleOrigin,
    verdict: Verdict,
}

impl Told {
    /// What is to have been told of the module whose report this is.
    fn by(m: &ModuleReport) -> Told {
        Told {
            module: m.name.clone(),
            library: m.library.clone(),
            origin: m.origin.clone(),
            verdict: m.verdict(),
        }
    }
}

/// What a listener heard.
#[derive(Default)]
pub(super) struct Heard {
    /// each event, in a line
    pub(super) lines: Vec<String>,
    pub(super) told: Vec<Told>,
    /// what each `Done` said was to come
    to_come: Vec<usize>,
    /// the thread of each call
    threads: Vec<std::thread::ThreadId>,
}

/// An origin in a word or two.
fn came(origin: &ModuleOrigin) -> &'static str {
    match origin {
        ModuleOrigin::Artifact { .. } => "from its file",
        ModuleOrigin::ArtifactInPart { .. } => "from its file, which is in part",
        ModuleOrigin::Source => "checked",
        ModuleOrigin::SourceCached => "checked, file written",
        ModuleOrigin::SourceCachedInPart => "checked, file written in part",
        ModuleOrigin::SourceOnly(_) | ModuleOrigin::SourceUnwritten(_) => "checked, no file",
    }
}

/// A listener that writes down all that it hears.
pub(super) fn listener() -> (Progress, Arc<Mutex<Heard>>) {
    let heard = Arc::new(Mutex::new(Heard::default()));
    let theirs = Arc::clone(&heard);
    let progress = Progress::to(move |event| {
        let mut heard = theirs.lock().expect("no call has panicked");
        heard.threads.push(std::thread::current().id());
        let line = match event {
            Event::Begun { module } => format!("begun {module}"),
            Event::Done {
                module,
                library,
                origin,
                verdict,
                to_come,
            } => {
                heard.to_come.push(to_come);
                heard.told.push(Told {
                    module: module.to_string(),
                    library: library.map(str::to_string),
                    origin: origin.clone(),
                    verdict,
                });
                format!("done {module}: {}, {verdict:?}", came(origin))
            }
            Event::StartsOver => "starts over".to_string(),
        };
        heard.lines.push(line);
    });
    (progress, heard)
}

/// `run` on a large stack, with a listener in the options that it is handed, and with what the listener writes to. Every call came on
/// the thread that ran it.
fn listening<R: Send + 'static>(
    run: impl FnOnce(CheckOptions, Arc<Mutex<Heard>>) -> R + Send + 'static,
) -> (R, Heard) {
    let (progress, heard) = listener();
    let theirs = Arc::clone(&heard);
    let (ran, caller) = antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            progress: Some(progress),
            ..CheckOptions::on(stack)
        };
        (run(opts, theirs), std::thread::current().id())
    });
    let heard = std::mem::take(&mut *heard.lock().expect("no call has panicked"));
    assert!(heard.threads.iter().all(|thread| *thread == caller));
    // (and that is another thread than this one, so the comparison can fail)
    assert_ne!(caller, std::thread::current().id());
    (ran, heard)
}

/// [`run_over`] with a listener.
fn heard_over(
    texts: &[(&str, &str)],
    roots: &[&str],
    under: impl FnOnce(CheckOptions) -> CheckOptions + Send + 'static,
) -> (LibraryChecked, Heard) {
    let map = memory(texts);
    let roots: Vec<String> = roots.iter().map(|r| r.to_string()).collect();
    listening(move |opts, _| {
        check_modules(&roots, &mut MemoryModules(map), under(opts)).expect("the session opens")
    })
}

fn memory(texts: &[(&str, &str)]) -> Map<String, String> {
    (texts.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect()
}

/// Holds what was told to the two lists that were handed back. The modules that were told are those of the two lists together, each
/// once; each list has its modules in the order in which they were told; and what was told of a module is what its report says.
pub(super) fn held_to(told: &[Told], lists: [&[ModuleReport]; 2]) {
    assert_eq!(told.len(), lists[0].len() + lists[1].len());
    for list in lists {
        let of_the_list = |t: &&Told| list.iter().any(|m| m.name == t.module);
        let told: Vec<&Told> = told.iter().filter(of_the_list).collect();
        let handed_back: Vec<Told> = list.iter().map(Told::by).collect();
        assert_eq!(told, handed_back.iter().collect::<Vec<_>>());
    }
}

fn held_to_the_answer(heard: &Heard, c: &LibraryChecked) {
    held_to(&heard.told, [&c.modules, &c.opened_for_nothing]);
    assert_eq!(heard.to_come.last(), Some(&0));
}

const LOW: &str = "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n";
const MID: &str = "from Low use Two, tt\n\npub m : Two\nm = tt\n";
const TOP: &str = "from Mid use m\nfrom Low use Two\n\npub t : Two\nt = m\n";
const SIDE: &str = "pub s : Type 1\ns = Type 0\n";
const FOUR: [&str; 4] = ["Low", "Mid", "Side", "Top"];

fn four<'t>(mid: &'t str, top: &'t str) -> [(&'static str, &'t str); 4] {
    [("Low", LOW), ("Mid", mid), ("Side", SIDE), ("Top", top)]
}

/// With no cache. A module that is checked from source has begun and is then done. One whose text does not parse has not begun. One in which a
/// declaration is refused, and one that stops at a `use` line, have. A root that cannot be loaded is told after all the others.
#[test]
fn each_module_is_told_once_in_the_order_of_the_reports() {
    let texts = [
        ("Low", LOW),
        ("Mid", MID),
        ("Unparsed", "pub x : (\n"),
        ("Wrong", "from Low use Two\n\npub w : Two\nw = Two\n"),
        (
            "AtAUse",
            "from Nowhere use x\n\npub y : Type 1\ny = Type 0\n",
        ),
    ];
    let roots = ["Gone", "Low", "Mid", "Unparsed", "Wrong", "AtAUse"];
    let (c, heard) = heard_over(&texts, &roots, |opts| opts);
    assert_eq!(
        heard.lines,
        [
            "begun Low",
            "done Low: checked, Accepted",
            "begun Mid",
            "done Mid: checked, Accepted",
            "done Unparsed: checked, RejectedUser",
            "begun Wrong",
            "done Wrong: checked, RejectedUser",
            "begun AtAUse",
            "done AtAUse: checked, RejectedUser",
            "done Gone: checked, RejectedUser",
        ]
    );
    held_to_the_answer(&heard, &c);
    assert!(c.opened_for_nothing.is_empty() && c.first_attempt.is_none());
}

/// Over a cache. A module that is taken from its checked file has not begun, whether it is loaded or left unopened, and also where it is
/// left unopened at its turn and opened later, for a module above it that is checked from source.
#[test]
fn a_module_that_is_taken_from_its_file_has_not_begun() {
    let room = Room::new("progress-files");
    let dir = || room.0.join("c");
    let (c, cold) = heard_over(&four(MID, TOP), &FOUR, over(dir(), false));
    assert_eq!(
        cold.lines,
        [
            "begun Low",
            "done Low: checked, file written, Accepted",
            "begun Mid",
            "done Mid: checked, file written, Accepted",
            "begun Side",
            "done Side: checked, file written, Accepted",
            "begun Top",
            "done Top: checked, file written, Accepted",
        ]
    );
    held_to_the_answer(&cold, &c);
    let from_files = [
        "done Low: from its file, Accepted",
        "done Mid: from its file, Accepted",
        "done Side: from its file, Accepted",
        "done Top: from its file, Accepted",
    ];
    let unopened = |c: &LibraryChecked| -> Vec<bool> {
        let left =
            |m: &ModuleReport| matches!(m.checked_file, CheckedFile::Held(how) if how.unopened());
        c.modules.iter().map(left).collect()
    };
    for session_wanted in [false, true] {
        // (without the record of what was judged, by which no file would be looked at)
        super::without_the_record(&dir());
        let (c, warm) = heard_over(&four(MID, TOP), &FOUR, over(dir(), session_wanted));
        assert_eq!(warm.lines, from_files, "{session_wanted}");
        held_to_the_answer(&warm, &c);
        assert_eq!(unopened(&c), [!session_wanted; 4], "PREMISE");
    }
    let edited = format!("{TOP}-- edited\n");
    // (Without the record of what was judged: by it `Side` would not be visited, and would be told last. `tests/standing.rs` holds what is told of a root that stands.)
    super::without_the_record(&dir());
    let (c, heard) = heard_over(&four(MID, &edited), &FOUR, over(dir(), false));
    assert_eq!(
        heard.lines,
        [
            "done Low: from its file, Accepted",
            "done Mid: from its file, Accepted",
            "done Side: from its file, Accepted",
            "begun Top",
            "done Top: checked, file written, Accepted",
        ]
    );
    held_to_the_answer(&heard, &c);
    // (Low and Mid were left unopened when they were told, and opened at Top's turn)
    assert_eq!(unopened(&c), [false, false, true, false], "PREMISE");
    let loaded =
        |m: &ModuleReport| matches!(m.checked_file, CheckedFile::Held(Validity::Loaded { .. }));
    assert!(loaded(&c.modules[0]) && loaded(&c.modules[1]), "PREMISE");
}

/// A check that starts over says so, once, and then tells every module again. What was told before is the first attempt's reports, and what was
/// told after is the reports. And the answer says on account of which module's file the first attempt gave up, and why. (The texts, and
/// the file that cannot be loaded: `tests::modules`, `a_check_that_started_over_hands_out_its_first_attempts_reports`.)
#[test]
fn a_check_that_starts_over_says_so_and_tells_every_module_again() {
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
    let k = "pub data W : Type 0 where\n  w : W\n";
    let m = "from K use W, w\n\nabbrev pub v : W\nv = w\n";
    let b = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
    let room = Room::new("progress-starts-over");
    let dir = || room.0.join("c");
    let roots = ["A", "K", "M", "B"];
    let cold = run_over(
        &[("A", a), ("K", k), ("M", m), ("B", b)],
        &roots,
        over(dir(), false),
    );
    assert!(cold.accepted(), "PREMISE");
    let path = (Cache {
        dir: dir(),
        threads: 0,
    })
    .path_of("A");
    let mut bytes = std::fs::read(&path).expect("A's cached file");
    let items = (crate::artifact::Header::parse(&bytes).expect("a header")).body_start;
    bytes[items] ^= 1;
    let bytes = crate::artifact::resealed(&bytes).expect("a body line");
    std::fs::write(&path, &bytes).expect("written");
    let (grown, edited) = (
        format!("{m}\nabbrev pub fresh : W\nfresh = w\n"),
        format!("{b}-- edited\n"),
    );
    let texts = [("A", a), ("K", k), ("M", &*grown), ("B", &*edited)];
    // (Without the record of what was judged: by it the first attempt would be asked for the two edited roots alone, and would come to the four modules in another order.)
    super::without_the_record(&dir());
    let (c, heard) = heard_over(&texts, &roots, over(dir(), false));
    assert_eq!(
        heard.lines,
        [
            "done A: from its file, Accepted",
            "done K: from its file, Accepted",
            "begun M",
            "done M: checked, file written, Accepted",
            "starts over",
            "begun A",
            "done A: checked, no file, Accepted",
            "done K: from its file, Accepted",
            "begun M",
            "done M: checked, file written, Accepted",
            "begun B",
            "done B: checked, no file, Accepted",
        ]
    );
    let (first, second) = heard.told.split_at(3);
    let given_up = c.first_attempt.as_deref().expect("it started over");
    held_to(first, [&given_up.modules, &[]]);
    held_to(second, [&c.modules, &c.opened_for_nothing]);
    assert_eq!(given_up.module, "A");
    assert!(
        matches!(&given_up.why, Refused::NothingAdmitted(_)),
        "{:?}",
        given_up.why
    );
}

/// Where the file is sound, and it is this run's stack that cannot follow it, the answer says that: a limit, and no fault of the file. (The
/// texts: `tests::modules`, `a_file_that_cannot_be_opened_later_starts_the_check_over`.)
#[test]
fn a_check_that_started_over_at_a_limit_says_so() {
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub P : N → Type 0\nP n = N\n\nabbrev pub x : N\nx = z\n\nabbrev pub deep : P 60000\ndeep = z\n";
    // (`B` names `deep`: of a cached module only what is asked for is loaded)
    let b = "from A use N, deep\n\nabbrev pub y : N\ny = deep\n";
    let room = Room::new("progress-limit");
    let cold = run_over(
        &[("A", a), ("B", b)],
        &["A", "B"],
        over(room.0.join("c"), false),
    );
    assert!(cold.accepted(), "PREMISE");
    let (dir, edited) = (room.0.join("c"), format!("{b}-- edited\n"));
    let map = memory(&[("A", a), ("B", &edited)]);
    let c = antt_terms::with_large_stack(move |_| {
        let small = antt_terms::StackBudget::at_thread_entry(2 << 20);
        let roots = ["A".to_string(), "B".to_string()];
        let opts = over(dir, false)(CheckOptions::on(small));
        check_modules(&roots, &mut MemoryModules(map), opts).expect("the session opens")
    });
    let given_up = c.first_attempt.as_deref().expect("it started over");
    assert_eq!(given_up.module, "A");
    assert!(
        matches!(&given_up.why, Refused::AtLimit(..)),
        "{:?}",
        given_up.why
    );
}

/// At a module's turn its file is judged by its head and what it shows, and the rest is read when the module is wanted. Here the listener, told that `A` is done, takes the
/// file away, or spoils a byte of it: so it fails before anything of it is decoded. The check starts over, and says on account of which module, and that nothing came in.
#[test]
fn a_file_that_is_spoiled_before_it_is_opened_is_named() {
    let a = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub x : N\nx = z\n";
    let b = "from A use N, x\n\nabbrev pub y : N\ny = x\n";
    for gone in [true, false] {
        let room = Room::new(&format!("progress-spoiled-{gone}"));
        let dir = room.0.join("c");
        let cold = run_over(&[("A", a), ("B", b)], &["A", "B"], over(dir.clone(), false));
        assert!(cold.accepted(), "PREMISE");
        let path = (Cache {
            dir: dir.clone(),
            threads: 0,
        })
        .path_of("A");
        let once = std::sync::atomic::AtomicBool::new(false);
        let spoils = Progress::to(move |event| {
            let first = matches!(event, Event::Done { module: "A", .. })
                && !once.swap(true, std::sync::atomic::Ordering::Relaxed);
            if first && gone {
                std::fs::remove_file(&path).expect("removed");
            } else if first {
                let mut bytes = std::fs::read(&path).expect("A's cached file");
                let header = crate::artifact::Header::parse(&bytes).expect("a header");
                bytes[header.body_start] ^= 1;
                std::fs::write(&path, &bytes).expect("written");
            }
        });
        let map = memory(&[("A", a), ("B", &format!("{b}-- edited\n"))]);
        let c = antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                progress: Some(spoils),
                ..over(dir, false)(CheckOptions::on(stack))
            };
            let roots = ["A".to_string(), "B".to_string()];
            check_modules(&roots, &mut MemoryModules(map), opts).expect("the session opens")
        });
        let given_up = c.first_attempt.as_deref().expect("it started over");
        assert_eq!(given_up.module, "A", "{gone}");
        assert!(
            matches!(&given_up.why, Refused::NothingAdmitted(_)),
            "{gone}: {:?}",
            given_up.why
        );
    }
}
