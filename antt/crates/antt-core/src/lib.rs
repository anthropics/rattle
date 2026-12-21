
































                "stopped: the process holds over {} MiB; raise the limit with --process-memory SIZE{items}",
                .map_err(|e| refused(&format!("{file:?}"), e))?;
                .ok_or((2, format!("{a} takes a size in MiB or GiB, not {n}")))
                _ => return Err((2, format!("{a} takes a size from 64MiB to 1024GiB"))),
                Err(Fell::Crowded(_)) if !alone => alone = true,
                Err(Fell::Crowded(why) | Fell::Said(why)) => break Some(why),
                Err(Fell::Full(why)) => return Err(why),
                Err(Fell::Opened) => assert!(std::mem::take(&mut later), "no body was held back"),
                Err(it) => text(&mut g, (&mut all, &mut here), k, it),
                k => return Err((2, format!("{a} takes proved, new or both, not {k}"))),
                k if ["proved", "new", "both"].contains(&&*k) => it.kernel = Some(k),
                k if more.iter().any(|it| it.0 == k) => it.kernel = Some(k),
                most >> 20
                n if (1 << 26..=1 << 40).contains(&n) => it.stack = Some(n),
                Ok(ended) => break ended.map(|()| None)?,
                Ok(it) => all.add(threads, k, &it.wholes()),
            "--allow-axioms" => it.allowed = value()?,
            "--allow-native-ext" => it.natives = Some(value()?),
            "--arena-nodes" => it.nodes = Some(count(value()?)?),
            "--hashes" => it.hashes = true,
            "--help" => return Err((2, USAGE.into())),
            "--kernel" => match value()? {
            "--memory-limit" => it.bytes = Some(size(value()?)?),
            "--process-memory" => it.memory = Some(size(value()?)?),
            "--show" => it.shown.push(value()?),
            "--stack-size" => match size(value()?)? {
            "--step-limit" => it.steps = Some(count(value()?)?),
            "-j" => it.jobs = Some(count(value()?)?.min(1024)),
            "\n-- what has no proof, with all that it mentions\n{text}"
            "all was accepted, but these are too large to print, so their content hashes are shown: {names}"
            "bug in antt: the proved kernel didn't get {items}; please report it"
            "the inputs have no definition named {} (--show takes no data type or record)",
            "the proved kernel took {} unchecked, which its proof doesn't cover; this is a bug in antt, please report it",
            "these have no proof, and --allow-axioms (names with no quotes, a comma between two) does not name them: {names}"
            (&g, &all, &here),
            (1, " (Prim is built in: print with no --standalone)")
            (all.for_print(&mut g, &mut here, &axioms, &shown)).ok_or_else(Fell::unread)?;
            (missing, found, last.collect()),
            (of("MiB", 20).or(of("GiB", 30)))
            (Session::on_globals(&mut g).load_on(&text_of(file)?, &pool, Schedule::Fifo))
            ),
            .map_err(|a| (2, format!("{a:?} is not UTF-8")))
            3,
            3,
            _ => it.files.push(a),
            _ if a.starts_with('-') => return Err((2, format!("{a} is no option; {USAGE}"))),
            added.ok_or_else(Fell::unread)?;
            all.add(1, k, &[(String::new(), items, count, Vec::new())])
            asked,
            counted(census.on_trust, "item")
            format!(
            format!("no thread with a stack of {} MiB: {e}", bytes >> 20),
            hook(panic)
            input.check_in_layers(&mut g, &pool)?;
            let (items, count) = All::encoded(all, g, here, it)?;
            let added = match input {
            let input = files::input(file, pool.helpers() + 1, &mut missing)?;
            let items = texts.next()?.get_or_init(|| items);
            let last = last.iter().filter(|it| it.0 == k);
            let name = text_name(name);
            let name = text_name(names[0]);
            let of = |unit, bits: u64| number(n.strip_suffix(unit)?)?.checked_mul(1 << bits);
            listed(absent)
            match check(&asked, begun()?, ([later, alone, tells], &mut left)) {
            none if none.is_empty() => none,
            proved,
            return Err((2, format!("the kernels don't support the extension {name}")));
            return Err((2, format!("{a} is given twice")));
            return Err(format!("{name} has two level parameters of one name"));
            return Err(format!("{name}: no input may declare a name under Prim"));
            return in_order(&asked, begun()?).and(Err(why));
            say(format!("kernel: {kernel}"))?;
            say(input.line(false, 0))?;
            say(it.line(!met.is_empty(), last.count()))?;
            some => format!(". It was checking {some}"),
            Some(kernel) == kernels.last(),
            Step::Bound(ext, op, to) => all.bind(&how, ext, op, to),
            Step::Text(it) => text(g, (&mut all, &mut here), 0, it).ok_or_else(Fell::unread),
            |n: String| number(&n).ok_or((2, format!("{a} takes a positive number, not {n}")));
            || !antt_judge::operations(name).starts_with(ops)
            || begin(&asked, stack, kernel, more),
            }
            },
            },
            };
        "native extensions enabled: {}; items that took an answer from native code: {}",
        "{} met a limit: see the lines that begin with `not checked`. Over their statements the kernel accepted all else that was read; axioms and missing files were not looked at (the limits are --step-limit, --memory-limit and --stack-size)",
        (all.inputs_begin(&mut g, &mut here)).ok_or_else(Fell::unread)?;
        (met.iter()).for_each(|it| _ = say(format!("not checked: {}", one_line(it))));
        (met.iter()).try_for_each(|it| say(format!("not checked: {}", one_line(&it.1))))
        (names.collect(), &it.level_names)
        (None, None) => Box::new(Far(antt_judge::Kernel::open())),
        (None, Some((_, make))) => make(limits, g.natives()),
        (records.iter().skip(before[2]).flatten()).map(|it| (vec![&it.name], &it.level_names));
        (Some(it), _) => Box::new(Far(it.clone())),
        )
        ))
        )),
        ));
        ));
        ));
        ));
        ))?;
        );
        );
        .ok_or((2, USAGE.into()))
        .then_some(it)
        // (a text's error has a place)
        // (an axiom may be true of one body and false of another)
        _ = writeln!(std::io::stderr(), "antt-core: {}", one_line(&why));
        _ => (1, ""),
        a.into_string()
        all.check(&how)?;
        All::begin(&how)?;
        answer.extend([0; 5]);
        answered.count()
        antt_terms::store::catch_resource_limit(|| check_and_tell(asked, more, stack))
        Box::new(Far(self.0.connect()))
        Box::new(Far(self.0.connect()))
        Box::new(Yes)
        built_in::steps(&mut g, |g, step| match step {
        busy: &asked.busy,
        client
        client.whole()
        counted(left, "check")
        end((
        ended.unwrap_or_else(|it| Err(it.downcast_ref().map_or_else(Fell::unread, limit)))?;
        Err(e) => end((
        false => files::input(file, threads, &mut missing).map(Ok),
        for (k, input) in inputs.iter().enumerate() {
        g = g.with_natives(set.map_err(|e| (2, in_words(&e).to_string()))?);
        g.begin_group();
        g.end_group(false);
        hashes,
        if !antt_proved::operations(name).starts_with(ops)
        if !panic.payload().is::<ResourceLimitExceeded>() {
        if a.starts_with('-') && a != "--show" && !given.insert(a.clone()) {
        if asked.kernel.is_some() {
        if file.ends_with(".core.antt") {
        if let Ok(it) = input {
        if let Some(name) = names.iter().find(|it| is_under_prim(it)) {
        if let Some(why) = fell {
        if tells && *left + met.len() == 0 {
        ItemRef::Data(x) => Some((1, x.0)),
        ItemRef::Def(d) => (d.0 >= BUILT_IN).then_some((0, d.0)),
        ItemRef::Record(r) => Some((2, r.0)),
        kernel => &[kernel.unwrap_or("proved")],
        Kernel(ErrorKind::DuplicateDefinition) if under_prim => {
        Kernel(ErrorKind::ResourceLimit) => (3, LIMITS),
        kernel: &*far,
        last: !asked.shown.is_empty() && !asked.hashes,
        later,
        let (begun, tells) = (
        let (defs, datas) = (g.defs().iter().count(), g.datas().iter().count());
        let (items, met) = busy.now();
        let (met, last) = all.check(&how)?;
        let (mut later, mut alone) = (true, asked.jobs.unwrap_or(1) == 1);
        let (name, ops) = (it.name(), it.scalar().map_or(&[][..], |its| its.ops()));
        let axioms = all.axioms(&shown);
        let before = [defs, datas, g.records().iter().count()];
        let count =
        let fell = loop {
        let here = Vec::from_iter(axioms.iter().map(here));
        let items = counted(census.absent, "item");
        let items = items.iter().map(|(s, it)| format!("`{it}` (for {s} s)"));
        let items = match Vec::from_iter(items).join(", ") {
        let met = Vec::from_iter(met.iter().filter(|it| it.0 == k));
        let mut text = |g: &mut Globals, (all, here): (&mut _, &mut _), k, it: &str| {
        let mut value = || text(args.next().ok_or((2, format!("{a} takes a value")))?);
        let n = n.clamp(1 << 16, u64::from(SCRATCH) - 1) as usize;
        let names = (it.sorts.iter().map(|it| &it.name)).chain(it.cons.iter().map(|it| &it.name));
        let names = listed(BTreeSet::from_iter(cut.iter().map(|it| name_of(g, *it))));
        let names = listed(not_allowed);
        let number = |n: &str| n.parse::<u64>().ok().filter(|&n| n > 0);
        let set = NativeRegistry::new(antt_native::ALL).select(natives);
        let shown = Vec::from_iter(asked.shown.iter().filter_map(|it| all.definition(&g, it)));
        let size = |n: String| {
        let stack = StackBudget::at_thread_entry(bytes);
        let text = listing(g, &here, &how(&none), &mut cut);
        let text = show((g, held), [it, here(&it)], &there, &how(&unused), &mut cut);
        let there = census(&proved, [it].into_iter()).without_a_body;
        let why = "the proved kernel runs on Linux alone; use --kernel new";
        let why = format!(
        limits = limits.with_arena(ArenaCapacity::with_nodes(n));
        limits: g.limits(),
        listed(g.natives().names()),
        match &*a {
        Ok((met, last, [axioms, shown]))
        Ok(Err(panic)) => std::panic::resume_unwind(panic),
        Ok(Ok(Err(limit))) => end((3, in_words(&limit).to_string())),
        Ok(Ok(Ok(ended))) => end(ended.expect_err("a pass ends the process")),
        Parse if e.pos.is_none() => (1, unknown),
        ResourceLimit => (3, ""),
        return Census::default();
        return Err((1, why.join("; ")));
        return Err((2, why.into()));
        return Err((3, why));
        say(format!(
        say(format!("\n{text}"))?;
        self.0.exchange(frame, floor, answer)
        self.0.exchange(frame, floor, answer)
        Some("both") => &["new", "proved"][..],
        stack,
        std::process::exit(status.into())
        tell(
        threads,
        true
        true => text_of(file).map(Err),
        UnboundName => (1, unknown),
        unused,
        what_came(&g, before).map_err(|why| (1, format!("{file:?}: {why}")))?;
        whole: proved.is_some(),
        why.push("the inputs are not whole: see the lines that begin with `missing`".into());
        why.push("the inputs hold no item".into());
        why.push(format!(
        why.push(format!(
        why.push(format!(
        why.push(format!(
        {
        |name: &&str| !name.is_empty() && asked.allowed.split(',').any(|it| it == *name);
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
        } else if BTreeSet::from_iter(levels.iter()).len() < levels.len() {
        } else {
        })?;
        };
        };
        };
        };
    " (the limits are --step-limit, --memory-limit, --stack-size and --arena-nodes)";
    (!it.files.is_empty())
    ([later, alone, tells], left): ([bool; 3], &mut usize),
    (g, held, here): (&Globals, &All, &Here),
    (g, pool, far, proved): Begun,
    (missing, [axioms, shown], unused): Found,
    (missing.iter()).try_for_each(|it| say(format!("missing: {it}")))?;
    (status, format!("{file}: {item}{e}{hint}"))
    ))?;
    );
    *left += met.len();
    // (a pool counts how many of the usual stacks fit under `ulimit`)
    // (freeing the session would take seconds)
    // (its helpers have the usual stack)
    // (room for the bytes of each text; fewer than 32 are built in)
    // (the kernels bind operations by their numbers)
    allowed: String,
    an INPUT is a file X.core.antt, a folder of .oantt files or an archive X.a; exit status 0 checked, 1 refused, 2 called wrongly or a file could not be read, 3 a limit was met";
    asked.busy.clear();
    asked: &Asked,
    asked: &Asked,
    built_in::load(&mut g, &pool).map_err(|e| refused("a built-in text", e))?;
    busy: Arc<Busy>,
    bytes: Option<u64>,
    Err((3, why))
    files: Vec<String>,
    fn connect(&self) -> Box<dyn door::Door> {
    fn connect(&self) -> Box<dyn door::Door> {
    fn connect(&self) -> Box<dyn door::Door> {
    fn exchange(&mut self, _: &[u8], _: usize, answer: &mut Vec<u8>) -> bool {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
    for &it in &shown {
    for (_, it) in g.natives().iter() {
    for (names, levels) in defs.chain(datas).chain(records) {
    for file in &asked.files {
    for kernel in kernels {
    format!("{n} {what}{}", if n == 1 { "" } else { "s" })
    hashes: bool,
    if !absent.is_empty() {
    if !axioms.is_empty() {
    if !cut.is_empty() {
    if !missing.is_empty() {
    if !not_allowed.is_empty() {
    if !why.is_empty() {
    if census.absent > 0 {
    if census.on_trust > 0 {
    if items == 0 {
    if kernel == "proved" && !cfg!(target_os = "linux") {
    if let Some(n) = asked.nodes {
    if let Some(natives) = &asked.natives {
    jobs: Option<u64>,
    kernel.census(&Vec::from_iter(all.filter_map(on_the_wire)))
    kernel: Option<String>,
    let (defs, datas, records) = (g.defs(), g.datas(), g.records());
    let (items, stack) = (held.declared().len(), g.limits().stack);
    let (met, last, found) =
    let (mut all, mut here, mut texts) = (All::default(), Here::default(), texts.iter());
    let (mut cut, none, hashes) = (BTreeSet::new(), BTreeSet::new(), asked.hashes);
    let (mut g, mut missing) = (before(g, client), files::Missing::default());
    let (mut it, mut args) = (Asked::default(), std::env::args_os().skip(1));
    let (status, hint) = match e.kind {
    let absent = (asked.shown.iter()).filter(|it| held.definition(g, it).is_none());
    let absent = Vec::from_iter(absent.map(|it| &**it));
    let answered = held.declared().filter(|&it| held.took_a_native_answer(it));
    let asked = asked(more).unwrap_or_else(|e| end(e));
    let busy = asked.busy.clone();
    let bytes = (asked.stack).map_or(antt_terms::STACK_BYTES, |it| it as usize);
    let census = census(&proved, held.declared().chain(shown));
    let client = Client::of(far);
    let client = if proved.is_some() {
    let datas = datas.iter().skip(before[1]).flatten().map(|it| {
    let defs = (defs.iter().skip(before[0]).flatten()).map(|it| (vec![&it.name], &it.level_names));
    let end = |(status, why): Failed| -> ! {
    let ended = antt_meter::run(thread, most, over, move |_| {
    let ended = catch_unwind(silent);
    let far = match (&proved, more.iter().find(|it| it.0 == kernel)) {
    let helpers = Pool::new((asked.jobs.unwrap_or(1) as usize - 1) * usual).helpers() / usual;
    let here = |&it: &ItemRef| held.here(here, it).expect("it came for the print");
    let hook = std::panic::take_hook();
    let how = direct::How {
    let how = |unused| How {
    let inputs = (asked.files.iter()).map(|file| match file.ends_with(".core.antt") {
    let inputs = inputs.collect::<Result<Vec<_>, _>>().map_err(Fell::Said)?;
    let is_allowed =
    let item = (e.definition.as_deref()).map(|it| text_name(it) + ": ");
    let item = item.unwrap_or_default();
    let kernels = match asked.kernel.as_deref() {
    let last = last.into_iter().filter_map(|it| all.here(&here, it.1));
    let limit = |it: &ResourceLimitExceeded| Fell::Said((3, in_words(it).to_string()));
    let lines = inputs.iter().enumerate().try_for_each(|(k, input)| {
    let missing = missing.told();
    let most = (asked.memory.or_else(antt_meter::default_limit)).unwrap_or(u64::MAX);
    let mut g = before(g, Client::of(Box::new(Yes)));
    let mut g = Globals::try_with_limits(limits).map_err(|e| (3, e.to_string()))?;
    let mut given = BTreeSet::new();
    let mut left = 0;
    let mut limits = Limits::on(stack);
    let mut missing = files::Missing::default();
    let mut why = Vec::new();
    let names = axioms.iter().copied().chain(there);
    let names = BTreeSet::from_iter(names.map(|it| held.name(it)));
    let not_allowed = Vec::from_iter(names.into_iter().filter(|it| !is_allowed(it)));
    let on_the_wire = |it| match it {
    let over = |_| {
    let path = Path::new(file);
    let pool = asked.stack.map_or(pool, |_| Pool::new(0));
    let proved = (kernel == "proved").then(Proved::open);
    let records =
    let silent = AssertUnwindSafe(|| {
    let Some(kernel) = kernel else {
    let text = |a: std::ffi::OsString| {
    let texts = Vec::from_iter((0..inputs.len() + 32).map(|_| OnceCell::new()));
    let there = (census.without_a_body.iter()).map(|&d| ItemRef::Def(DefId(d)));
    let thread = std::thread::Builder::new().stack_size(bytes);
    let threads = if alone { 1 } else { pool.helpers() + 1 };
    let told = || {
    let under_prim = e.definition.as_deref().is_some_and(is_under_prim);
    let unknown = " (if it misses a name: give the input that declares it first, or enable its extension with --allow-native-ext; a cache folder may also keep stale files)";
    let usual = stack.bytes().div_ceil(antt_terms::STACK_BYTES);
    let why = format!(
    limits = asked.bytes.map_or(limits, |n| limits.with_max_bytes(n));
    limits = asked.steps.map_or(limits, |n| limits.with_max_steps(n));
    match ended {
    memory: Option<u64>,
    name.split('.').next() == Some("Prim")
    natives: Option<String>,
    nodes: Option<u64>,
    Ok(())
    Ok(())
    Ok((g, Pool::new(helpers), far, proved))
    Ok(lines.and_then(|()| (tells && *left == 0).then(told).unwrap_or(Ok(()))))
    proved: Option<Proved>,
    say("passed".into())?;
    say(format!(
    say(format!("checked: {}", counted(items, "item")))?;
    Session::with_globals(g.before(TrustedAdmission::granted_by_the_user(), client)).into_globals()
    shown: Vec<String>,
    stack: Option<u64>,
    std::io::read_to_string(files::read(path)?).map_err(|e| files::unread(path, e))
    std::panic::set_hook(Box::new(move |panic| {
    std::process::exit(0)
    steps: Option<u64>,
    use antt_terms::ErrorKind;
    use FrontErrorKind::{Kernel, Parse, ResourceLimit, UnboundName};
    while let Some(a) = args.next().map(text).transpose()? {
    writeln!(std::io::stdout(), "{line}").map_err(|e| (2, format!("standard output: {e}")))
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
    }
    }
    }
    }
    }
    } else {
    }));
    });
    });
    });
    });
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#![forbid(unsafe_code)]
#[derive(Default)]
) -> Result<(), Failed> {
) -> Result<Result<(), Failed>, Fell> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A checker with no elaborator (docs/core-checker.md). The proved kernel, the new one or each in turn checks, from nothing, the items of core texts (`.core.antt`) and of the whole checked files in folders
//! and `ar` archives (`.a`). An input must follow those that it uses.
//! Exit status 0 says: every item of those texts and files was checked, and there was one; no axiom is used that `--allow-axioms` does not name; no file that was read says that
//! something is missing; each name after `--show` is defined; all that was printed is whole, but for large bodies that no other check used and no axiom's statement reaches (under `--hashes` no text is printed). It does not say that a project is accepted: a module that antt refused may have no file, or an old one.
/// `later`: as in [`direct::How`]. `alone`: on one thread. `tells`: it is the last kernel. `left`: how many checks met a limit. `Err`: nothing was printed.
/// A kernel or a door of one, at the far end of the wire.
/// A pass ends the process.
/// An empty session, its threads, the kernel that was asked for, and that kernel again if it is the proved one.
/// Behind the session that reads texts and prints: it says yes to all.
/// For the words of a refusal alone: a session checks the inputs in order, up to the first fault.
/// Kernels beside the two that are built in, by the words that `--kernel` takes for them.
/// Of the items that came after the first `before` definitions, data declarations and records: `Err` if one is named under `Prim`, or has a level's name twice, which a print could not tell apart.
/// The exit status ([`USAGE`]) and the message.
/// The whole program.
/// What the inputs miss, their axioms and what is shown, and the definitions whose bodies were checked last.
/// What the proved kernel's own tables say of these items, if it has checked.
const LIMITS: &str =
const USAGE: &str = "usage: antt-core [--kernel proved|new|both] [-j N] [--step-limit N] [--memory-limit SIZE] [--stack-size SIZE] [--arena-nodes N] [--process-memory SIZE] [--allow-native-ext EXT,…] [--allow-axioms NAME,…] [--show NAME]… [--hashes] INPUT…; \
fn asked(more: More) -> Result<Asked, Failed> {
fn before(g: Globals, client: Client<dyn door::Kernel>) -> Globals {
fn begin(asked: &Asked, stack: StackBudget, kernel: &str, more: More) -> Result<Begun, Failed> {
fn census(kernel: &Option<Proved>, all: impl Iterator<Item = ItemRef>) -> Census {
fn check(
fn check_and_tell(asked: Asked, more: More, stack: StackBudget) -> Result<(), Failed> {
fn counted(n: usize, what: &str) -> String {
fn in_order(asked: &Asked, (g, pool, far, proved): Begun) -> Result<(), Failed> {
fn is_under_prim(name: &str) -> bool {
fn refused(file: &str, e: FrontError) -> Failed {
fn say(line: String) -> Result<(), Failed> {
fn tell(
fn text_of(file: &str) -> Result<String, Failed> {
fn what_came(g: &Globals, before: [usize; 3]) -> Result<(), String> {
impl door::Door for Far<antt_judge::Door> {
impl door::Door for Far<antt_proved::Door> {
impl door::Door for Yes {
impl door::Kernel for Far<antt_judge::Kernel> {
impl door::Kernel for Far<Proved> {
impl door::Kernel for Yes {
mod built_in;
mod direct;
mod files;
mod shown;
pub fn run(more: More) -> ! {
pub struct Far<T>(pub T);
struct Asked {
struct Yes;
type Begun = (Globals, Pool, Box<dyn door::Kernel>, Option<Proved>);
type Failed = (u8, String);
type Found = (files::Missing, [Vec<ItemRef>; 2], BTreeSet<ItemRef>);
type More = &'static [(&'static str, Maker)];
use antt_proved::{Census, Kernel as Proved};
use antt_terms::globals::ItemRef;
use antt_terms::native::NativeRegistry;
use antt_terms::prelude::BUILT_IN;
use antt_terms::store::{Limits, ResourceLimitExceeded};
use antt_terms::syntax::{ArenaCapacity, DefId, SCRATCH};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::door::{self, Maker, client::Client};
use antt_text::names::{one_line, text_name};
use antt_text::words::in_words;
use antt_text::{FrontError, FrontErrorKind, Pool, Schedule, Session};
use built_in::Step;
use direct::{All, Busy, Fell, Here};
use shown::{Held, How, listed, listing, name_of, show};
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::sync::Arc;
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
}
}
