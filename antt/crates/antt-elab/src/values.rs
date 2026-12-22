

































                    .2
                    .map_or(it, |all| marks::marked(g, (DefId(def), it), all));
                    .narrow(limits.max_steps.saturating_mul(read::A_STEP));
                    Err(limit) if limit.is::<Limit>() => resume_unwind(limit),
                    Err(payload) => resume_unwind(Box::new(broke.replace(payload))),
                    Ok(it) => it,
                (&shown.session, &shown.idle, Some(&copy.marked)),
                (g, Some(seen)),
                .0,
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                Err(Some(met(it, limits, before)))
                found.and_then(|it| within.as_ref().map_or(Ok(it), |_| Err(Stopped::Broke)));
                Late::Given(self.1.push(behind(g).gift(g.showing(), DefId(def), it)))
                let before = (one_charge.unwrap_or(cost.0), cost.1);
                let it = self
                let said = crate::session::bug_sentence(self.broke.expect("what it broke with"));
                limits,
                m.meter
                m.meter.spent() / read::A_STEP
                None
                rec.a_print_broke(said.unwrap_or_default());
                steps
                work,
                |m| match catch_unwind(AssertUnwindSafe(|| work(m, &so_far))) {
                },
            &now.lock()
            (found, (steps, bytes), one_charge)
            (so_far.1.borrow_mut()).extend(m.felt().map(|it| met(it, limits, (0, 0)).resource));
            )
            );
            .as_ref()
            .copied()
            .err()
            .flatten()
            .map(|it| it.resource);
            .max_steps
            .saturating_mul(if marked.is_some() { 16 } else { 1 }),
            // (also what was caught further in, and gone on from)
            // (what is shown goes by the work of evaluation and reading alone)
            _ => Late::Never,
            _ if unseen => Err(Some(met(Limit::Body, limits, cost))),
            broke = broke.take().or(within.map(|it| Box::new(it) as _));
            broke,
            broke: None,
            cores,
            DefBody::Checked(it) => {
            DefBody::Withheld => Late::NotYet,
            Err(None) => {
            Err(Some(met)) => Some(Err(met)),
            Err(Stopped::Broke) => Err(broke.as_ref().and_then(|it| it.downcast_ref().cloned())),
            Err(Stopped::Limit(it)) => {
            found,
            found: Err(Some(met)),
            idle,
            if marked.is_some() {
            let (steps, bytes) = m.cost();
            let copy = copy_of(g);
            let copy = loaded(g);
            let found =
            let found = m.catch(
            let on = (&copy.session, &copy.idle, None);
            let one_charge = m.meter.before_a_charge_over(its.steps);
            let shown = renewed(copy.shown.get_or_init(|| Mutex::new((Loaded::new(), 0, 0))));
            let steps = if marked.is_some() {
            let within = m.broke.drain(..).next().filter(|_| broke.is_none());
            note_reads(g, m, &so_far);
            Ok(it) => Ok(it),
            Ok(it) => Some(Ok(it)),
            reads,
            reads: Trace::default(),
            run_on(
            run_on((g, Some(seen)), limits, on, work)
            seen.inspect(|it| it.limit_felt(crate::elab::error::Limit::of(met)));
            session,
            steps,
            steps: 0,
            work(&mut read::Reader::new(g, m, so_far))
            }
            }
            }
            }
            } else {
            };
        && let Ok(new) = caught(Loaded::new)
        (m.keeps_folded, m.lazily, m.names_atoms) = (true, true, true);
        (now.1, now.2) = (now.1 + 1, words);
        (self.1).push(behind(self.0).part(self.0.showing(), (item(table, id), whole)))
        (self.3).is_some_and(|it| it.stands_by_its_signature(DefId(def)).is_some())
        );
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
        // (of steps and of a body that is not there, the caller knows what turns on them)
        0 => ItemRef::Def(DefId(id)),
        1 => ItemRef::Data(DataId(id)),
        [Interface, Body, Answer, Rank][what as usize & 3],
        _ => ItemRef::Record(RecordId(id)),
        all.into_iter().map(|it| it.1).collect()
        all_idle.lock().expect("no panic").push(worker);
        antt_text::refusal::Refusal::new(kind, "this session has no kernel")
        Arc::new(Loaded {
        before = Some(std::mem::replace(&mut *now, (new, 0, 0)));
        Box::new(Copy { now, shown, marked }) as Box<_>
        bytes,
        bytes: limits.max_bytes,
        clippy::disallowed_methods,
        Ended {
        Ended {
        ended.found = Err(Some(met));
        false => {
        floor: limits.stack.floor(),
        for met in so_far.1.take().into_iter().chain(last).filter(of_the_run) {
        item(what >> 2, id),
        let (found, cost, one_charge) = worker.task(&items, its, |m| {
        let (now, (shown, marked)) = (Mutex::new((Loaded::new(), 0, 0)), Default::default());
        let (reads, unseen) = so_far.0.take();
        let (session, (idle, cores)) = (Session::new(), Default::default());
        let all = behind(self.0).bindings(from);
        let broke = || std::panic::resume_unwind(self.broke.expect("what it broke with"));
        let copy = loaded(g);
        let found = match found {
        let g = self.0;
        let items = Items(g, Default::default(), marked, seen);
        let kind = antt_terms::ErrorKind::NotYetSupported;
        let last = found
        let met = met(it, limits, (0, 0));
        let now = Arc::clone(
        let of_the_run = |it: &Resource| !matches!(it, Resource::Steps | Resource::Body);
        let on = (&copy.session, &copy.idle, None);
        let steps = cost.0;
        let whole = self.2.is_none();
        limit,
        Limit::Body => (Resource::Body, 0),
        Limit::Bytes => (Resource::StoreBytes, limits.max_bytes),
        Limit::ForAll => (Resource::Rows, antt_text::words::FOR_ALL_TASKS),
        Limit::Ids => (Resource::Ids, 0),
        Limit::Memory => (Resource::Memory, 0),
        Limit::Rows => (Resource::Rows, 0),
        Limit::Stack | Limit::Nesting => (Resource::Stack, limits.stack.bytes() as u64),
        Limit::Steps => (Resource::Steps, limits.max_steps),
        match g.def(DefId(def)).expect("it is held").body {
        match self.found {
        now.0 = Loaded::new();
        now.session.take_back(d.0);
        reason = "here the task's reads are listed"
        rec: &crate::incr::Recorder,
        recorder.limit_felt(crate::elab::error::Limit::of(met.resource));
        resource,
        return;
        run_on((g, None), limits, on, |m, so_far| {
        self,
        self.found.map_err(|it| it.unwrap_or_else(broke))
        steps,
        steps: limits
        true => {
        work(&mut read::Reader::new(seen.parts().1, m, so_far))
        work(&mut read::Reader::new(seen.parts().1, m, so_far))
        }
        }
        }
        }
        }
        }
        }
        })
        })
        });
        };
    #[cfg(antt_second_reading)]
    #[expect(
    &'g Globals,
    (behind(g).copy().get_or_init(made).downcast_ref()).expect("this one")
    (ended.reads.reads.iter()).for_each(|it| seen.tells_a_hole_from_an_axiom(it));
    (g, seen): (&Globals, Option<Seen<'_>>),
    (session, all_idle, marked): (&Session, &Mutex<Vec<Worker>>, Option<&marks::Marked>),
    (what, id): (u8, u32),
    ) -> Option<Result<R, ResourceLimitExceeded>> {
    );
    )]
    *unseen |= !in_view || kind == Body && matches!(it, ItemRef::Def(d) if withheld(d));
    // (the built-in definitions go with the build; `incr::of_others` puts its bound in place of an own symbol)
    /// `Err(None)`: it broke
    /// a second copy, whose bodies are marked
    /// For a print, which can do without: `None` if it broke, which `rec` is told.
    /// If it broke, that unwinds further.
    Appended<Vec<u8>>,
    broke: Option<Box<dyn std::any::Any + Send>>,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    drop((now, before));
    ended
    ended
    ended.map_err(|it| met(it, limits, (0, 0)))?.or_broke()
    fn bindings(&self, from: usize) -> Vec<Vec<u8>> {
    fn has_holes(&self, def: u32) -> bool {
    fn item(&self, table: u8, id: u32) -> &[u8] {
    fn late(&self, def: u32) -> Late<'_> {
    fn new() -> Arc<Loaded> {
    for now in [&copy_of(g).now].into_iter().chain(copy_of(g).shown.get()) {
    g.behind().expect("a kernel is behind")
    g.behind().map(drop).ok_or_else(none)
    g: &Globals,
    g: &Globals,
    if !matches!(ended.found, Err(None)) {
    if crate::second_reading::acts(crate::second_reading::Flip::Fresh) {
    if let Err(met) = recorder.kernel(table.hashes(g), &ended.reads) {
    if now.1 < FIRST_TASKS {
    if own.contains(&it) && !bound() || matches!(it, ItemRef::Def(d) if g.is_prelude(d)) {
    in_use.session.take_back(d.0);
    it
    let (it, kind) = (
    let (items, (Trace { reads }, unseen)) = (g.items(), to);
    let (nodes, roots) = antt_text::door::nodes_of(g.showing(), terms);
    let (own, so_far) = (so_far.2.get(), &mut *so_far.0.borrow_mut());
    let (resource, limit) = match it {
    let (so_far, mut broke) = (SoFar::default(), None);
    let (table, g, recorder) = seen.parts();
    let (words, mut before) = (now.0.session.words(), None);
    let bound = || kind == Body && matches!(it, ItemRef::Def(d) if symbol(d));
    let ended = caught(|| match shown {
    let ended = caught(|| {
    let ended = {
    let idle = all_idle.lock().expect("no panic").pop();
    let in_view = items.name_of(it).is_some();
    let it = Arc::clone(&now.0);
    let its = antt_values::Limits {
    let made = || {
    let mut ended = ended.unwrap_or_else(|it| {
    let mut now = now
    let mut worker = idle.unwrap_or_else(|| Worker::new(session));
    let none = || {
    let Some(in_use) = in_use else { return };
    let symbol = |d| (items.def(d)).is_some_and(|it| matches!(it.body, DefBody::Symbol(_)));
    let withheld = |d| items.def(d).is_some_and(|it| it.body == DefBody::Withheld);
    limits.stack.check_thread();
    limits: Limits,
    limits: Limits,
    limits: Limits,
    limits: Limits,
    limits: Limits,
    limits: Limits,
    m.reads_so_far(|what, id| note_a_read(g, own.as_slice(), (what, id), so_far));
    m.terms_from(&nodes, &roots).expect("terms")
    marked: marks::Marked,
    match table {
    now: Now,
    Option<&'g marks::Marked>,
    Option<Seen<'g>>,
    own: &[ItemRef],
    pub(crate) cores: Mutex<Vec<(std::thread::ThreadId, antt_refiner::Worker)>>,
    pub(crate) fn or_broke(self) -> Result<R, ResourceLimitExceeded> {
    pub(crate) fn or_noted(
    pub(crate) found: Result<R, Option<ResourceLimitExceeded>>,
    pub(crate) idle: Mutex<Vec<Worker>>,
    pub(crate) session: Session,
    pub(crate) steps: u64,
    reads.extend(in_view.then(|| Read::of(it, kind)));
    reads: Trace,
    reason = "a task hands in what its machine has read"
    reason = "it makes the list of reads"
    reason = "the machine notes what it reads of the items that they name"
    reason = "what the machine reads of these is handed to the caller"
    renewed(&copy_of(g).now)
    ResourceLimitExceeded {
    run(seen, limits, false, |m, _| work(m))
    run(seen, limits, false, |m, so_far| {
    run(seen, limits, true, |m, so_far| {
    seen: Seen<'_>,
    seen: Seen<'_>,
    seen: Seen<'_>,
    seen: Seen<'_>,
    shown: bool,
    shown: std::sync::OnceLock<Now>,
    std::cell::Cell<Option<ItemRef>>,
    std::cell::RefCell<(Trace, bool)>,
    std::cell::RefCell<Vec<Resource>>,
    to: &mut (Trace, bool),
    use ReadKind::{Answer, Body, Interface, Rank};
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
    work: impl FnOnce(&mut read::Reader<'_, '_>) -> R,
    work: impl for<'h> FnOnce(&mut Machine<'h>) -> R,
    work: impl for<'h> FnOnce(&mut Machine<'h>, &SoFar) -> R,
    work: impl for<'h> FnOnce(&mut Machine<'h>, &SoFar) -> R,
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
    } else if words > MUCH.max(4 * now.2)
    })
    })
    });
    });
    });
    };
    };
    };
    };
    };
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(clippy::disallowed_methods, reason = "no item is read")]
#[expect(clippy::disallowed_methods, reason = "the task lists what it reads")]
#[expect(clippy::disallowed_methods, reason = "the task lists what it reads")]
) -> Ended<R> {
) -> Ended<R> {
) -> Ended<R> {
) -> Ended<R> {
) -> Ended<R> {
) -> Result<R, ResourceLimitExceeded> {
) {
);
);
)]
)]
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Tasks on the elaborator's values (`antt_values`), and the copy of a session's items that they and the core's runs share.
/// [`computing`] over all that `g` holds, for whoever has no tables of a session: no read is listed.
/// `work` in a task of its own, whose reads are listed however it ends.
/// A machine's read (table × 4 + kind, id), unless it is of an `own` item and not of a symbol's body.
/// A new copy is begun once this one holds more than so many words, and four times what it held after its first [`FIRST_TASKS`] tasks.
/// Items that have been loaded, and the idle machines over them.
/// The body that was kept for a promise is withdrawn from every copy: the one `in_use`, the session's, and the one for what is shown.
/// The copy for a task that begins. To make the first may meet [`Limit::Memory`].
/// The copy in use, how many of its first tasks have begun, and the words that it held at the last of those.
/// the limits that were caught in it; and an item that it has taken in by itself.
/// The same for what is computed to the end, and read back.
/// The same for what is read back to be shown: bodies are marked, and arguments stay folded.
/// The session's items as a machine loads them. With marks, each body comes late.
/// The session's terms as the machine's. They hold no metavariable.
/// Values are computed on what a kernel holds.
/// What a task has read, of items that the session shows; whether an item or a body was among it that the session does not show;
const FIRST_TASKS: u32 = 1 << 10;
const MUCH: usize = 1 << 25;
fn behind(g: &Globals) -> &dyn Copies {
fn copy_of(g: &Globals) -> &Copy {
fn item(table: u8, id: u32) -> ItemRef {
fn note_reads(g: &Globals, m: &mut Machine<'_>, so_far: &SoFar) {
fn renewed(now: &Now) -> Arc<Loaded> {
fn run<R>(
fn run_on<R>(
impl Loaded {
impl Source for Items<'_> {
impl<R> Ended<R> {
mod audit;
mod fired;
mod marks;
mod metas;
mod simplified;
pub(crate) fn computing<R>(
pub(crate) fn has_a_kernel(g: &Globals) -> Result<(), antt_text::refusal::Refusal> {
pub(crate) fn in_a_task<R>(
pub(crate) fn loaded(g: &Globals) -> Arc<Loaded> {
pub(crate) fn met(it: Limit, limits: Limits, (steps, bytes): (u64, u64)) -> ResourceLimitExceeded {
pub(crate) fn note_a_read(
pub(crate) fn over_the_items<R>(
pub(crate) fn take_back(g: &Globals, in_use: Option<&Loaded>, d: DefId) {
pub(crate) fn taken(g: &Globals, m: &mut Machine<'_>, terms: &[TmId]) -> Vec<Tm> {
pub(crate) fn to_be_shown<R>(
pub(crate) mod calls;
pub(crate) mod context;
pub(crate) mod declared;
pub(crate) mod denied;
pub(crate) mod heads;
pub(crate) mod lets;
pub(crate) mod proofs;
pub(crate) mod read;
pub(crate) mod refused;
pub(crate) mod share;
pub(crate) mod walk;
pub(crate) struct Copy {
pub(crate) struct Ended<R> {
pub(crate) struct Loaded {
struct Items<'g>(
type Now = Mutex<(Arc<Loaded>, u32, usize)>;
type SoFar = (
use antt_terms::behind::Copies;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::Globals;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, RecordId, TmId};
use antt_terms::trace::{Read, ReadKind, Trace};
use antt_values::limit::caught;
use antt_values::{Late, Limit, Machine, Session, Source, Stopped, Tm, Worker};
use crate::appended::Appended;
use crate::elab::seen::Seen;
use std::sync::{Arc, Mutex};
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
