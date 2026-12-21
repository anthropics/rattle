// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tasks on the elaborator's values (`antt_values`), and the copy of a session's items that they and the core's runs share.

use crate::appended::Appended;
use crate::elab::seen::Seen;
use antt_terms::Globals;
use antt_terms::behind::Copies;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, RecordId, TmId};
use antt_terms::trace::{Read, ReadKind, Trace};
use antt_values::limit::caught;
use antt_values::{Late, Limit, Machine, Session, Source, Stopped, Tm, Worker};
use std::sync::{Arc, Mutex};

mod audit;
pub(crate) mod calls;
pub(crate) mod context;
pub(crate) mod declared;
pub(crate) mod denied;
mod fired;
pub(crate) mod heads;
pub(crate) mod lets;
mod marks;
mod metas;
pub(crate) mod proofs;
pub(crate) mod read;
pub(crate) mod refused;
pub(crate) mod share;
mod simplified;
pub(crate) mod walk;

/// Items that have been loaded, and the idle machines over them.
pub(crate) struct Loaded {
    pub(crate) session: Session,
    pub(crate) idle: Mutex<Vec<Worker>>,
    pub(crate) cores: Mutex<Vec<(std::thread::ThreadId, antt_refiner::Worker)>>,
}

impl Loaded {
    fn new() -> Arc<Loaded> {
        let (session, (idle, cores)) = (Session::new(), Default::default());
        Arc::new(Loaded {
            session,
            idle,
            cores,
        })
    }
}

/// A new copy is begun once this one holds more than so many words, and four times what it held after its first [`FIRST_TASKS`] tasks.
const MUCH: usize = 1 << 25;
const FIRST_TASKS: u32 = 1 << 10;

/// The copy in use, how many of its first tasks have begun, and the words that it held at the last of those.
type Now = Mutex<(Arc<Loaded>, u32, usize)>;

pub(crate) struct Copy {
    now: Now,
    /// a second copy, whose bodies are marked
    shown: std::sync::OnceLock<Now>,
    marked: marks::Marked,
}

#[expect(
    clippy::disallowed_methods,
    reason = "a task hands in what its machine has read"
)]
fn behind(g: &Globals) -> &dyn Copies {
    g.behind().expect("a kernel is behind")
}

fn copy_of(g: &Globals) -> &Copy {
    let made = || {
        let (now, (shown, marked)) = (Mutex::new((Loaded::new(), 0, 0)), Default::default());
        Box::new(Copy { now, shown, marked }) as Box<_>
    };
    (behind(g).copy().get_or_init(made).downcast_ref()).expect("this one")
}

/// The copy for a task that begins. To make the first may meet [`Limit::Memory`].
pub(crate) fn loaded(g: &Globals) -> Arc<Loaded> {
    renewed(&copy_of(g).now)
}

fn renewed(now: &Now) -> Arc<Loaded> {
    let mut now = now
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let (words, mut before) = (now.0.session.words(), None);
    #[cfg(antt_second_reading)]
    if crate::second_reading::acts(crate::second_reading::Flip::Fresh) {
        now.0 = Loaded::new();
    }
    if now.1 < FIRST_TASKS {
        (now.1, now.2) = (now.1 + 1, words);
    } else if words > MUCH.max(4 * now.2)
        && let Ok(new) = caught(Loaded::new)
    {
        before = Some(std::mem::replace(&mut *now, (new, 0, 0)));
    }
    let it = Arc::clone(&now.0);
    drop((now, before));
    it
}

/// The body that was kept for a promise is withdrawn from every copy: the one `in_use`, the session's, and the one for what is shown.
pub(crate) fn take_back(g: &Globals, in_use: Option<&Loaded>, d: DefId) {
    let Some(in_use) = in_use else { return };
    in_use.session.take_back(d.0);
    for now in [&copy_of(g).now].into_iter().chain(copy_of(g).shown.get()) {
        let now = Arc::clone(
            &now.lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .0,
        );
        now.session.take_back(d.0);
    }
}

fn item(table: u8, id: u32) -> ItemRef {
    match table {
        0 => ItemRef::Def(DefId(id)),
        1 => ItemRef::Data(DataId(id)),
        _ => ItemRef::Record(RecordId(id)),
    }
}

/// The session's items as a machine loads them. With marks, each body comes late.
struct Items<'g>(
    &'g Globals,
    Appended<Vec<u8>>,
    Option<&'g marks::Marked>,
    Option<Seen<'g>>,
);

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "what the machine reads of these is handed to the caller"
)]
impl Source for Items<'_> {
    fn item(&self, table: u8, id: u32) -> &[u8] {
        let whole = self.2.is_none();
        (self.1).push(behind(self.0).part(self.0.showing(), (item(table, id), whole)))
    }

    fn late(&self, def: u32) -> Late<'_> {
        let g = self.0;
        match g.def(DefId(def)).expect("it is held").body {
            DefBody::Checked(it) => {
                let it = self
                    .2
                    .map_or(it, |all| marks::marked(g, (DefId(def), it), all));
                Late::Given(self.1.push(behind(g).gift(g.showing(), DefId(def), it)))
            }
            DefBody::Withheld => Late::NotYet,
            _ => Late::Never,
        }
    }

    fn has_holes(&self, def: u32) -> bool {
        (self.3).is_some_and(|it| it.stands_by_its_signature(DefId(def)).is_some())
    }

    fn bindings(&self, from: usize) -> Vec<Vec<u8>> {
        let all = behind(self.0).bindings(from);
        all.into_iter().map(|it| it.1).collect()
    }
}

/// The session's terms as the machine's. They hold no metavariable.
#[expect(
    clippy::disallowed_methods,
    reason = "the machine notes what it reads of the items that they name"
)]
pub(crate) fn taken(g: &Globals, m: &mut Machine<'_>, terms: &[TmId]) -> Vec<Tm> {
    let (nodes, roots) = antt_text::door::nodes_of(g.showing(), terms);
    m.terms_from(&nodes, &roots).expect("terms")
}

/// What a task has read, of items that the session shows; whether an item or a body was among it that the session does not show;
/// the limits that were caught in it; and an item that it has taken in by itself.
type SoFar = (
    std::cell::RefCell<(Trace, bool)>,
    std::cell::RefCell<Vec<Resource>>,
    std::cell::Cell<Option<ItemRef>>,
);

fn note_reads(g: &Globals, m: &mut Machine<'_>, so_far: &SoFar) {
    let (own, so_far) = (so_far.2.get(), &mut *so_far.0.borrow_mut());
    m.reads_so_far(|what, id| note_a_read(g, own.as_slice(), (what, id), so_far));
}

/// A machine's read (table × 4 + kind, id), unless it is of an `own` item and not of a symbol's body.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "it makes the list of reads"
)]
pub(crate) fn note_a_read(
    g: &Globals,
    own: &[ItemRef],
    (what, id): (u8, u32),
    to: &mut (Trace, bool),
) {
    use ReadKind::{Answer, Body, Interface, Rank};
    let (it, kind) = (
        item(what >> 2, id),
        [Interface, Body, Answer, Rank][what as usize & 3],
    );
    let (items, (Trace { reads }, unseen)) = (g.items(), to);
    // (the built-in definitions go with the build; `incr::of_others` puts its bound in place of an own symbol)
    let symbol = |d| (items.def(d)).is_some_and(|it| matches!(it.body, DefBody::Symbol(_)));
    let bound = || kind == Body && matches!(it, ItemRef::Def(d) if symbol(d));
    if own.contains(&it) && !bound() || matches!(it, ItemRef::Def(d) if g.is_prelude(d)) {
        return;
    }
    let withheld = |d| items.def(d).is_some_and(|it| it.body == DefBody::Withheld);
    let in_view = items.name_of(it).is_some();
    *unseen |= !in_view || kind == Body && matches!(it, ItemRef::Def(d) if withheld(d));
    reads.extend(in_view.then(|| Read::of(it, kind)));
}

pub(crate) struct Ended<R> {
    /// `Err(None)`: it broke
    pub(crate) found: Result<R, Option<ResourceLimitExceeded>>,
    reads: Trace,
    pub(crate) steps: u64,
    broke: Option<Box<dyn std::any::Any + Send>>,
}
