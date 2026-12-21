// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the core sees of the session. A look goes through [`Seen`], which lists its read, or says at its lint why it lists none.
//! What the core's machines read of `item`, `late` and `bindings` is listed by `has_read`.

use super::*;
use crate::appended::Appended;
use crate::directory::DataInfo;
use crate::elab::seen::Seen;
use crate::sparse::Sparse;
use crate::trees::rows;
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::syntax::{DataId, DefId, RecordId};
use antt_tree::finding;
use antt_tree::ids::{Item, Ref, Sort, Table as Of};
use antt_tree::looks::{Around, Glance, Late, Looks, Mark, Prim, at_home};
use antt_tree::made::{Answer, Part};
use antt_tree::names::Made;
use antt_tree::rows::{Derived, Kernel, Row};
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex, OnceLock};

/// The rows that groups have read lately. Past so many, the groups to come begin anew.
#[derive(Default)]
pub(crate) struct ForTheCore(Mutex<Arc<Rows>>);
const MANY: usize = 1 << 16;
const MET: u32 = 9;

impl ForTheCore {
    pub(crate) fn a_row_goes(&self, g: GlobalId) {
        let mut now = self.0.lock().expect("no panic");
        if now.glances.get(g.0).and_then(OnceLock::get).is_some() {
            *now = Arc::default();
        }
    }

    fn now(&self) -> Arc<Rows> {
        let mut now = self.0.lock().expect("no panic");
        let many = now.made.load(Relaxed) > MANY;
        let before = many.then(|| std::mem::take(&mut *now));
        let kept = Arc::clone(&now);
        drop((now, before));
        kept
    }
}

/// Rows as the core reads them, made once for all threads. A row that stands for an item never changes while it does.
#[derive(Default)]
struct Rows {
    made: AtomicUsize,
    rows: Sparse<OnceLock<Box<(KernelRef, Row)>>>,
    constructors: Sparse<OnceLock<Box<[Item]>>>,
    glances: Sparse<OnceLock<Glance>>,
    /// the glances of the lists asked for last, each up to its first instance that may not stay
    lists: Mutex<VecDeque<(Vec<Item>, Vec<Glance>)>>,
}

const LISTS: usize = 32;

enum On<'a> {
    Group(RefCell<&'a mut Elaborating>),
    /// text that is read to be shown, of which nothing is put
    Apart(Seen<'a>),
}

pub(crate) struct Host<'a> {
    on: On<'a>,
    ast: &'a crate::ast::Ast,
    /// the names by which a test's fault can name the group
    #[cfg(test)]
    pub(super) declares: Vec<String>,
    around: Around,
    kept: Arc<Rows>,
    /// kept rows of other modules that were looked at lately, each with the watch that noted the look: another look lists nothing new
    met: [Cell<(u32, u64)>; 1 << MET],
    /// what is handed out and kept nowhere else
    rows: Appended<Row>,
    derived: Appended<(Sort, Derived)>,
    names: Appended<Arc<str>>,
    bytes: Appended<Vec<u8>>,
    /// what holds the body that this run owes
    promised: Option<DefId>,
    /// of the call that ended last
    pub(super) took: std::cell::Cell<u64>,
    /// what stopped the reading apart was no limit
    pub(crate) needs_a_group: std::cell::Cell<bool>,
    /// the ids that the group was given
    own: RefCell<Vec<ItemRef>>,
}

fn old(Ref(table, id): Ref) -> ItemRef {
    match table {
        Of::Def => ItemRef::Def(DefId(id)),
        Of::Data => ItemRef::Data(DataId(id)),
        Of::Record => ItemRef::Record(RecordId(id)),
    }
}

fn new(it: ItemRef) -> Ref {
    match it {
        ItemRef::Def(d) => Ref(Of::Def, d.0),
        ItemRef::Data(x) => Ref(Of::Data, x.0),
        ItemRef::Record(r) => Ref(Of::Record, r.0),
    }
}

pub(super) fn old_limit(it: finding::Limit) -> Limit {
    use finding::Limit as L;
    match it {
        L::Steps => Limit::Steps,
        L::Toil => Limit::Toil,
        L::Bytes => Limit::Bytes,
        L::Rows | L::ForAll => Limit::Rows,
        L::Stack => Limit::Stack,
        L::Ids => Limit::Ids,
        L::Arena => Limit::Arena,
        L::Memory => Limit::Memory,
        L::Body => Limit::Body,
    }
}

/// A body of more nodes is not written before it is opened.
const SHORT: usize = 24;

const HELD: &str = "the core names only what its group can see";

impl<'a> Host<'a> {
    /// Inside [`Elaborating::admit_group`], in a session with a kernel behind it.
    pub(super) fn new(el: &'a mut Elaborating, group: &'a Scoped) -> Host<'a> {
        let told = match &group.kind {
            ScopedKind::Mutual(members) if !members.is_empty() => &members[0],
            _ => group,
        };
        let (rows, derived, names, bytes, own) = Default::default();
        Host {
            promised: match &el.ahead.turn {
                ahead::Turn::OnAHand(it, _) => Some(it.held),
                _ => None,
            },
            took: Default::default(),
            needs_a_group: Default::default(),
            ast: &told.ast,
            #[cfg(test)]
            declares: Default::default(),
            around: Around {
                prefix: el.kernel_prefix.clone(),
                blocks: rows::blocks(&el.stands_here.blocks.blocks),
            },
            kept: el.table.common.for_the_core.now(),
            met: [const { Cell::new((u32::MAX, 0)) }; _],
            on: On::Group(RefCell::new(el)),
            rows,
            derived,
            names,
            bytes,
            own,
        }
    }

    pub(crate) fn apart(
        seen: Seen<'a>,
        ast: &'a crate::ast::Ast,
        blocks: &crate::elab::ModulePrefix,
    ) -> Host<'a> {
        let (rows, derived, names, bytes, own) = Default::default();
        Host {
            promised: None,
            took: Default::default(),
            needs_a_group: Default::default(),
            ast,
            #[cfg(test)]
            declares: Default::default(),
            around: Around {
                prefix: seen.prefix().to_string(),
                blocks: rows::blocks(&blocks.blocks),
            },
            #[expect(
                clippy::disallowed_methods,
                reason = "rows that are kept are read through `Seen::row` first"
            )]
            kept: seen.parts().0.common.for_the_core.now(),
            met: [const { Cell::new((u32::MAX, 0)) }; _],
            on: On::Apart(seen),
            rows,
            derived,
            names,
            bytes,
            own,
        }
    }

    pub(super) fn el(&self) -> &RefCell<&'a mut Elaborating> {
        match &self.on {
            On::Group(el) => el,
            // (the text needs a definition of its own, so it is not read)
            On::Apart(_) => {
                self.needs_a_group.set(true);
                antt_values::limit::limit(antt_values::Limit::Steps)
            }
        }
    }

    fn with<T>(&self, look: impl FnOnce(&Table, &Globals, &crate::incr::Recorder) -> T) -> T {
        match &self.on {
            On::Group(el) => {
                let el = el.borrow();
                look(&el.table, &el.globals, &el.recorder)
            }
            On::Apart(seen) => {
                #[expect(clippy::disallowed_methods, reason = "each look lists its own read")]
                let (table, globals, recorder) = seen.parts();
                look(table, globals, recorder)
            }
        }
    }

    /// Whether `whole` is one name of the module or lies in one of its named blocks, or is a name that antt made below such a one.
    fn declares(&self, table: &Table, whole: &str) -> bool {
        let written = whole.split(".@").next().unwrap_or(whole);
        let own = written.strip_prefix(&self.around.prefix);
        let block = |it: (_, _)| table.home.ways.is_an_outermost_block(it.0);
        own.is_some_and(|it| it.split_once('.').is_none_or(block))
    }

    fn seen<T>(&self, look: impl FnOnce(Seen<'_>) -> T) -> T {
        self.with(|table, globals, recorder| {
            let look = || look(Seen::new(table, globals, recorder));
            // (hashing what was read can stop at a body that is not loaded)
            at_the_door(recorder, look)
        })
    }

    /// The glance, and whether it may be kept.
    #[expect(
        clippy::disallowed_methods,
        reason = "the read of the instances in scope holds the hash of each row, and the key cites those that a late line brings"
    )]
    fn glance(&self, instance: Item) -> (Glance, bool) {
        use antt_terms::syntax::Tm;
        if let Some(kept) = self.kept.glances.get(instance.0).and_then(OnceLock::get) {
            return (*kept, true);
        }
        let (found, stays) = self.with(|table, globals, _| {
            let row = table.instance_in_scope(GlobalId(instance.0));
            let named = !row.private && Made::Generated.above(&row.name).is_none();
            let (KernelRef::Def(d) | KernelRef::Sealed(d)) = row.kernel else {
                return ((None, named), false);
            };
            let (mut ty, mut class) = (globals.def(d).map(|it| it.ty), None);
            let stays = ty.is_some() && table.stays(GlobalId(instance.0));
            while let Some(it) = ty {
                ty = match globals.terms().get(it) {
                    Tm::Pi(_, dom, _) if let Tm::PrfType(_) = globals.terms().get(dom) => None,
                    Tm::Pi(_, _, rest) | Tm::SubTy(rest, ..) | Tm::App(rest, _) => Some(rest),
                    Tm::RecordTy(r, _) => class.replace(Kernel::Record(r.0)).and(None),
                    Tm::DataTy(it, _) => class.replace(rows::kernel(KernelRef::Sort(it))).and(None),
                    _ => None,
                };
            }
            ((class, named), stays)
        });
        if stays {
            _ = self.kept.glances.at(instance.0).set(found);
        }
        (found, stays)
    }

    /// The copy can hold a body that another thread has checked and not yet published. What that names is not in view, and the run stops as at a body that has not come.
    #[expect(
        clippy::disallowed_methods,
        reason = "a no is felt as a limit, so nothing is kept"
    )]
    fn is_in_view(&self, it: ItemRef) {
        if self.with(|_, g, _| g.items().name_of(it).is_none()) && !self.own.borrow().contains(&it)
        {
            self.felt(finding::Limit::Body);
            antt_values::limit::limit(antt_values::Limit::Body)
        }
    }

    /// A fault that a test has put into the group: at its first look, or where it first puts an item.
    #[cfg(test)]
    fn a_tests_fault(&self, places: &[FaultAt]) {
        let On::Group(el) = &self.on else { return };
        let el = el.borrow();
        let due = |at: &&FaultAt| **at != FaultAt::Trial || el.in_a_trial.is_some();
        for name in &self.declares {
            places
                .iter()
                .filter(due)
                .for_each(|at| el.cx().fault_here(*at, name));
        }
    }

    #[expect(
        clippy::disallowed_methods,
        reason = "the core hands in what its machine has read (`has_read`)"
    )]
    fn behind<T>(&self, ask: impl FnOnce(&dyn antt_terms::behind::Copies, &Globals) -> T) -> T {
        self.with(|_, g, recorder| {
            at_the_door(recorder, || ask(g.behind().expect("a kernel is behind"), g))
        })
    }
}

/// A limit of the session's goes on as one of the core's.
fn at_the_door<T>(recorder: &crate::incr::Recorder, look: impl FnOnce() -> T) -> T {
    use antt_values::Limit as Its;
    antt_terms::store::catch_resource_limit(look).unwrap_or_else(|met| {
        let for_all = met.limit == antt_text::words::FOR_ALL_TASKS;
        let met = Limit::of(met.resource);
        recorder.limit_felt(met);
        antt_values::limit::limit(match met {
            Limit::Steps | Limit::Toil => Its::Steps,
            Limit::Arena | Limit::Memory => Its::Memory,
            Limit::Bytes => Its::Bytes,
            Limit::Rows if for_all => Its::ForAll,
            Limit::Rows => Its::Rows,
            Limit::Stack => Its::Stack,
            Limit::Ids => Its::Ids,
            Limit::Body => Its::Body,
        })
    })
}

impl Looks for Host<'_> {
    fn around(&self) -> &Around {
        &self.around
    }

    fn row(&self, g: Item) -> &Row {
        #[cfg(test)]
        self.a_tests_fault(&[FaultAt::Signature, FaultAt::Open]);
        let met = &self.met[(g.0.wrapping_mul(0x9e37_79b1) >> (32 - MET)) as usize];
        let watch = self.with(|table, _, _| table.watch_over_others(GlobalId(g.0)));
        if watch.is_some_and(|watch| met.get() == (g.0, watch))
            && let Some(kept) = self.kept.rows.get(g.0).and_then(OnceLock::get)
        {
            return &kept.1;
        }
        self.seen(|seen| {
            let row = seen.row(GlobalId(g.0));
            #[cfg(test)]
            if row.name == "breaks" {
                self.a_tests_fault(&[FaultAt::ALook, FaultAt::Once]);
            }
            if let KernelRef::Unadmitted | KernelRef::Waiting(_) | KernelRef::Set = row.kernel {
                return self.rows.push(rows::row(row));
            }
            let made = || {
                self.kept.made.fetch_add(1, Relaxed);
                Box::new((row.kernel, rows::row(row)))
            };
            match &**self.kept.rows.at(g.0).get_or_init(made) {
                (kernel, kept) if *kernel == row.kernel => {
                    watch.inspect(|&watch| met.set((g.0, watch)));
                    kept
                }
                _ => self.rows.push(rows::row(row)),
            }
        })
