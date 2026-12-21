// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-judge's calls (wire.md), over the proved kernel.
//!
//! This file is what a yes takes on trust beside the proof: that `Hand::part` says yes only when `admit::prepare`, `admit::judge`,
//! `admit::names` and (but for a judgment) `admit::commit` have returned on what `wire::part` read; that a hand's table is an earlier state of the
//! session's; and that nothing else changes either. A task reads the table and answers with a number, so none of its trees outlasts it.
//! Also on trust: `books::key_of`, the first byte of `books::answer`, the texts of `books::built_in`,
//! and that every part of a session is read with the same `Names`, each frame to its end unless the door never says yes again.
//! That the theorems' premises hold is the word of census.rs.
//! `admit::packs` and then `admit::shelve` may stand for `admit::commit`, and `admit::unshelve` may run between parts,
//! with what `admit::unpacked` made of a copy from the shelf.
//! No tree of a draft heap gets into the session or to a lasting machine, and a memo that has held one is emptied before it is used again.
//! Every lasting heap lives as long as the session.
#![deny(unsafe_code)]
extern crate antt_proved_kernel as kernel;
extern crate antt_proved_store as store;
extern crate antt_proved_wide as wide;

mod books;
mod census;
mod grammar;
mod share;
mod shelf;

pub use census::Census;
use grammar::Items;
use kernel::admit;
pub use kernel::advice::native::operations;
use kernel::advice::{self, Advice, Stop};
use kernel::globals::{G, key, store_row, stored};
use kernel::machine::M;
use kernel::packed::Packed;
use kernel::tag::*;
use kernel::wire::{self, Body, Part, Told};
use share::Share;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, LazyLock, Mutex, MutexGuard};

/// One for a session. If there was no address space for it, every answer is the limit of memory.
#[derive(Clone)]
pub struct Kernel(Option<Arc<Shared>>);

/// It may outlive the borrow of its kernel.
pub struct Door {
    shared: Option<Arc<Shared>>,
    told: Told,
    shut: bool,
}

struct Shared {
    /// those that no exchange is using
    hands: Mutex<Vec<Box<Hand>>>,
    table: Mutex<Table>,
    /// one is held while a body is unpacked, and is taken before `table`
    turns: [Mutex<()>; 32],
    names: advice::door::Names,
    held: shelf::Held,
    pool: store::Pool,
    /// each hand's, kept here since its trees outlast the hand
    loaders: Mutex<Vec<Loader>>,
}

/// A lasting machine, which one hand uses at a time.
type Loader = Arc<Mutex<(M, Share)>>;

struct Table {
    /// a lasting machine
    m: M,
    session: admit::Session,
    /// each row that was written, with its key
    log: Vec<(u64, store::T)>,
    items: Items,
    /// a `commit` did not return (a caller that is already unwinding poisons no lock)
    torn: bool,
    _share: Share,
}

/// What an exchange works with.
struct Hand {
    m: M,
    g: G,
    /// for the texts of a part that are not to stay as trees
    draft: M,
    loader: Loader,
    /// how much of the log `g` has
    known: usize,
    /// steps and bytes
    limits: [u64; 2],
    cost: [u64; 2],
    items: Items,
    /// the stack on which it last ran, whose processor may still hold it
    floor: usize,
    _shares: [Share; 2],
}

enum Said {
    Differ,
    No(u8),
    Limit(u8),
    Broke,
}

impl From<u8> for Said {
    fn from(kind: u8) -> Said {
        Said::No(kind)
    }
}

fn within<X>(work: impl FnOnce() -> X) -> Result<X, Said> {
    catch_unwind(AssertUnwindSafe(work)).map_err(|why| match why.downcast_ref() {
        Some(&Stop::No(kind)) => Said::No(kind),
        Some(&Stop::Limit(kind)) => Said::Limit(kind),
        None if why.is::<store::Full>() => Said::Limit(0),
        None if why.is::<store::NoRoom>() => Said::Limit(7),
        None => Said::Broke,
    })
}

#[allow(unsafe_code)]
fn machine(lasting: bool) -> (M, Share) {
    let share = Share::take();
    // SAFETY: see the head of this file.
    let (h, memo) = unsafe { store::new(lasting, advice::CELLED, share.bytes) };
    (
        M {
            h,
            memo,
            adv: Advice {
                most: u64::MAX,
                until: u64::MAX,
                ..Advice::default()
            },
        },
        share,
    )
}

#[allow(unsafe_code)]
fn loader(pool: &store::Pool, draft: bool) -> (M, Share) {
    let (mut m, share) = machine(true);
    // SAFETY: see the head of this file.
    unsafe { store::join(&mut m.h, pool, draft) };
    m.adv.door.loads = true;
    (m, share)
}

fn untold() -> Told {
    Told {
        names: Vec::new(),
        levels: Vec::new(),
    }
}

#[cfg(not(panic = "unwind"))]
compile_error!("a refusal of this kernel unwinds, so build it with panic = \"unwind\"");

#[inline(never)]
fn successor(n: u8) -> u8 {
    n + 1
}

/// Whether an overflow panics in each of the four crates. Stable Rust tells only by a trial, for which the panic hook is silenced.
static OVERFLOW_PANICS: LazyLock<bool> = LazyLock::new(|| {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| ()));
    let all = [
        successor,
        advice::successor,
        store::successor,
        wide::successor,
    ];
    let panics = all
        .iter()
        .all(|it| catch_unwind(|| it(std::hint::black_box(255))).is_err());
    std::panic::set_hook(hook);
    panics
});

impl Kernel {
    /// # Panics
    /// In a build with no overflow checks.
    pub fn open() -> Kernel {
        assert!(
            *OVERFLOW_PANICS,
            "the antt-proved crates were built without overflow checks, which their proof needs. Set overflow-checks = true in the profile of the root workspace"
        );
        let Ok(pool) = within(store::Pool::open) else {
            return Kernel(None);
        };
        let Ok((mut m, _share)) = within(|| loader(&pool, false)) else {
            return Kernel(None);
        };
        let Ok(session) = within(|| admit::begin(&mut m)) else {
            return Kernel(None);
        };
        let mut table = Table {
            m,
            session,
            log: Vec::new(),
            items: Items::default(),
            torn: false,
            _share,
        };
        table.written(key(COE, 0));
        let (hands, turns, names, held, loaders) = Default::default();
        Kernel(Some(Arc::new(Shared {
            hands,
            table: Mutex::new(table),
            turns,
            names,
            held,
            pool,
            loaders,
        })))
    }

    pub fn connect(&self) -> Door {
        Door {
            shared: self.0.clone(),
            told: untold(),
            shut: false,
        }
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Table> {
        // (it is mostly held for less time than a sleep takes)
        let soon = (0..64).find_map(|_| {
            self.table
                .try_lock()
                .inspect_err(|_| (0..32).for_each(|_| std::hint::spin_loop()))
                .ok()
        });
        let table = soon.unwrap_or_else(|| self.table.lock().unwrap_or_else(|_| store::no_room()));
        // (the door that tore it gave the true reason)
        if table.torn {
            store::no_room()
        }
        table
    }

    fn hand(&self, floor: usize) -> Box<Hand> {
        let idle = {
            let mut all = self.hands.lock().expect("hands");
            all.iter()
                .position(|it| it.floor == floor)
                .map(|k| all.remove(k))
                .or_else(|| all.pop())
        };
        idle.unwrap_or_else(|| {
            let ((mut m, a), (draft, b), g) = (
                machine(false),
                loader(&self.pool, true),
                G {
                    pages: Vec::new(),
                    draft: store::none(),
                    stage: 0,
