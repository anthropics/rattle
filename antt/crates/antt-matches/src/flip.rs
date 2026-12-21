





















                at,
                con,
                declared,
                earlier,
                head,
                rule,
                split,
            bits |= 1 << known.unwrap_or_else(|| panic!("ANTT_FLIP: no flip is called {name}"));
            let (name, number) = word.split_once('=').unwrap_or((word, ""));
            let earlier = &stand_ins[..con];
            let here = Case {
            let in_the_case = st.copied(s);
            let known = NAMES.iter().position(|it| *it == name);
            methods.push(case(s, f, in_the_case, here, alive, unserved)?);
            seed = number.parse().unwrap_or(seed);
            };
        (bits, seed)
        .filter(asked)
        .map(|k| (NAMES[k], ACTED[k].load(Ordering::Relaxed)))
        all.reverse();
        false => 0,
        for con in (0..n).rev() {
        for word in all.split(',').filter(|it| !it.is_empty()) {
        let (mut bits, mut seed) = (0, 1);
        let all = std::env::var("ANTT_FLIP").unwrap_or_default();
        let stand_ins = vec![head.motive.clone(); n];
        methods.reverse();
        self.0.set(self.1);
        Set(switch, switch.replace(now))
        true => (arena.wrapping_add(asked().1).wrapping_mul(2654435761) >> 16) % 61,
        }
        }
    "nodes", "share", "fresh", "cases", "faces", "waits", "leave", "alone", "lists",
    (0..NAMES.len())
    (alive, unserved): (&[Alive<S::T>], &Unserved),
    (f, st): (&Function<S::T>, &State<S::T>),
    (rule, at): (Rule, At<S>),
    (split, head, declared): (&Split<S::T>, &ElimHead<S::T>, &Rc<Declared<S::T>>),
    *ASKED.get_or_init(|| {
    /// Sets `switch` to `now`.
    ACTED[flip as usize].fetch_add(on.into(), Ordering::Relaxed);
    all
    Alone,
    asked().0 & if OFF.get() { !IN_A_RUN } else { !0 }
    Cases,
    Faces,
    fn drop(&mut self) {
    Fresh,
    if all.len() > 1 && acts(flip) {
    if n > 1 && !declared.path_constructors && !s.seeking() && acts(Flip::Cases) {
    Leave,
    let _off = off();
    let asked = |k: &usize| asked().0 & 1 << k != 0;
    let n = declared.cons.len();
    let on = on(flip);
    Lists,
    match on(Flip::Nodes) {
    methods: &mut Vec<Tm<S>>,
    Nodes,
    Ok(())
    on
    on_now() & 1 << flip as u32 != 0
    on_now() & IN_A_RUN != 0
    pub fn new(switch: &'static LocalKey<Cell<bool>>, now: bool) -> Set {
    run()
    s: &mut S,
    Set::new(&OFF, true)
    Share,
    static ASKED: OnceLock<(u32, u32)> = OnceLock::new();
    static OFF: Cell<bool> = const { Cell::new(false) };
    turn(flip, &mut all);
    Waits,
    }
    }
    }
    }
    }
    })
#[allow(missing_docs)]
#[derive(Clone, Copy)]
) -> Made<S, ()> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! something on which no meaning may depend. The variable `ANTT_FLIP` names those that are on, with commas between.
//! state is global, as the kernel's switch for the plain way is.
//! Switches for a build that tests antt (`tools/cfg/second-reading.toml`). Each turns the other way
//! They stand here because antt-elab can name this crate, and this crate names no other. No program for users has this file, so its
/// [`on`], and a yes is counted.
/// [`turn`], by value.
/// `run`, with those [`off`].
/// A switch of this thread that is set until this is dropped.
/// From `Cases` on, a flip acts inside a declaration's run, so the run can be made again [`without`] it.
/// How often [`acts`] has said yes, for each flip that is on.
/// Makes the methods of a split from the last to the first, if the flip is on. The motive stands in for the methods before a case: with no
/// path constructor, no method's type looks into them.
/// Reverses `all` if `flip` is on.
/// The flips as bits, and the number after `nodes=`.
/// The flips that act inside a run are off until this is dropped.
/// What is turned. `tools/second-reading/README.md` says what each does.
/// Whether `flip` is on.
/// Whether a flip is on that a run can be made [`without`].
/// With how many idle nodes the arena of surface terms number `arena` begins.
];
const IN_A_RUN: u32 = !0 << Flip::Cases as u32;
const NAMES: [&str; 9] = [
fn asked() -> (u32, u32) {
fn on_now() -> u32 {
impl Drop for Set {
impl Set {
pub enum Flip {
pub fn acted() -> impl Iterator<Item = (&'static str, u32)> {
pub fn acts(flip: Flip) -> bool {
pub fn idle_nodes(arena: u32) -> u32 {
pub fn off() -> Set {
pub fn on(flip: Flip) -> bool {
pub fn some_act_in_a_run() -> bool {
pub fn turn<T>(flip: Flip, all: &mut [T]) {
pub fn turned<T>(flip: Flip, mut all: Vec<T>) -> Vec<T> {
pub fn without<R>(run: impl FnOnce() -> R) -> R {
pub struct Set(&'static LocalKey<Cell<bool>>, bool);
pub(crate) fn last_case_first<S: Sem>(
static ACTED: [AtomicU32; NAMES.len()] = [const { AtomicU32::new(0) }; NAMES.len()];
thread_local! {
use crate::deriv::Split;
use crate::sem::{At, Declared, ElimHead, Rule, Sem, Tm};
use crate::split::{Case, case};
use crate::state::State;
use crate::text::{Function, Unserved};
use crate::tree::Alive;
use crate::why::Made;
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::OnceLock;
use std::thread::LocalKey;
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
