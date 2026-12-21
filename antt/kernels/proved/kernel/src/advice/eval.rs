// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::{decl, globals, iota as rule, native};

/// What a task has seen of a definition.
#[derive(Clone, Copy, Default)]
struct Seen {
    /// the task and the id
    key: u64,
    calls: u16,
    /// if its calls get no node: a bound on the work that is then done again
    cost: u16,
    /// how many arguments its body binds, and the one (from 1) whose head form it needs first
    takes: u8,
    first: u8,
    /// if `first` may rest on an open seal, the set of symbols under which it is known to apply (`NO_SET`: none yet); else 0
    set: u32,
    /// an operation on two numerals
    operation: bool,
    /// a caller's `cost` counts on its nodes
    pinned: bool,
}

/// The set of symbols that holds. Inlined, it widens the evaluator's stack frames.
#[inline(never)]
fn symbols(cx: T) -> u64 {
    cof::set_of(cx)
}

/// No set of symbols has this number.
const NO_SET: u32 = u32::MAX;

impl Seen {
    /// Whether `first` applies.
    #[inline(always)]
    fn holds(&self, cx: T) -> bool {
        self.set == 0 || u64::from(self.set) == symbols(cx)
    }
}

const ROWS: usize = 1 << 12;
/// From so many calls on, a body is looked at.
const HOT: u16 = 24;
const CHEAP: u32 = 400;

pub struct State {
    task: u64,
    seen: Box<[Seen; ROWS]>,
    loops: Jotter<Loop>,
    /// the task has found an accumulator
    looping: bool,
}

impl Default for State {
    fn default() -> State {
        State {
            task: 1 << 32,
            seen: Box::new([Seen::default(); ROWS]),
            loops: Jotter::default(),
            looping: false,
        }
    }
}

impl State {
    pub fn begin_task(&mut self) {
        self.task = self.task.wrapping_add(1 << 32);
        self.looping = false;
        self.loops.clear();
    }

    #[inline(always)]
    fn of(&self, c: T) -> Option<&Seen> {
        (tag(c) == DEF)
            .then(|| &self.seen[aux(c) as usize % ROWS])
            .filter(|row| row.key == self.task | aux(c))
    }

    /// A row stays the first comer's for the task.
    #[inline(always)]
    fn row(&mut self, c: T) -> Option<&mut Seen> {
        let (row, key) = (&mut self.seen[aux(c) as usize % ROWS], self.task | aux(c));
        if row.key >> 32 != key >> 32 {
            *row = Seen {
                key,
                ..Seen::default()
            };
        }
        (row.key == key).then_some(row)
    }

    /// The variable whose head form the text needs before anything can be stuck, if each row passed to `each` applies.
    fn demand(&self, g: &G, mut t: T, each: &mut dyn FnMut(&Seen)) -> Option<u64> {
        let mut lets = 0;
        for steps in 0..32 {
            t = match tag(t) {
                // (one in the last place is better left to the loop)
                BVAR => return aux(t).checked_sub(lets).filter(|_| steps > lets),
                PROJ => kid(t, 0),
                THE => kid(t, 1),
                LET => {
                    lets += 1;
                    kid(t, 2)
                }
                APP => {
                    let at = self.first(g, t, |row| (each(row), true).1);
                    kid(t, Some(at).filter(|&at| at > 0 && at < len(t))?)
                }
                _ => return None,
            };
        }
        None
    }

    #[inline(always)]
    fn first(&self, g: &G, t: T, applies: impl FnOnce(&Seen) -> bool) -> usize {
        let h = kid(t, 0);
        if tag(h) == CASES {
            return 1 + rule::indices(g, h);
        }
        self.of(h)
            .filter(|row| len(t) > row.takes as usize && applies(row))
            .map_or(0, |row| row.first as usize)
    }

    /// A bound on the work of the text, of weight below 255, that no node's cell shares.
    fn cost(&mut self, t: T) -> u32 {
        let below = |s: &mut State, from| (from..len(t)).map(|k| s.cost(kid(t, k))).sum::<u32>();
        match tag(t) {
            APP if tag(kid(t, 0)) == DEF => {
                let own = self.row(kid(t, 0)).map_or(0, |row| {
                    row.pinned = true;
                    if len(t) > 1 + row.takes as usize {
                        CHEAP
                    } else {
                        row.cost as u32
                    }
                });
                2 + own + below(self, 1)
            }
            APP if !matches!(tag(kid(t, 0)), CASES | DATA | RECORD) => CHEAP,
            CLO | WCLO => CHEAP,
            k if k == FVAR || k == PI || (LEVELED..BINDERS).contains(&k) => 1,
            _ => 1 + below(self, 0),
        }
    }

    /// Whether the text, run to its end on closed values, is sure to force the variable `x`. So does
    /// each variable in `hyps` with its argument `k`. From `depth` on the variables are those that `base` holds.
    fn needs(&self, g: &G, base: T, t: T, at: Sought, fuel: &mut u32) -> bool {
        *fuel = fuel.saturating_sub(1);
        if *fuel == 0 || at.x >= 64 || mask(t) >> at.x & 1 == 0 {
            return false;
        }
        let h = if tag(t) == APP { kid(t, 0) } else { t };
        match (tag(t), tag(h)) {
            (BVAR, _) => true,
            (PROJ, _) => self.needs(g, base, kid(t, 0), at, fuel),
            (THE, _) => self.needs(g, base, kid(t, 1), at, fuel),
            (LET, _) => {
                self.needs(g, base, kid(t, 2), at.under(1), fuel)
                    || self.needs(
                        g,
                        base,
                        kid(t, 2),
                        Sought {
                            x: 0,
                            ..at.under(1)
                        },
                        fuel,
                    ) && self.needs(g, base, kid(t, 1), at, fuel)
            }
            (APP, BVAR) if aux(h) < 64 && at.hyps >> aux(h) & 1 == 1 => {
                at.k < len(t) && self.needs(g, base, kid(t, at.k), at, fuel)
            }
            (APP, BVAR | DEF) => {
                let held = Env {
                    vals: Vec::new(),
                    base,
                    lv: none(),
                };
                let f = match aux(h).checked_sub(at.depth) {
                    _ if tag(h) == DEF => h,
                    Some(i) => lookup(&held, i as usize),
                    None => return false,
                };
                (1..len(t)).any(|j| {
                    self.needs(g, base, kid(t, j), at, fuel)
                        && self.forces(g, f, len(t) - 1, j, fuel)
                })
            }
            (APP, CASES) if len(t) == 2 + rule::indices(g, h) => {
                self.needs(g, base, kid(t, len(t) - 1), at, fuel)
                    || methods(g, h, 0).all(|it| {
                        it.is_some_and(|(body, n, _)| self.needs(g, base, body, at.under(n), fuel))
                    })
            }
            _ => false,
        }
    }

    /// The same of the function `f` at `n` arguments, and argument `j` (from 1).
    fn forces(&self, g: &G, f: T, n: usize, j: usize, fuel: &mut u32) -> bool {
        let mut t = text(f);
        if tag(f) == DEF {
            match native::binding(g, f) % 32 {
                0 => t = kid(globals::find(g, DEF, aux(f)), 1),
                op => return op < 15 && n == 2,
            }
        }
        if tag(t) == DEF || tag(t) == APP && tag(kid(t, 0)) == DEF {
            let given = if tag(t) == APP { len(t) - 1 } else { 0 };
            *fuel = fuel.saturating_sub(1);
            return *fuel > 0
                && self.forces(
                    g,
                    if given > 0 { kid(t, 0) } else { t },
                    n + given,
                    j + given,
                    fuel,
                );
        }
        let (bound, more) = takes(t, n);
        (0..bound).for_each(|_| t = kid(t, len(t) - 1));
        if j > bound {
            return tag(t) == APP
                && len(t) == 2
                && tag(kid(t, 0)) == CASES
                && self.carries(g, none(), kid(t, 0), n - bound, j - bound, fuel);
        }
        !more
            && self.needs(
                g,
                f,
                t,
                Sought {
                    x: (bound - j) as u64,
                    hyps: 0,
                    k: 0,
                    depth: bound as u64,
                },
                fuel,
            )
    }

    /// The same of cases at `n` arguments past the scrutinee.
    pub fn carries(&self, g: &G, base: T, t: T, n: usize, k: usize, fuel: &mut u32) -> bool {
        let x = (n - k) as u64;
        methods(g, t, n).all(|it| {
            it.is_some_and(|(body, depth, hyps)| {
                self.needs(g, base, body, Sought { x, hyps, k, depth }, fuel)
            })
        })
    }

    /// A row that does not hold under these symbols moves to them once its `first` is found there too.
    #[cold]
    fn study(&mut self, g: &G, cx: T, c: T, mut t: T, takes: usize) {
        let entry = globals::find(g, DEF, aux(c));
        // (if `t` is not the body itself, the way to it may have gone through a seal)
        let mut sealed = !is_none(kid(entry, 2)) || !same(kid(entry, 1), t);
        let mut holds = true;
        for _ in 0..takes {
            t = kid(t, len(t) - 1);
        }
        let first = self
            .demand(g, t, &mut |row| {
                (sealed, holds) = (sealed || row.set != 0, holds && row.holds(cx))
            })
            .and_then(|x| (takes as u64).checked_sub(x))
            .unwrap_or(0);
        if let Some(row) = self.row(c).filter(|row| row.set != 0) {
            if holds && (first, takes) == (row.first.into(), row.takes.into()) {
                row.set = symbols(cx) as u32;
            }
            return;
        }
        let cost = if weight(t) < 255 { self.cost(t) } else { CHEAP };
        if let Some(row) = self.row(c) {
            row.first = first as u8;
            row.set = match (sealed && first > 0, holds) {
                (false, _) => 0,
                (true, true) => symbols(cx) as u32,
                (true, false) => NO_SET,
            };
            row.cost = if cost < CHEAP && !row.pinned {
                cost as u16
            } else {
                0
            };
        }
    }
}

#[derive(Clone, Copy)]
struct Sought {
    x: u64,
    hyps: u64,
    k: usize,
    depth: u64,
}

impl Sought {
    fn under(self, n: u64) -> Sought {
        Sought {
            x: self.x + n,
            hyps: self.hyps.checked_shl(n as u32).unwrap_or(0),
            k: self.k,
            depth: self.depth + n,
        }
    }
}

