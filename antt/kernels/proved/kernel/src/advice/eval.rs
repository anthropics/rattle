




















































                            ..at.under(1)
                            x: 0,
                        && self.forces(g, f, len(t) - 1, j, fuel)
                        base,
                        CHEAP
                        fuel,
                        g,
                        it.is_some_and(|(body, n, _)| self.needs(g, base, body, at.under(n), fuel))
                        kid(t, 2),
                        row.cost as u32
                        Sought {
                        },
                    ) && self.needs(g, base, kid(t, 1), at, fuel)
                    _ if tag(h) == DEF => h,
                    base,
                    depth: bound as u64,
                    fuel,
                    g,
                    hyps: 0,
                    if given > 0 { kid(t, 0) } else { t },
                    if len(t) > 1 + row.takes as usize {
                    j + given,
                    k: 0,
                    kid(t, 2)
                    kid(t, Some(at).filter(|&at| at > 0 && at < len(t))?)
                    let at = self.first(g, t, |row| (each(row), true).1);
                    lets += 1;
                    lv: none(),
                    n + given,
                    None => return false,
                    row.pinned = true;
                    self.needs(g, base, kid(t, j), at, fuel)
                    Some(i) => lookup(&held, i as usize),
                    vals: Vec::new(),
                    x: (bound - j) as u64,
                    || methods(g, h, 0).all(|it| {
                    || self.needs(
                    }
                    } else {
                    })
                && len(t) == 2
                && self.carries(g, none(), kid(t, 0), n - bound, j - bound, fuel);
                && self.forces(
                && tag(kid(t, 0)) == CASES
                (1..len(t)).any(|j| {
                (false, _) => 0,
                (sealed, holds) = (sealed || row.set != 0, holds && row.holds(cx))
                (true, false) => NO_SET,
                (true, true) => symbols(cx) as u32,
                );
                ..Seen::default()
                // (one in the last place is better left to the loop)
                0
                0 => t = kid(globals::find(g, DEF, aux(f)), 1),
                2 + own + below(self, 1)
                _ => return None,
                a.eval.study(g, cx, c, text(f), n);
                APP => {
                at.k < len(t) && self.needs(g, base, kid(t, at.k), at, fuel)
                BVAR => return aux(t).checked_sub(lets).filter(|_| steps > lets),
                cost as u16
                f,
                fuel,
                g,
                key,
                LET => {
                let f = match aux(h).checked_sub(at.depth) {
                let held = Env {
                let own = self.row(kid(t, 0)).map_or(0, |row| {
                op => return op < 15 && n == 2,
                PROJ => kid(t, 0),
                return false;
                row.set = symbols(cx) as u32;
                self.needs(g, base, body, Sought { x, hyps, k, depth }, fuel)
                self.needs(g, base, kid(t, 2), at.under(1), fuel)
                self.needs(g, base, kid(t, len(t) - 1), at, fuel)
                Sought {
                t,
                THE => kid(t, 1),
                }
                }
                })
                });
                },
                };
                };
            && e.vals.iter().rev().take(8).all(|&v| top(v) == 0);
            && len(h) == 2
            && self.needs(
            && top(h) == 0
            (APP, BVAR | DEF) => {
            (APP, BVAR) if aux(h) < 64 && at.hyps >> aux(h) & 1 == 1 => {
            (APP, CASES) if len(t) == 2 + rule::indices(g, h) => {
            (BVAR, _) => true,
            (LET, _) => {
            (PROJ, _) => self.needs(g, base, kid(t, 0), at, fuel),
            (row.calls, row.takes) = (row.calls + 1, n as u8);
            (tag(t) == LAM).then(|| (kid(t, 0), n + 1, hyps << 1 | h))
            (THE, _) => self.needs(g, base, kid(t, 1), at, fuel),
            )
            *fuel = fuel.saturating_sub(1);
            *row = Seen {
            .and_then(|x| (takes as u64).checked_sub(x))
            .demand(g, t, &mut |row| {
            .filter(|row| len(t) > row.takes as usize && applies(row))
            .filter(|row| row.key == self.task | aux(c))
            .is_some_and(|row| row.calls == HOT && len(t) == 1 + row.takes as usize)
            .map_or(0, |row| row.first as usize)
            .of(kid(t, 0))
            .then(|| &self.seen[aux(c) as usize % ROWS])
            .unwrap_or(0);
            0
            _ => 1 + below(self, 0),
            _ => false,
            a.eval.study(g, cx, c, text(f), n);
            APP if !matches!(tag(kid(t, 0)), CASES | DATA | RECORD) => CHEAP,
            APP if tag(kid(t, 0)) == DEF => {
            CLO | WCLO => CHEAP,
            depth: self.depth + n,
            hyps: self.hyps.checked_shl(n as u32).unwrap_or(0),
            if holds && (first, takes) == (row.first.into(), row.takes.into()) {
            if row.calls == HOT {
            if tag(t) != LAM || mask(kid(t, 0)) & 1 != 0 {
            it.is_some_and(|(body, depth, hyps)| {
            k if k == FVAR || k == PI || (LEVELED..BINDERS).contains(&k) => 1,
            k: self.k,
            let given = if tag(t) == APP { len(t) - 1 } else { 0 };
            loop_of(a, kid(h, 0), len(t) - 1).map_or(0, |it| it.needed)
            looping: false,
            loops: Jotter::default(),
            match native::binding(g, f) % 32 {
            return (n, true);
            return *fuel > 0
            return 1 + rule::indices(g, h);
            return false;
            return false;
            return tag(t) == APP
            return;
            row.cost = if cost < CHEAP && !row.pinned {
            row.first = first as u8;
            row.set = match (sealed && first > 0, holds) {
            seen: Box::new([Seen::default(); ROWS]),
            t = kid(t, 0);
            t = kid(t, len(t) - 1);
            t = match tag(t) {
            task: 1 << 32,
            x: self.x + n,
            |&k: &usize| !inert(s[args - k]) && a.eval.carries(g, f, text(f), args, k, &mut 512);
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
            })
            })
            };
            };
            };
            };
        !more
        && !closed(t)
        && !closed(t)
        && !in_place(kid(t, len(t) - decl::nc(d) + at), c)
        && !put_off(t)
        && !put_off(t)
        && a.eval
        && a.eval.of(kid(t, 0)).is_some_and(|row| row.operation)
        && len(t) == 3
        && len(v) == 3
        && matches!(native::binding(g, kid(v, 0)) % 32, 1..=6 | 8..=12 | 14)
        && operand(1)
        && operand(2)
        && tag(t) == APP
        (0..bound).for_each(|_| t = kid(t, len(t) - 1));
        (fields.chain((0..more).map(|_| 0))).try_fold(start, |(t, n, hyps), h| {
        (kid(v, 0), len(v) - 1)
        (n, t) = (n + 1, kid(t, (tag(t) - LAM) as usize));
        (row.key == key).then_some(row)
        (row.operation, row.takes, row.first) = (true, 2, 1);
        (tag(c) == DEF)
        (v, 0)
        *fuel = fuel.saturating_sub(1);
        ..Loop::default()
        .filter(|it| it.args == args)
        .get(store::word(f))
        .loops
        // (if `t` is not the body itself, the way to it may have gone through a seal)
        0 => door::may_unfold(a, g, cx, c),
        _ => 0,
        _ => false,
        _ => s.len(),
        a.eval.looping = true;
        all[tags[k] as usize] = true;
        APP => RIGID[tag(kid(v, 0)) as usize],
        args
        args,
        args.saturating_sub(17)
        CASES => (1 + rule::indices(g, h)).min(len(v)),
        cheap = row.cost > 0;
        CLO | WCLO => HOLDS[tag(kid(v, 0)) as usize],
        for _ in 0..takes {
        for steps in 0..32 {
        if *fuel == 0 || at.x >= 64 || mask(t) >> at.x & 1 == 0 {
        if aux(decl::field(c, j)) != 0 {
        if j > bound {
        if let Some(row) = self.row(c) {
        if let Some(row) = self.row(c).filter(|row| row.set != 0) {
        if n == most {
        if row.calls < HOT {
        if row.key >> 32 != key >> 32 {
        if tag(f) == DEF {
        if tag(h) == CASES {
        if tag(t) != LAM {
        if tag(t) == DEF || tag(t) == APP && tag(kid(t, 0)) == DEF {
        is_data(kid(v, at))
        it.needed = (1..=args.min(16)).find(grows).unwrap_or(0);
        k += 1;
        k if !MOVES[k as usize] => true,
        k if 0 < k && top(s[args - k]) == 0 => args - k,
        let (bound, more) = takes(t, n);
        let (row, key) = (&mut self.seen[aux(c) as usize % ROWS], self.task | aux(c));
        let below = |s: &mut State, from| (from..len(t)).map(|k| s.cost(kid(t, k))).sum::<u32>();
        let c = decl::con(d, at);
        let closed = tag(h) == APP
        let cost = if weight(t) < 255 { self.cost(t) } else { CHEAP };
        let entry = globals::find(g, DEF, aux(c));
        let fields = (0..decl::nf(c)).flat_map(|j| 0..1 + u64::from(aux(decl::field(c, j)) != 0));
        let first = self
        let grows =
        let h = if tag(t) == APP { kid(t, 0) } else { t };
        let h = kid(t, 0);
        let h = lookup(e, aux(kid(t, 0)) as usize);
        let mut holds = true;
        let mut lets = 0;
        let mut sealed = !is_none(kid(entry, 2)) || !same(kid(entry, 1), t);
        let mut t = text(f);
        let start = (kid(t, len(t) - decl::nc(d) + at), 0, 0u64);
        let x = (n - k) as u64;
        match (tag(t), tag(h)) {
        match tag(t) {
        methods(g, t, n).all(|it| {
        n => n <= args,
        None
        return 0;
        return 0;
        return if closed {
        return is_kan(v);
        return s.len();
        self.looping = false;
        self.loops.clear();
        self.of(h)
        self.set == 0 || u64::from(self.set) == symbols(cx)
        self.task = self.task.wrapping_add(1 << 32);
        Sought {
        State {
        t = kid(t, 0);
        tag(kid(v, 0)) == DEF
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
        } else if !row.holds(cx) {
        } else {
        })
        })
        };
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    (0..decl::nc(d)).map(move |at| {
    (0..decl::nf(c)).any(|j| aux(decl::field(c, j)) != 0)
    (n, false)
    /// A bound on the work of the text, of weight below 255, that no node's cell shares.
    /// a caller's `cost` counts on its nodes
    /// A row stays the first comer's for the task.
    /// A row that does not hold under these symbols moves to them once its `first` is found there too.
    /// an operation on two numerals
    /// each variable in `hyps` with its argument `k`. From `depth` on the variables are those that `base` holds.
    /// how many arguments it has past the scrutinee, and the one (from 1) that every case needs
    /// how many arguments its body binds, and the one (from 1) whose head form it needs first
    /// if `first` may rest on an open seal, the set of symbols under which it is known to apply (`NO_SET`: none yet); else 0
    /// if its calls get no node: a bound on the work that is then done again
    /// The same of cases at `n` arguments past the scrutinee.
    /// The same of the function `f` at `n` arguments, and argument `j` (from 1).
    /// the task and the id
    /// the task has found an accumulator
    /// The variable whose head form the text needs before anything can be stuck, if each row passed to `each` applies.
    /// Whether `first` applies.
    /// Whether the text, run to its end on closed values, is sure to force the variable `x`. So does
    a.eval
    a.eval.first(g, t, |row| row.holds(cx))
    a.eval.loops.replace(store::word(f), it);
    a.spent += 1;
    all
    args: usize,
    calls: u16,
    calls: u64,
    CLO, WCLO, APP, THE, PROJ, OUTS, EAPP, SPLIT, COE, HCOM, VTY, VIN, VPROJ, FCOM, BOX, CAP, CON1,
    cof::set_of(cx)
    cost: u16,
    decl::ne(globals::find(g, DATA, aux(c) / PAIR))
    depth: u64,
    door::read(a, DATA, aux(con) / PAIR)
    eager
    eager
    eager && !fresh
    eager && is_kan(v) || tag(v) == UNCON
    first: u8,
    fn cost(&mut self, t: T) -> u32 {
    fn default() -> State {
    fn demand(&self, g: &G, mut t: T, each: &mut dyn FnMut(&Seen)) -> Option<u64> {
    fn first(&self, g: &G, t: T, applies: impl FnOnce(&Seen) -> bool) -> usize {
    fn forces(&self, g: &G, f: T, n: usize, j: usize, fuel: &mut u32) -> bool {
    fn holds(&self, cx: T) -> bool {
    fn needs(&self, g: &G, base: T, t: T, at: Sought, fuel: &mut u32) -> bool {
    fn of(&self, c: T) -> Option<&Seen> {
    fn row(&mut self, c: T) -> Option<&mut Seen> {
    fn study(&mut self, g: &G, cx: T, c: T, mut t: T, takes: usize) {
    fn under(self, n: u64) -> Sought {
    for j in 0..decl::nf(c) {
    hyps: u64,
    if !eager {
    if !eager || fresh || s.len() < 2 || top(f) != 0 || top(s[s.len() - 1]) != 0 {
    if (fresh || cheap) && n == args { 0 } else { n }
    if a.eval.looping && tag(kid(t, 0)) == BVAR {
    if at == 0 {
    if eager && !fresh {
    if it.calls == 64 && rule::indices(g, text(f)) == 0 {
    if let (1..256, Some(row)) = (n, a.eval.row(c)) {
    if let (true, Some(row)) = (it, a.eval.row(c)) {
    if more || n == 0 {
    if tag(c) != DEF {
    it
    it.calls += 1;
    k: usize,
    key: u64,
    let (c, args) = if tag(v) == APP {
    let (d, at) = (rule::declaration(g, t), (aux(con) % PAIR) as usize);
    let (mut all, mut k) = ([false; 256], 0);
    let (n, more) = takes(text(f), args);
    let args = s.len() - 1;
    let c = decl::con(d, at);
    let d = rule::declaration(g, t);
    let h = text(kid(v, 0));
    let it = args == 2 && (1..15).contains(&(native::binding(g, c) % 32));
    let mut cheap = false;
    let mut it = loop_of(a, f, args).unwrap_or(Loop {
    let mut n = 0;
    let operand = |k| tag(kid(v, k)) == NAT || depth > 0 && is_sum(g, kid(v, k), depth - 1);
    looping: bool,
    loops: Jotter<Loop>,
    match it.needed {
    match native::arity(g, c) {
    match tag(h) {
    match tag(v) {
    matches!(tag(v), CLO | WCLO | LET | THE)
    matches!(tag(v), COE | HCOM | TCOE | LCOE | UNCON)
    matches!(tag(v), CON | NAT | BIG | CHAR | STR) || is_higher(v)
    matches!(tag(v), DATA1 | PCON1 | ELIM1 | CON1)
    matches!(tag(v), FHCOM | FCOE) || tag(v) == APP && tag(kid(v, 0)) == PATHCON
    needed || tag(v) == APP && len(v) == 3 && top(v) == 0 && is_sum(g, v, 2)
    needed: usize,
    operation: bool,
    pinned: bool,
    pub fn begin_task(&mut self) {
    pub fn carries(&self, g: &G, base: T, t: T, n: usize, k: usize, fuel: &mut u32) -> bool {
    seen: Box<[Seen; ROWS]>,
    set: u32,
    strict && matches!(tag(x), NAT | BIG)
    tag(f) == APP && (tag(kid(f, 0)) == DEF || former(kid(f, 0)) == CASES && len(f) == 2)
    tag(t) != BVAR && tag(t) < BINDERS && (!closed(t) || put_off(t))
    tag(v) == APP
    takes: u8,
    task: u64,
    true
    UNCON, FHCOM, LCOE, DEF, DATA1, PCON1, ELIM1, FCOE, TCOE, LET,
    while k < tags.len() {
    while matches!(tag(t), LAM | LAMP) {
    x: u64,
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
    }
    }
    }
    }
    }
    } else {
    } else {
    } else {
    })
    });
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
/// A recursion at its arguments is made as a node.
/// An UNCON is always computed: `type_of` knows none, so conversion must not take its fields for neutrals.
/// At how many arguments a call of the function `f` is made as an object; 0: it is entered.
/// From so many calls on, a body is looked at.
/// How many of so many arguments the text's λs bind, and whether it would bind more.
/// No rule applies, as a glance shows.
/// No set of symbols has this number.
/// Of each method that binds its fields and `more` arguments: its body, how many variables that is under, and the hypotheses.
/// Of what eliminates nothing, or is a call.
/// Operations on short numerals, nested at most so deep; no power and no shift to the left.
/// The application gives up its arguments without being computed first.
/// The application is run as it stands: it is a call, which gets a node of its own if it is worth one.
/// The application's own rule is the next step.
/// The cases at this constructor may go on to a hypothesis.
/// The kid of the application whose head form is needed first; or 0.
/// The method's λs take all fields, and name no hypothesis.
/// The number of an ELIM's parameters, motives and methods.
/// The place of an argument that a long recursion on closed values will force; or one past the stack.
/// The set of symbols that holds. Inlined, it widens the evaluator's stack frames.
/// The text is an operation on numerals, which the task has met, at two arguments.
/// The text is wanted as a node, which `later` might not give.
/// What a task has seen of a definition.
/// What a task has seen of a recursion on closed values.
/// What an eliminator takes apart.
]);
const CHEAP: u32 = 400;
const fn set(tags: &[u8]) -> [bool; 256] {
const HOT: u16 = 24;
const NO_SET: u32 = u32::MAX;
const ROWS: usize = 1 << 12;
fn is_sum(g: &G, v: T, depth: u32) -> bool {
fn loop_of(a: &Advice, f: T, args: usize) -> Option<Loop> {
fn methods(g: &G, t: T, more: usize) -> impl Iterator<Item = Option<(T, u64, u64)>> {
fn symbols(cx: T) -> u64 {
impl Default for State {
impl Seen {
impl Sought {
impl State {
pub fn accumulator(a: &mut Advice, g: &G, eager: bool, fresh: bool, f: T, s: &Vec<T>) -> usize {
pub fn computes(eager: bool, v: T) -> bool {
pub fn fires(v: T, at: usize) -> bool {
pub fn first_looked_at(eager: bool, fresh: bool, args: usize) -> usize {
pub fn flattened(f: T) -> bool {
pub fn goes_on(strict: bool, x: T) -> bool {
pub fn head_waits(a: &mut Advice, g: &G, cx: T, v: T) -> bool {
pub fn in_place(mut t: T, c: T) -> bool {
pub fn inert(v: T) -> bool {
pub fn iota(a: &mut Advice, con: T) {
pub fn is_data(v: T) -> bool {
pub fn is_direct(a: &Advice, eager: bool, t: T) -> bool {
pub fn is_due(g: &G, needed: bool, v: T) -> bool {
pub fn is_higher(v: T) -> bool {
pub fn is_internal(v: T) -> bool {
pub fn is_kan(v: T) -> bool {
pub fn is_operation(a: &Advice, eager: bool, t: T) -> bool {
pub fn is_text(v: T) -> bool {
pub fn layered(t: T) -> bool {
pub fn needed_first(a: &Advice, g: &G, cx: T, eager: bool, e: &Env, t: T) -> usize {
pub fn on_numerals(a: &mut Advice, g: &G, c: T, args: usize) -> bool {
pub fn principal_of_application(g: &G, v: T) -> usize {
pub fn recurs(g: &G, t: T, con: T) -> bool {
pub fn shared(g: &G, c: T) -> usize {
pub fn shared_call(a: &mut Advice, g: &G, cx: T, fresh: bool, c: T, f: T, args: usize) -> usize {
pub fn shared_cases(_: &mut Advice, eager: bool, fresh: bool, _f: T, _s: &Vec<T>) -> bool {
pub fn takes(mut t: T, most: usize) -> (usize, bool) {
pub struct State {
pub(super) static MOVES: [bool; 256] = set(&[
static HOLDS: [bool; 256] = set(&[PI, LAM, LAMP, ELAM, EXT, CASES]);
static RIGID: [bool; 256] = set(&[FVAR, DATA, RECORD]);
struct Loop {
struct Seen {
struct Sought {
use crate::{decl, globals, iota as rule, native};
use super::*;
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
