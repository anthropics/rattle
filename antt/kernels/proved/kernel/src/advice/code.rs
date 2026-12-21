// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What gets code, what is put in place in it, and which calls are remembered.
use super::*;
use crate::rewrite::{fixed, is_plain};
use crate::{decl, globals, iota as rule, native};
use std::collections::HashSet;
use store::{Heap, word};

/// A task makes code once it has entered so many texts for their head forms.
const WARM: u64 = 1 << 15;
/// So many entries make a text worth it.
const HOT: u64 = 16;
/// A body of fewer nodes is put in place of its call.
const SMALL: u64 = 40;
/// The instructions on one way through an entry.
const LONG: u64 = 200;
/// Those of a whole entry, past which cases are kept from multiplying.
const LARGE: u64 = 1000;
/// The work that a bet may take.
const BET: u64 = 1024;
/// The same with no sign that the value is needed.
const GUESS: u64 = 48;
/// A call of less work is never remembered.
const CHEAP: u64 = 12;
/// One of this much always is.
const DEAR: u64 = 160;
/// So many calls are worth remembering for one that is found again.
const GAIN: u64 = 2;
/// Where that fails, one in so many still is.
const SAMPLE: u64 = 128;

#[inline(always)]
fn mix(h: u64, w: u64) -> u64 {
    let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
    p as u64 ^ (p >> 64) as u64
}

type Words = HashSet<u64, BuildHasherDefault<Spread>>;

/// What a task has seen of a text.
#[derive(Default)]
struct Site {
    /// how often it was entered with no code, and how many instructions it has
    cold: u64,
    size: u64,
    /// as a thunk: how often it was met, made and forced; the bets lost, and the meeting before which there is no other
    met: u64,
    made: u64,
    forced: u64,
    lost: u32,
    next: u64,
    /// as a call: some were remembered, a dear one too; how many more than paid off
    remembered: bool,
    dear: bool,
    vain: i32,
}

/// A block that is being made.
#[derive(Default)]
struct Block {
    site: usize,
    /// the instructions on the way to here, and since the last: the reductions left, and the turns taken
    steps: u64,
    fuel: u32,
    turns: u32,
    /// the next λ is entered whatever its size; a recursion that is the whole state is taken apart in place
    enters: bool,
    recurs: bool,
    /// the cases at which it begins have no constructor
    stuck: bool,
    /// the last instruction made nothing known
    rests: bool,
    /// the next makes an argument of a recursion (1), which every case needs (2)
    carried: u64,
    /// see `enters`
    passed: bool,
    ways: Vec<usize>,
}

#[derive(Default)]
pub struct State {
    sites: Vec<Site>,
    by_text: HashMap<u64, usize, BuildHasherDefault<Spread>>,
    blocks: Vec<Block>,
    seen: Words,
    unshaped: Words,
    /// the least `top` of what a rule changes
    floor: u64,
    /// the work that remembered calls stand for
    covered: u64,
    /// the turns taken in making code
    effort: u64,
    entries: u64,
    /// the bets under way, which ask for no body that is still to come
    pub bets: u32,
}

impl State {
    pub fn begin_task(&mut self) {
        self.entries = 0;
        if !self.sites.is_empty() {
            *self = State::default();
        }
    }

    fn site(&mut self, f: T, args: usize) -> usize {
        let key = mix(mix(word(kid(f, 1)), word(kid(f, 0))), args as u64);
        *self
            .by_text
            .entry(key)
            .or_insert_with(|| (self.sites.len(), self.sites.push(Site::default())).0)
    }

    fn block(&mut self) -> &mut Block {
        self.blocks.last_mut().expect("a block")
    }

    #[inline(always)]
    fn recalls(&mut self, h: &Heap, site: u64, t: T, kids: &[T], last: bool, now: u64) -> bool {
        let it = &mut self.sites[site as usize];
        let looks = it.remembered && (it.vain < VAIN || it.dear && !last || mix(1, now) % 16 == 0);
        let found = looks && store::is_made(h, tag(t), aux(t), kids);
        if found {
            it.vain = (it.vain - GAIN as i32).max(-1024);
        }
        found
    }

    /// Whether to remember a call that may be worth it.
    #[inline(always)]
    fn keeps(&mut self, site: u64, dear: bool, now: u64) -> bool {
        let it = &mut self.sites[site as usize];
        let kept = dear || it.vain < VAIN || mix(0, now) % SAMPLE == 0;
        if kept {
            (it.remembered, it.dear, it.vain) = (true, it.dear || dear, (it.vain + 1).min(VAIN));
        }
        kept
    }
}

/// After so many calls of a text were remembered in vain, only the dear ones are, and a sample.
const VAIN: i32 = 32;

// States.

pub fn note(forced: bool) -> u64 {
    forced.into()
}

#[inline(always)]
pub fn rule_for(rules: &Vec<(T, T)>, t: T) -> usize {
    rules
        .iter()
        .rposition(|it| same(it.0, t))
        .unwrap_or(rules.len())
}

pub fn place_of(held: &Vec<T>, t: T) -> usize {
    held.iter().position(|&it| same(it, t)).unwrap_or(0)
}

pub fn unchanged(t: T, kids: &Vec<T>) -> bool {
    kids.iter().enumerate().all(|(k, &it)| same(it, kid(t, k)))
}

pub fn begin_rewrite(a: &mut Advice, rules: &Vec<(T, T)>) {
    a.code.floor = rules
        .iter()
        .filter(|it| !same(it.0, it.1))
        .map(|it| top(it.0))
        .min()
        .unwrap_or(u64::MAX)
}

#[inline(always)]
pub fn is_untouched(a: &Advice, t: T) -> bool {
    top(t) < a.code.floor
}

pub fn found_unshaped(a: &mut Advice, t: T) {
    a.code.unshaped.insert(word(t));
}

pub fn begin_walk(a: &mut Advice) {
    a.code.seen.clear()
}

pub fn is_new(a: &mut Advice, t: T) -> bool {
    top(t) != 0 && a.code.seen.insert(word(t))
}

fn is_atom(t: T) -> bool {
    top(t) == 0 || tag(t) == FVAR
}

fn is_ready(t: T) -> bool {
    top(t) == 0 || tag(t) == FVAR && aux(kid(t, 0)) == 1
}

fn is_function(t: T) -> bool {
    matches!(former(t), LAM | LAMP | CASES)
}

fn is_built(t: T) -> bool {
    matches!(tag(t), CON | REC | TUPLE) || is_function(t)
}

/// The method for this constructor may go on to a hypothesis.
fn recurs_at(g: &G, t: T, at: usize) -> bool {
    let d = rule::declaration(g, t);
    let c = decl::con(d, at);
    (0..decl::nf(c)).any(|j| aux(decl::field(c, j)) != 0)
        && !eval::in_place(text(kid(t, len(t) - decl::nc(d) + at)), c)
}

fn is_recursion(g: &G, f: T) -> bool {
    former(f) == CASES
        && (0..decl::nc(rule::declaration(g, text(f)))).any(|at| recurs_at(g, text(f), at))
}

/// A hypothesis that is a function. It is made as eval.rs makes it, which then joins it with its arguments in one call.
fn awaits_arguments(g: &G, t: T) -> bool {
    if tag(t) != APP || len(t) != 2 || !is_recursion(g, kid(t, 0)) {
        return false;
    }
    let cases = text(kid(t, 0));
    let motive = text(kid(cases, 1 + decl::np(rule::declaration(g, cases))));
    tag(motive) == LAM && tag(kid(motive, 0)) == PI
}

/// A type, or a call of what is sealed: likely never to be forced, and cheap if it is.
fn is_idle(a: &mut Advice, g: &G, cx: T, mut t: T) -> bool {
    while is_closure(t) || matches!(tag(t), LAM | APP) {
        t = kid(t, 0);
    }
    if tag(t) != DEF {
        return matches!(
            tag(t),
            PI | EXT | RECTY | TUPLETY | SUB | UNIV | DATA | RECORD
        );
    }
    let entry = globals::find(g, DEF, aux(t));
    let mut ty = kid(entry, 0);
    while matches!(tag(ty), PI | SUB) {
        ty = kid(ty, usize::from(tag(ty) == PI));
    }
    tag(ty) == UNIV || native::binding(g, t) == 0 && door::is_shut(a, cx, entry)
}

/// Whether the text has no more nodes that do something than are left.
fn is_small(a: &mut Advice, g: &G, cx: T, t: T, left: &mut u64) -> bool {
    stack(a);
    if closed(t) || tag(t) == BVAR || is_idle(a, g, cx, t) {
        return true;
    }
    *left = left.saturating_sub(u64::from(tag(t) != LAM));
    *left > 0 && (0..len(t)).all(|k| is_small(a, g, cx, kid(t, k), left))
}

// Turns.

pub fn layered(t: T) -> bool {
    !matches!(tag(t), BVAR | CASES | BINDERS..) && !closed(t)
}

pub fn first_turn(v: T) -> usize {
    match tag(v) {
        APP | PROJ => TURN_OPEN.into(),
        CLO | WCLO | THE if !eval::inert(v) => TURN_ENTER.into(),
        _ => 0,
    }
}

/// After the turn `last` has taken the head from `was` to `f`. 0 is none.
pub fn next_turn(a: &mut Advice, g: &G, cx: T, last: usize, was: T, f: T, s: &Vec<T>) -> usize {
    a.code.effort += 1;
    let it = a.code.block();
    it.fuel = it
        .fuel
        .saturating_sub(matches!(last as u8, TURN_ENTER | TURN_SELECT).into());
    it.turns += 1;
    let deep = it.turns > 400;
    if it.fuel == 0 || cut(a) {
        return 0;
    }
    let (kind, n, turn) = ((last % 8) as u8, s.len(), |kind: u8, n: usize| {
        kind as usize + 8 * n
    });
    let constant = |k: usize| top(f) == 0 && s[n - k..].iter().all(|&v| top(v) == 0);
    if n > 0
        && tag(f) == APP
        && kind != TURN_CALL
        && (len(f) == 2 && is_recursion(g, kid(f, 0)) || len(f) <= native::arity(g, kid(f, 0)))
    {
        return turn(TURN_OPEN, 0);
    }
    if kind != TURN_HEAD
        && kind != TURN_ARGUMENT
        && !(tag(f) == PROJ && same(was, f))
        && (top(f) == 0 || first_turn(f) != 0)
    {
        return turn(TURN_HEAD, 0);
    }
    match former(f) {
        _ if n == 0 => 0,
        LAM | LAMP => {
            let (k, more) = eval::takes(text(f), n);
            let body = (0..k).fold(text(f), |t, _| kid(t, len(t) - 1));
            let enters = std::mem::take(&mut a.code.block().enters);
            if !more && constant(k) {
                turn(TURN_CALL, k)
            } else if enters
                || more
                || top(f) != 0
                || !deep && is_small(a, g, cx, body, &mut { SMALL })
            {
                turn(TURN_ENTER, 0)
            } else {
                0
            }
        }
        CASES => {
            let Some(at) = n.checked_sub(1 + rule::indices(g, text(f))) else {
                return 0;
            };
            let con = match tag(s[at]) {
                _ if kind != TURN_ARGUMENT => return turn(TURN_ARGUMENT, at),
                CON => (aux(s[at]) % PAIR) as usize,
                NAT => usize::from(aux(s[at]) > 0),
                CHAR => 0,
                BIG | STR => 1,
                _ => return 0,
            };
            if top(s[at]) != 0 || !recurs_at(g, text(f), con) {
                turn(TURN_SELECT, 0)
            } else if constant(n) {
                turn(TURN_CALL, n)
            } else {
                0
            }
        }
        DEF if native::arity(g, f) == n => {
            let at = if kind == TURN_ARGUMENT { last / 8 } else { n };
            if constant(n) {
                turn(TURN_CALL, n)
            } else if at > 0 && (at == n || is_ready(s[at])) {
                turn(TURN_ARGUMENT, at - 1)
            } else {
                0
            }
        }
        _ => 0,
    }
}

// Instructions.

pub fn may_move(a: &mut Advice) -> bool {
    let it = a.code.block();
    (it.fuel, it.turns) = (400, 0);
    !it.rests
}

/// Each function answers with the kind of the next instruction, and leaves the way to its part.
struct Plan<'a> {
    a: &'a mut Advice,
    g: &'a G,
    cx: T,
    state: T,
    ways: Vec<usize>,
    at: usize,
    /// the nodes gone through in search of sharing; past a bound, all counts as shared
    walked: usize,
}

impl Plan<'_> {
    /// `rewrite` goes into it.
    fn is_open(&self, t: T) -> bool {
        is_plain(tag(t)) || is_closure(t) && !self.a.code.unshaped.contains(&word(kid(t, 0)))
    }

    fn is_live(&mut self, t: T) -> bool {
        !is_atom(t) && !is_idle(self.a, self.g, self.cx, t)
    }

    /// The first answer for a kid.
    fn any(&mut self, t: T, f: &mut dyn FnMut(&mut Self, usize, T) -> Option<u8>) -> Option<u8> {
        for k in fixed(t)..if self.is_open(t) { len(t) } else { 0 } {
