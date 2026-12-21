// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The strategy of conversion, after antt-judge's conv.rs. Two calls of one definition are first compared by their arguments (an
//! attempt, whose no is never the answer); else the later definition is unfolded.
use super::*;
use crate::eval::principal_at;
use store::{Memo, word};

/// Attempts on a path beneath one that failed.
const TRIES: u8 = 64;
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
const AT_ONCE: u64 = 64;
/// The work after which an attempt first gives the unfoldings a turn.
const ATTEMPT: u64 = 1 << 18;
/// The work after which the type of two neutrals is first asked whether it has one element.
const GLANCE: u64 = 1 << 12;
/// The work that a first trial of head forms may take.
const TRIAL: u64 = 1 << 14;
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: of closed sides, and of open ones.
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
/// The work after which congruence on stuck sides counts as dear.
const WARY: u64 = 1 << 15;
/// After so many last fields in a row, a chain of constructors is gone down in a loop.
const LONG: u16 = 1 << 10;
/// The loop hands one pair in so many to the other moves and the memo, and only that one takes room on the stack.
const STRIDE: u16 = 1 << 8;

/// What a judgment hands to its premises.
#[derive(Clone, Copy)]
struct Way {
    tries: u8,
    /// the same for two recursions on constructors
    calls: u8,
    /// inside an attempt; one in which two calls that are refused are unfolded where they stand
    flex: bool,
    exact: bool,
}

const PLAIN: Way = Way {
    tries: TRIES,
    calls: TRIES,
    flex: false,
    exact: false,
};

/// What it hands to its own sides, computed.
#[derive(Clone, Copy, Default)]
struct Chain {
    /// how often they were unfolded side by side, and from when on their head forms are tried again
    layers: u32,
    wait: u32,
    began: u64,
    /// the work at which the type is next looked at
    look: u64,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Phase {
    Last,
    Before,
    Stuck,
    Unit,
    Attempt,
    Glance,
    Heads,
    Steps,
    Forced,
    Moved,
}

#[derive(Clone, Copy)]
struct Goal {
    phase: Phase,
    way: Way,
    below: Way,
    chain: Chain,
    waits: [bool; 2],
    alike: bool,
    glanced: bool,
    how: [u8; 2],
    /// the attempt has been made again in vain; it spent its allowance so many times
    resumed: bool,
    rounds: u8,
    /// how many last fields in a row lead here, and whether the premise in hand is one more
    links: u16,
    last: bool,
    /// the definition at which a descent stops
    floor: u32,
    key: u64,
    work: u64,
    judged: u64,
    /// the trial that it stands in, and the one that its unfoldings stand in
    until: u64,
    aside: u64,
}

const BASE: Goal = Goal {
    phase: Phase::Last,
    way: PLAIN,
    below: PLAIN,
    chain: Chain {
        layers: 0,
        wait: 0,
        began: 0,
        look: 0,
    },
    waits: [false; 2],
    alike: false,
    glanced: false,
    how: [BY_NOTHING; 2],
    resumed: false,
    rounds: 0,
    links: 0,
    last: false,
    floor: 0,
    key: 0,
    work: 0,
    judged: 0,
    until: 0,
    aside: 0,
};

#[derive(Default)]
pub struct State {
    goals: Vec<Goal>,
    judged: u64,
    /// how many more nodes twins.rs may look at
    patience: u32,
    /// see `looks_first`
    wary: bool,
    /// in this attempt a pair was refused that was not unfolded; the work before which that is not acted on again
    soft: bool,
    rest: u64,
    /// the work before which no trial of head forms begins, and the least that the next may take
    trials: (u64, u64),
    /// hashes of what was refused, with `task` if for good and else with `epoch`
    noes: Jotter<u64>,
    /// fields that were met applied: the application, or 0 once they have been tried as functions
    met: std::collections::HashMap<u64, u64>,
    task: u64,
    epoch: u64,
}

impl State {
    pub fn begin_task(&mut self) {
        self.goals.clear();
        self.goals.shrink_to(1 << 10);
        if !self.met.is_empty() {
            self.met = Default::default();
        }
        self.noes.clear();
        (self.soft, self.rest, self.trials) = (false, 0, (0, 0));
        (self.task, self.wary) = (self.epoch + 1, false);
        self.epoch += 2;
    }

    #[inline(always)]
    fn top(&mut self) -> &mut Goal {
        self.goals.last_mut().expect("a goal")
    }

    #[inline(always)]
    fn recall(&mut self, key: u64, flex: bool) -> bool {
        let Some(when) = self.noes.get(key) else {
            return false;
        };
        let tried = flex && when == self.epoch;
        self.soft |= tried;
        tried || when == self.task
    }

    fn refuse(&mut self, key: u64, flex: bool) {
        self.noes
            .replace(key, if flex { self.epoch } else { self.task });
    }
}

#[inline(always)]
fn hash(words: [u64; 4]) -> u64 {
    words.iter().fold(0, |h, w| {
        let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
        p as u64 ^ (p >> 64) as u64
    })
}

#[inline(always)]
pub fn is_neutral(v: T) -> bool {
    matches!(
        former(v),
        FVAR | APP | CASES | PROJ | OUTS | EAPP | COE | HCOM | VPROJ | CAP | LCOE | TCOE | DEF
            ..=ELIM
    )
}

#[inline(always)]
fn expands(v: T) -> bool {
    matches!(former(v), LAM | LAMP | ELAM | REC | TUPLE | INS | VIN | BOX)
}

#[inline(always)]
fn is_data(v: T) -> bool {
    matches!(tag(v), CON | NAT | BIG | CHAR | STR)
}

/// Of two kids that have not been opened.
fn may_need_type(a: T, b: T, depth: u8) -> bool {
    let spared = |v| match former(v) {
        APP => matches!(tag(kid(text(v), 0)), FVAR | DEF..=DATA),
        k => matches!(k, FVAR | NAT | BIG | CHAR | STR | PI | UNIV..=DATA),
    };
    !same(a, b) && !spared(a) && !spared(b) && fields_need_type(a, b, depth)
}

fn fields_need_type(a: T, b: T, depth: u8) -> bool {
    let fields = depth > 0 && matches!(tag(a), CON | REC) && tag(a) == tag(b);
    !fields
        || len(a) == len(b)
            && (usize::from(tag(a) == REC)..len(a))
                .any(|k| may_need_type(kid(a, k), kid(b, k), depth - 1))
}

/// Neither side tells its type, and a rule may ask for it.
#[inline(always)]
pub fn needs_type(a: T, b: T) -> bool {
    keeps_type(a, a, b) && !same(a, b) && fields_need_type(a, b, 2)
}

#[inline(always)]
pub fn keeps_type(ty: T, a: T, b: T) -> bool {
    let silent = |v| expands(v) || matches!(tag(v), CON | CON1 | UNCON | ELIM1);
    !is_none(ty) && silent(a) && silent(b)
}

/// The CASES takes apart an empty type, so any two of its scrutinees are equal by η.
#[inline(always)]
fn takes_nothing(g: &G, cases: T) -> bool {
    let d = crate::globals::find(g, DATA, aux(kid(text(cases), 0)) / PAIR);
    crate::decl::nc(d) == 0 && crate::decl::is_plain(d)
}

/// Two scrutinees.
#[inline(always)]
pub fn by_spines(g: &G, cases: T, a: T, b: T) -> bool {
    !same(a, b) && is_neutral(a) && is_neutral(b) && !takes_nothing(g, cases)
}

/// What an elimination stands on. A constant with its arguments is none.
#[inline(always)]
fn below(g: &G, v: T) -> Option<T> {
    if !matches!(tag(v), APP | PROJ | OUTS | EAPP | VPROJ | CAP)
        || tag(v) == APP && matches!(tag(kid(v, 0)), DEF..=ELIM)
    {
        return None;
    }
    let at = principal_at(g, v);
    (at < len(v)).then(|| kid(v, at))
}

pub fn is_frame(g: &G, v: T) -> bool {
    below(g, v).is_some()
}

/// One head under the same kinds of frame. The head may be what an eliminator is about to take apart.
fn alike(ad: &mut Advice, g: &G, mut a: T, mut b: T) -> bool {
    while !same(a, b) {
        if !is_neutral(a) || !is_neutral(b) {
            return !is_neutral(a) && !is_neutral(b);
        }
        if former(a) == CASES && former(b) == CASES {
            return aux(kid(text(a), 0)) == aux(kid(text(b), 0));
        }
        if tag(a) != tag(b) || aux(a) != aux(b) && tag(a) != EAPP || len(a) != len(b) {
            return false;
        }
        ad.spent += 1;
        (a, b) = match (below(g, a), below(g, b)) {
            (Some(x), Some(y)) if tag(a) != APP => (x, y),
            (Some(x), Some(y)) if former(kid(a, 0)) == former(kid(b, 0)) => {
                if former(kid(a, 0)) == CASES {
                    let like = alike(ad, g, kid(a, 0), kid(b, 0));
                    if !like || takes_nothing(g, kid(a, 0)) {
                        return like;
                    }
                }
                (x, y)
            }
            (None, None) if tag(a) == APP => (kid(a, 0), kid(b, 0)),
            (None, None) => return tag(a) != FVAR,
            _ => return false,
        };
    }
    true
}

/// What the frames stand on, and whether an eliminator or a projection is among them.
fn under_frames(ad: &mut Advice, g: &G, mut v: T) -> (T, bool) {
    let mut elim = false;
    while let Some(on) = below(g, v) {
        ad.spent += 1;
        elim |= tag(v) == PROJ || tag(v) == APP && former(kid(v, 0)) == CASES;
        v = on;
    }
    (v, elim)
}

fn recurs(ad: &mut Advice, g: &G, v: T) -> bool {
    !is_neutral(under_frames(ad, g, v).0)
}

#[inline(always)]
fn callee(v: T) -> Option<u64> {
    let f = crate::data::head(v);
    (tag(f) == DEF).then(|| aux(f))
}

/// An operation comes last, since it forces its arguments.
fn ranks_above(ad: &mut Advice, g: &G, d: u64, e: u64) -> bool {
    let mut rank = |id| {
        (
            is_none(crate::globals::find(g, APP, id)),
            door::rank(ad, id),
        )
    };
    d != e && rank(d) > rank(e)
}

#[inline(always)]
pub fn may_be_twins(ad: &mut Advice, a: T) -> bool {
    ad.conv.patience = 256;
    former(a) >= BINDERS
}

#[inline(always)]
pub fn tired(ad: &mut Advice) -> bool {
    ad.conv.patience -= 1;
    ad.spent += u64::from(ad.conv.patience % 4 == 0);
    ad.conv.patience == 0
}

pub fn enter(ad: &mut Advice) {
    ad.conv.goals.push(BASE);
}

pub fn leave(ad: &mut Advice) {
    ad.conv.goals.pop();
    if ad.conv.goals.is_empty() {
        (ad.conv.trials, ad.conv.wary) = ((0, 0), false);
    }
}

pub fn apart(ad: &mut Advice, cx: T, a: T, b: T) -> bool {
    let flex = ad.conv.top().below.flex;
    tick(ad, 1) || ad.conv.recall(hash([word(a), word(b), word(cx), 1]), flex)
}

pub fn found_apart(ad: &mut Advice, cx: T, a: T, b: T) {
    let flex = ad.conv.top().below.flex;
    if !cut(ad) {
        ad.conv.refuse(hash([word(a), word(b), word(cx), 1]), flex);
    }
}

/// Whether to compare the heads of the application as functions; `compared` follows.
pub fn met_again(ad: &mut Advice, whole: T, a: T, b: T) -> bool {
    if tag(a) != PROJ || tag(b) != PROJ || !ad.conv.top().below.flex || cut(ad) {
        return false;
    }
    let first = ad
        .conv
        .met
        .entry(hash([word(a), word(b), 0, 0]))
        .or_insert(word(whole));
    if *first == word(whole) || std::mem::take(first) == 0 {
        return false;
    }
    let until = begin_trial(ad, ATTEMPT / 4);
    ad.conv.goals.push(Goal {
        until,
        resumed: ad.conv.soft,
        ..BASE
    });
    true
}

pub fn compared(ad: &mut Advice) {
    let it = ad.conv.goals.pop().expect("a goal");
    (ad.until, ad.conv.soft) = (it.until, it.resumed);
}

/// The first move. `p`, `q`: the sides wait.
#[inline(never)]
pub fn begin(
    ad: &mut Advice,
    memo: &Memo,
    g: &G,
    cx: T,
    ty: T,
    a: T,
    b: T,
    p: bool,
    q: bool,
) -> u8 {
    let (work, until) = (ad.spent, ad.until);
    let above = ad.conv.top();
    let chain = if above.phase == Phase::Moved {
        above.chain
    } else {
        Chain {
            layers: 0,
            wait: 0,
            began: work,
            look: work + GLANCE,
        }
    };
    let links = if above.last || above.phase == Phase::Moved {
        LONG.min(above.links + u16::from(above.last))
    } else {
        0
    };
