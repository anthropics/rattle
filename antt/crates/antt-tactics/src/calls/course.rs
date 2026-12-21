// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls through which a value computes (its way), and the one at which a reading stops and which it shows.

use super::{Made, Passed, Reading, Shown};
use crate::Tc;
use crate::matcher::{Frame, Way};
use antt_values::{DefId, Kind, Levels, Tag, Val, View};
use std::mem::discriminant;
use std::rc::Rc;

/// A call of the way at which a reading may stop: any but a step of compiled code, or the holder of a sealed constant's body.
#[derive(Clone, Copy)]
struct Link {
    /// its index in `way.calls`
    at: usize,
    node: Val,
    def: DefId,
    made: Made,
    /// the index in `way.over` of the innermost frame over it, and the number of frames over it, each argument counted
    over: usize,
    frames: usize,
    /// the length of [`Course::told`] when it was met
    told: usize,
}

/// The way of a value, as far as a reading has followed it.
pub(super) struct Course {
    way: Rc<Way>,
    /// the value, if `way` is the one that the matcher keeps for it
    of: Option<Val>,
    /// how many calls of the way have been read, and the head form once all have
    read: usize,
    end: Option<Val>,
    links: Vec<Link>,
    /// for each entry of `way.over`, of that frame and those outside it: whether one is an eliminator, and how many are not applications
    marks: Vec<(bool, u32)>,
    fired: bool,
    /// a call that waits under an eliminator was opened
    hides: bool,
    /// calls that are charged besides those read: they lie beyond the link at which the reading stops
    further: u64,
    /// the definitions that are reported as opened
    told: Vec<DefId>,
    /// the link that is opened by a clause, and what it reads as
    clause: Option<(usize, Val)>,
    passed: Vec<Passed>,
}

/// The index of the link at which a reading stops, and whether it waits. `None`: it goes to the end, or on from [`Course::clause`].
pub(super) type Stop = Option<(usize, bool)>;

/// What the way has come to, in the plain reading.
#[derive(Clone, Copy, PartialEq)]
enum Outcome {
    Waits,
    Fired,
    AFunction,
    /// the call only stands for the end, as an abbreviation does
    StandsFor,
}

fn no_way() -> Rc<Way> {
    Rc::new(Way {
        calls: Vec::new(),
        over: vec![(Val::NONE, 0, 0)],
        kept: 1,
        end: None,
        by_name: Default::default(),
    })
}

impl Course {
    /// Reads up to the first link. The computed reading builds a way of its own, since it may go on from what a call came to by itself.
    pub fn from(tc: &mut Tc, v: Val, how: Reading) -> Course {
        let mut it = Course {
            way: no_way(),
            of: (!how.computed).then_some(v),
            read: 0,
            end: None,
            links: Vec::new(),
            marks: vec![(false, 0)],
            fired: false,
            hides: false,
            further: 0,
            told: Vec::new(),
            clause: None,
            passed: Vec::new(),
        };
        it.goes_on(tc, (v, v), 0);
        it
    }

    /// The next call, and the innermost frame over it; none at the end. `from` and `over` are for [`Tc::down`], on a way of its own.
    fn next(&mut self, tc: &mut Tc, from: (Val, Val), over: usize) -> Option<(Val, usize)> {
        match self.of {
            Some(_) if self.read < self.way.calls.len() || self.way.end.is_some() => {}
            Some(v) => {
                // (dropped first, so that the matcher's way is not shared while it grows)
                self.way = no_way();
                self.way = tc.way(v, self.read + 1);
            }
            None => {
                let way = Rc::get_mut(&mut self.way).expect("its own");
                way.end = tc.down(way, from, over);
            }
        }
        for &(frame, outer, _) in self.way.over[..self.way.kept].iter().skip(self.marks.len()) {
            let (kind, (elim, others)) = (tc.m.kind(frame), self.marks[outer]);
            let other = kind != Kind::App;
            (self.marks).push((elim || kind == Kind::Elim, others + u32::from(other)));
        }
        let next = self.way.calls.get(self.read).copied();
        self.end = self.way.end.filter(|_| next.is_none());
        let (mut node, mut over) = next?;
        self.read += 1;
        // (a function that was projected or returned has its arguments over it as a frame: they join the call)
        while let (frame, outer, 1..) = self.way.over[over]
            && [tc.m.kind(frame), tc.m.kind(node)] == [Kind::App, Kind::Call]
        {
            (node, over) = (tc.m.apps(node, tc.m.parts(frame).from(1).iter()), outer);
        }
        Some((node, over))
    }

    /// Reads up to the next link, or to the end.
    fn goes_on(&mut self, tc: &mut Tc, mut from: (Val, Val), mut over: usize) {
        while let Some((node, under)) = self.next(tc, from, over) {
            let def = tc.def_called(node);
            let made = tc.made(def);
            // (a sealed constant and the definition that holds its body are one call)
            let sealed = Some(from.1).filter(|&it| it != node && it.tag() == Tag::Call);
            let holds = sealed.is_some_and(|it| tc.holder(tc.def_called(it)) == Some(def));
            over = under;
            if made != Made::Step && !holds {
                return self.links.push(Link {
                    at: self.read - 1,
                    node,
                    def,
                    made,
                    over,
                    frames: self.way.over[over].2,
                    told: self.told.len(),
                });
            }
            from = self.unfolded(tc, node, made);
        }
    }

    /// What [`Course::next`] goes on from. The matcher's way needs nothing.
    fn unfolded(&mut self, tc: &mut Tc, node: Val, made: Made) -> (Val, Val) {
        if matches!(made, Made::Shared | Made::Step) {
            tc.may_name_cases(node);
        }
        match self.of {
            Some(_) => (Val::NONE, Val::NONE),
            None => (tc.m.step(node), node),
        }
    }

    /// Unfolds the last link, and reads on.
    fn opens(&mut self, tc: &mut Tc) {
        let last = self.links[self.links.len() - 1];
        if matches!(last.made, Made::Text | Made::Shared) {
            self.told.push(last.def);
        }
        let from = self.unfolded(tc, last.node, last.made);
        self.goes_on(tc, from, last.over);
    }

    fn is_eliminated(&self, it: Link) -> bool {
        self.marks[it.over].0
    }

    /// A frame other than an application stands over it.
    fn is_taken_apart(&self, it: Link) -> bool {
        self.marks[it.over] != (false, 0)
    }

    /// The frames from entry `inner` of `way.over` outward, short of entry `outer`.
    fn between(&self, mut inner: usize, outer: usize) -> impl Iterator<Item = Val> {
        let floor = self.way.over[outer].2;
        std::iter::from_fn(move || {
            let (frame, next, count) = self.way.over[inner];
            inner = next;
            (count > floor).then_some(frame)
        })
    }

    /// Link `k` is by cases, its body has put an eliminator on one of its arguments, and that argument is stuck.
    fn waits_on_an_argument(&mut self, tc: &mut Tc, k: usize, how: Reading) -> bool {
        tc.m.meter.probe();
        let (call, next) = (self.links[k], self.links[k + 1]);
        let args = tc.m.parts(call.node).from(1);
        let mut found = None;
        for frame in self.between(next.over, call.over) {
            if tc.m.kind(frame) == Kind::Elim {
                let on = tc.m.below(frame);
                found = found.or(args.iter().any(|a| tc.as_known(a) == on).then_some(on));
            }
        }
        let Some(on) = found.filter(|_| tc.is_by_cases(call.node)) else {
            return false;
        };
        let stuck = tc.m.force(on).stuck();
        if stuck {
            self.further = tc.calls_on_the_way(on, how).saturating_sub(1);
        }
        stuck
    }

    /// How many of the frames over the link are still the outermost frames of the end, each argument counted.
    /// Eliminators are compared by their cases, projections by their labels, the others by kind alone.
    fn standing(&self, tc: &mut Tc, link: Link, end: Val) -> usize {
        let over = Vec::from_iter(self.between(link.over, 0));
        let (mut v, mut args, mut count) = (end, 0, 0);
        for &frame in over.iter().rev() {
            let kind = tc.m.kind(frame);
            if !(tc.m.is_frame(v) && tc.m.kind(v) == kind) {
                break;
            }
            let mut more = 1;
            match kind {
                Kind::App => {
                    let has = tc.m.parts(v).len() - 1 - args;
                    more = tc.m.parts(frame).len() - 1;
                    if has < more {
                        return count + has;
                    }
                    args = if has > more { args + more } else { 0 };
                }
                Kind::Proj if tc.m.aux(v) != tc.m.aux(frame) => break,
                Kind::Elim if !same_cases(tc, v, frame) => break,
                _ => {}
            }
            count += more;
            if args == 0 {
                v = tc.m.below(v);
            }
        }
        count
    }

    /// Beneath the frames over the link, the end takes apart what begins as a stuck argument of the link does: the same head, under
    /// frames of the same kinds and labels. An argument is computed for this only if it may name that head.
    fn ends_on_an_argument(&self, tc: &mut Tc, last: Link, end: Val) -> bool {
        let Some(whole) = tc.spine(end) else {
            return false;
        };
        let own = &whole.frames[..whole.frames.len().saturating_sub(last.frames)];
        let Some(most) = own.iter().rposition(|it| !matches!(it, Frame::App(_))) else {
            return false;
        };
        let begins = |tc: &mut Tc, a: Val| {
            let Some(its) = Some(a).filter(|a| a.stuck()).and_then(|a| tc.spine(a)) else {
                return false;
            };
            let constant = |tc: &mut Tc, v: Val| match tc.m.view(v) {
                View::Rigid(d, ..) => Some((d.0, tc.m.levels_at(v))),
                View::Blank(b, _) => Some((b.0, Levels(u32::MAX))),
                _ => None,
            };
            let same = its.head == whole.head
                || constant(tc, its.head).is_some_and(|it| constant(tc, whole.head) == Some(it));
            same && its.frames.len() <= most
                && its.frames.iter().zip(own).all(|both| match both {
                    (Frame::Proj(a), Frame::Proj(b)) => a == b,
                    (a, b) => discriminant(a) == discriminant(b),
                })
        };
