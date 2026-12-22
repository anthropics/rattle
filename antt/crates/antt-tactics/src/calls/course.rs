



























                        return count + has;
                    (a, b) => discriminant(a) == discriminant(b),
                    (Frame::Proj(a), Frame::Proj(b)) => a == b,
                    args = if has > more { args + more } else { 0 };
                    at: self.read - 1,
                    by_a_clause: self.clause.is_some(),
                    call: tc.whole_at(&self.way, it.at),
                    continue;
                    def,
                    frames: self.way.over[over].2,
                    if has < more {
                    let has = tc.m.parts(v).len() - 1 - args;
                    let new = Vec::from_iter(alone.through.iter().copied().filter(new));
                    let new = |d: &DefId| !told.contains(d);
                    let told = &mut self.told;
                    made,
                    more = tc.m.parts(frame).len() - 1;
                    node,
                    over,
                    return Some((k, true));
                    self.further = tc.calls_on_the_way(it.node, how).saturating_sub(1);
                    self.goes_on(tc, (alone.v, alone.v), it.over);
                    through: it.told,
                    told.extend(new);
                    told: self.told.len(),
                    }
                && (next > k + 1 || fewer < others || tc.is_by_cases(self.links[k].node))
                && its.frames.iter().zip(own).all(|both| match both {
                && let Some(further) = tc.waits(it.node, how)
                && may_stay
                ..bare
                ..rest
                .get(k)
                .is_some_and(|it| how.opened.contains(&it.def))
                // (dropped first, so that the matcher's way is not shared while it grows)
                // (the call is read by itself, and if it comes to no call the way goes on from there)
                _ => None,
                _ => {}
                begins(tc, a)
                break;
                break;
                calls: rest.calls + self.read as u64,
                calls: self.read as u64 + bare.calls,
                false => Shown::as_it_is(end),
                fired: self.fired,
                fired: true,
                found = found.or(args.iter().any(|a| tc.as_known(a) == on).then_some(on));
                if alone.call.is_none() {
                if stuck && tc.is_stuck(alone) {
                Kind::App => {
                Kind::Elim if !same_cases(tc, v, frame) => break,
                Kind::Proj if tc.m.aux(v) != tc.m.aux(frame) => break,
                let a = tc.m.force(a);
                let alone = tc.m.force(it.node);
                let alone = tc.read(it.node, Reading { by_clauses, ..how });
                let by_clauses = false;
                let on = tc.m.below(frame);
                let way = Rc::get_mut(&mut self.way).expect("its own");
                may_hide: self.hides || bare.may_hide,
                opened: self.read > 0,
                opened: true,
                passed: self.passed.into(),
                passed: self.passed.into(),
                rest: goes_on.then_some(whole),
                return (next, shown);
                return false;
                return self.links.push(Link {
                return Some((k, true));
                self.further = further;
                self.passed.push(Passed {
                self.told.extend(&*rest.through);
                self.told.push(it.def);
                self.way = no_way();
                self.way = tc.way(v, self.read + 1);
                shown.reverse();
                through: self.told.into(),
                through: self.told.into(),
                true => tc.at_rest(end, how),
                v = tc.m.below(v);
                View::Blank(b, _) => Some((b.0, Levels(u32::MAX))),
                View::Rigid(d, ..) => Some((d.0, tc.m.levels_at(v))),
                way.end = tc.down(way, from, over);
                || constant(tc, its.head).is_some_and(|it| constant(tc, whole.head) == Some(it));
                }
                }
                }
                })
                });
                });
            && [tc.m.kind(frame), tc.m.kind(node)] == [Kind::App, Kind::Call]
            (count > floor).then_some(frame)
            (marks.into_iter().enumerate().rev()).filter(|it| it.0 == 0 || self.may_be_shown(it.1));
            (node, over) = (tc.m.apps(node, tc.m.parts(frame).from(1).iter()), outer);
            (self.marks).push((elim || kind == Kind::Elim, others + u32::from(other)));
            // (a sealed constant and the definition that holds its body are one call)
            // (the constant at the end)
            _ => all.last().copied().filter(|&k| !listed(k)),
            _ if how.held => all.iter().copied().find(|&k| !listed(k)),
            _ if waits => Outcome::Waits,
            begins(tc, a)
            call: Some(it.node),
            calls: self.read as u64 + self.further,
            clause: None,
            count += more;
            end: None,
            fired: false,
            fired: self.fired,
            frame = tc.m.below(frame);
            from = self.unfolded(tc, node, made);
            further: 0,
            hides: false,
            if !(tc.m.is_frame(v) && tc.m.kind(v) == kind) {
            if !goes_on {
            if args == 0 {
            if let Some((next, fewer)) = later
            if made != Made::Step && !holds {
            if may && how.by_clauses && !taken_apart {
            if self.clause.is_some() {
            if taken_apart && (self.is_eliminated(it) || !how.by_clauses) {
            if taken_apart {
            if tc.m.kind(frame) == Kind::Elim {
            inner = next;
            it
            kept: (stuck && !how.computed && it.made == Made::Text).then_some(it.def),
            later = Some((k, others));
            let (frame, next, count) = self.way.over[inner];
            let (goes_on, rest) = (whole.waits(), tc.read_in_part(whole, how));
            let (kind, (elim, others)) = (tc.m.kind(frame), self.marks[outer]);
            let a = tc.as_known(a);
            let bare = match self.over_a_constant(tc, end).is_some() {
            let case = self.links.get(k).is_some_and(|it| it.made == Made::Case);
            let constant = |tc: &mut Tc, v: Val| match tc.m.view(v) {
            let def = tc.def_called(node);
            let end = self.end.expect("the end");
            let frames = self.between(self.links[k].over, 0);
            let holds = sealed.is_some_and(|it| tc.holder(tc.def_called(it)) == Some(def));
            let it = self.links[k];
            let it = tc.by_its_clause(it.node, how);
            let k = self.links.len() - 1;
            let k = self.links.len() - 1;
            let kind = tc.m.kind(frame);
            let made = tc.made(def);
            let may = !how.opened.contains(&it.def) && matches!(it.made, Made::Text | Made::Where);
            let may = self.end.is_none() && self.may_be_shown(self.marks[self.links[k].over]);
            let mut more = 1;
            let other = kind != Kind::App;
            let same = its.head == whole.head
            let sealed = Some(from.1).filter(|&it| it != node && it.tag() == Tag::Call);
            let Some(its) = Some(a).filter(|a| a.stuck()).and_then(|a| tc.spine(a)) else {
            let stand = self.standing(tc, last, end) == last.frames;
            let taken_apart = self.is_taken_apart(it);
            let whole = frames.fold(clause, |v, frame| tc.m.replay(frame, v));
            let whole = tc.m.open(whole);
            links: Vec::new(),
            marks: vec![(false, 0)],
            match kind {
            may_hide: !how.computed,
            names: [].into(),
            None => (tc.m.step(node), node),
            None => self.hides = beneath.is_some(),
            None => self.outcome(tc, how),
            None => {
            of: (!how.computed).then_some(v),
            opened: it.at > 0,
            others += u32::from(tc.m.kind(frame) != Kind::App);
            Outcome::AFunction
            Outcome::Fired
            Outcome::Fired => None,
            Outcome::StandsFor
            Outcome::StandsFor => None,
            over = under;
            passed: self.passed.into(),
            passed: Vec::new(),
            read: 0,
            rest: None,
            return false;
            return false;
            return false;
            return Outcome::StandsFor;
            return Shown {
            return Shown {
            same && its.frames.len() <= most
            self.clause = self.by_a_clause(tc, (k, end), how).map(|it| (k, it));
            self.further = tc.calls_on_the_way(on, how).saturating_sub(1);
            self.links
            self.opens(tc);
            self.opens(tc);
            self.opens(tc);
            self.told.extend(&*bare.through);
            self.told.push(last.def);
            self.told.truncate(self.links[hidden].told);
            shown.extend((!case && !eliminated).then_some(k));
            Some((false, 0)) => Outcome::StandsFor,
            Some(_) => (Val::NONE, Val::NONE),
            Some(_) => Outcome::Waits,
            Some(_) => return None,
            Some(_) if self.read < self.way.calls.len() || self.way.end.is_some() => {}
            Some(at) if at < self.links.len() => return Some((at, waits)),
            Some(v) => {
            stuck,
            tc.may_name_cases(node);
            tc.ways.by_clauses.insert(key, it);
            through: self.told[..it.told].into(),
            told: Vec::new(),
            v: tc.whole_at(&self.way, it.at),
            waits = may && self.waits_on_an_argument(tc, k, how);
            waits(self.ends_on_an_argument(tc, last, end))
            waits(stand && (self.is_eliminated(last) || self.is_stuck_alone(tc, last, end)))
            way: no_way(),
            {
            {
            || args.iter().filter(|&a| may_name(a)).any(|a| {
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
            } else if may
            })
            };
            };
            };
            };
            };
        !eliminated && first.is_none_or(|it| others <= self.marks[it.over].1)
        (0, shown)
        (fits && tc.keeps_a_match(it.node, end)).then_some(())?;
        (tc.m.kind(head) == Kind::Rigid && !link).then_some(())?;
        // (a function that was projected or returned has its arguments over it as a frame: they join the call)
        // (where none is shown, a round shows a call that waits under an eliminator, and other walks open it)
        by_name: Default::default(),
        calls: Vec::new(),
        count
        end: None,
        for &(frame, outer, _) in self.way.over[..self.way.kept].iter().skip(self.marks.len()) {
        for &frame in over.iter().rev() {
        for (k, (eliminated, others)) in all {
        for frame in self.between(next.over, call.over) {
        if let Some((k, clause)) = self.clause {
        if let Some(hidden) = beneath.filter(|_| all.is_empty()) {
        if matches!(last.made, Made::Text | Made::Shared) {
        if matches!(made, Made::Shared | Made::Step) {
        if stuck {
        if tc.is_a_function(end) {
        it
        it.goes_on(tc, (v, v), 0);
        kept: 1,
        known
        known.unwrap_or_else(|| {
        let (call, next) = (self.links[k], self.links[k + 1]);
        let (mut frame, mut others) = (end, 0);
        let (mut node, mut over) = next?;
        let (mut shown, mut later) = (Vec::new(), None);
        let (mut v, mut args, mut count) = (end, 0, 0);
        let (since, all) = self.candidates(tc, constant);
        let (Some(end), Some(&last)) = (self.end, self.links.last()) else {
        let (stuck, taken_apart) = (end.stuck(), self.is_taken_apart(last));
        let all =
        let alone = tc.m.force(it.node);
        let args = tc.m.parts(call.node).from(1);
        let args = tc.m.parts(last.node).from(1);
        let begins = |tc: &mut Tc, a: Val| {
        let beneath = later.find(|&k| waits && self.is_eliminated(self.links[k]));
        let constant = self.end.and_then(|end| self.over_a_constant(tc, end));
        let end = tc.m.force(whole);
        let first = self.links.first();
        let fits = known.map_or_else(|| tc.clause_that_fits(it.node).is_some(), |it| it.is_some());
        let floor = self.way.over[outer].2;
        let frames = |tc: &mut Tc, v| tc.spine(v).map(|it| it.frames.len());
        let from = self.unfolded(tc, last.node, last.made);
        let head = end.stuck().then(|| tc.head_of(end))?;
        let it = self.links[k];
        let it = self.links[k];
        let key = (it.node, tc.ways.key(tc.m.moves(), how));
        let known = args.iter().any(|a| {
        let known = tc.ways.by_clauses.get(&key).copied();
        let last = self.links[self.links.len() - 1];
        let link = self.links.last().is_some_and(operation);
        let listed = |k: usize| {
        let marks = self.links.iter().map(|it| self.marks[it.over]);
        let marks = Vec::from_iter(marks.chain(constant));
        let may = !self.is_eliminated(it) && tc.reads_by_clauses(it.node, how);
        let may_name = |a: Val| whole.head.flags() & !a.flags() == 0 && a.waits();
        let may_stay = stuck || tc.is_a_function(end);
        let mut all = 0..self.links.len();
        let mut found = None;
        let mut it = Course {
        let mut later = since..self.links.len();
        let mut waits = false;
        let next = self.way.calls.get(self.read).copied();
        let operation = |it: &Link| tc.m.kind(it.node) == Kind::Op && it.def.0 == tc.m.aux(head);
        let outcome = match constant {
        let over = Vec::from_iter(self.between(link.over, 0));
        let own = &whole.frames[..whole.frames.len().saturating_sub(last.frames)];
        let shown = match outcome {
        let Some((k, waits)) = at else {
        let Some(most) = own.iter().rposition(|it| !matches!(it, Frame::App(_))) else {
        let Some(on) = found.filter(|_| tc.is_by_cases(call.node)) else {
        let Some(whole) = tc.spine(end) else {
        let stuck = tc.is_stuck(end) && tc.is_taken_apart(end);
        let stuck = tc.m.force(on).stuck();
        let stuck = waits && !self.is_eliminated(it);
        let waits = outcome == Outcome::Waits;
        let waits = |it| if it { Outcome::Waits } else { Outcome::Fired };
        match self.of {
        match self.of {
        match shown.or(beneath.filter(|_| how.round)) {
        may.then_some(())?;
        None
        None
        over: vec![(Val::NONE, 0, 0)],
        self.clause = all.find_map(|k| Some((k, self.by_a_clause(tc, (k, self.end?), how)?)));
        self.end = self.way.end.filter(|_| next.is_none());
        self.fired = outcome == Outcome::Fired || since > 0;
        self.goes_on(tc, from, last.over);
        self.marks[it.over] != (false, 0)
        self.marks[it.over].0
        self.read += 1;
        Shown {
        shown.reverse();
        Some((node, over))
        Some((tc.m.is_eliminated(end), others))
        std::iter::from_fn(move || {
        stuck
        tc.is_stuck(alone) && frames(tc, alone).map(|n| n + it.frames) == frames(tc, end)
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc.m.meter.probe();
        while frame != head {
        while let (frame, outer, 1..) = self.way.over[over]
        while let Some((node, under)) = self.next(tc, from, over) {
        while self.end.is_none() && !waits {
        while self.end.is_none() {
        while self.end.is_none() {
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
        }
        }
        }
        }
        }
        } else if !stuck && (taken_apart || how.held && tc.is_by_cases(last.node)) {
        } else if stuck && taken_apart {
        } else if stuck && tc.is_by_cases(last.node) && tc.is_taken_apart(end) {
        } else {
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    /// a call that waits under an eliminator was opened
    /// A frame other than an application stands over it.
    /// Beneath the frames over the link, the end takes apart what begins as a stuck argument of the link does: the same head, under
    /// By the marks of a call: no eliminator stands over it, and no more frames other than applications than over the first link.
    /// calls that are charged besides those read: they lie beyond the link at which the reading stops
    /// Eliminators are compared by their cases, projections by their labels, the others by kind alone.
    /// for each entry of `way.over`, of that frame and those outside it: whether one is an eliminator, and how many are not applications
    /// frames of the same kinds and labels. An argument is computed for this only if it may name that head.
    /// how many calls of the way have been read, and the head form once all have
    /// How many of the frames over the link are still the outermost frames of the end, each argument counted.
    /// If the end is stuck on a constant that does not unfold, and that is not the last link's own: the marks of the frames over it.
    /// its index in `way.calls`
    /// last, unless the list names it; with `held`, the first that the list does not name.
    /// Link `k` is by cases, its body has put an eliminator on one of its arguments, and that argument is stuck.
    /// link. Something has fired between two such calls if a link lies between them, if the later has fewer eliminations over it, or if
    /// Reads up to the first link. The computed reading builds a way of its own, since it may go on from what a call came to by itself.
    /// Reads up to the next link, or to the end.
    /// the call only stands for the end, as an abbreviation does
    /// The computed reading of `whole`. It stops at the first link that is stuck by itself under an elimination, or whose own match
    /// the definitions that are reported as opened
    /// the earlier is by cases.
    /// The frames from entry `inner` of `way.over` outward, short of entry `outer`.
    /// the index in `way.over` of the innermost frame over it, and the number of frames over it, each argument counted
    /// the length of [`Course::told`] when it was met
    /// The link is stuck by itself, and the end has as many frames as its head form and those over the link together.
    /// The link since which nothing has fired, and the calls from there on that may be shown; a constant at the end counts as one more
    /// the link that is opened by a clause, and what it reads as
    /// The next call, and the innermost frame over it; none at the end. `from` and `over` are for [`Tc::down`], on a way of its own.
    /// The plain reading, or with `held` the one that opens only what fires. Of the calls since the last one that fired, it shows the
    /// the value, if `way` is the one that the matcher keeps for it
    /// Unfolds the last link, and reads on.
    /// waits and which the list does not name. The others are opened, by a clause where the reading allows it.
    /// What [`Course::next`] goes on from. The matcher's way needs nothing.
    /// What is shown where the reading has stopped.
    /// What link `k` reads as by a clause of its function, if the end of the whole value still holds a match of that.
    /// What the last link has come to.
    a == b
    AFunction,
    at: usize,
    clause: Option<(usize, Val)>,
    def: DefId,
    end: Option<Val>,
    Fired,
    fired: bool,
    fn between(&self, mut inner: usize, outer: usize) -> impl Iterator<Item = Val> {
    fn by_a_clause(&self, tc: &mut Tc, (k, end): (usize, Val), how: Reading) -> Option<Val> {
    fn candidates(&self, tc: &mut Tc, constant: Option<(bool, u32)>) -> (usize, Vec<usize>) {
    fn ends_on_an_argument(&self, tc: &mut Tc, last: Link, end: Val) -> bool {
    fn goes_on(&mut self, tc: &mut Tc, mut from: (Val, Val), mut over: usize) {
    fn is_eliminated(&self, it: Link) -> bool {
    fn is_stuck_alone(&self, tc: &mut Tc, it: Link, end: Val) -> bool {
    fn is_taken_apart(&self, it: Link) -> bool {
    fn may_be_shown(&self, (eliminated, others): (bool, u32)) -> bool {
    fn next(&mut self, tc: &mut Tc, from: (Val, Val), over: usize) -> Option<(Val, usize)> {
    fn opens(&mut self, tc: &mut Tc) {
    fn outcome(&self, tc: &mut Tc, how: Reading) -> Outcome {
    fn over_a_constant(&self, tc: &mut Tc, end: Val) -> Option<(bool, u32)> {
    fn standing(&self, tc: &mut Tc, link: Link, end: Val) -> usize {
    fn unfolded(&mut self, tc: &mut Tc, node: Val, made: Made) -> (Val, Val) {
    fn waits_on_an_argument(&mut self, tc: &mut Tc, k: usize, how: Reading) -> bool {
    frames: usize,
    further: u64,
    hides: bool,
    let [a, b] = [a, b].map(|it| tc.m.open(tc.m.part(it, 1)));
    links: Vec<Link>,
    made: Made,
    marks: Vec<(bool, u32)>,
    node: Val,
    of: Option<Val>,
    over: usize,
    passed: Vec<Passed>,
    pub fn computed(&mut self, tc: &mut Tc, whole: Val, how: Reading) -> Stop {
    pub fn from(tc: &mut Tc, v: Val, how: Reading) -> Course {
    pub fn plain(&mut self, tc: &mut Tc, how: Reading) -> Stop {
    pub fn shown(mut self, tc: &mut Tc, how: Reading, at: Stop) -> Shown {
    Rc::new(Way {
    read: usize,
    StandsFor,
    told: usize,
    told: Vec<DefId>,
    Waits,
    way: Rc<Way>,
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
    })
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The calls through which a value computes (its way), and the one at which a reading stops and which it shows.
/// A call of the way at which a reading may stop: any but a step of compiled code, or the holder of a sealed constant's body.
/// The index of the link at which a reading stops, and whether it waits. `None`: it goes to the end, or on from [`Course::clause`].
/// The way of a value, as far as a reading has followed it.
/// What the way has come to, in the plain reading.
enum Outcome {
fn no_way() -> Rc<Way> {
fn same_cases(tc: &mut Tc, a: Val, b: Val) -> bool {
impl Course {
pub(super) struct Course {
pub(super) type Stop = Option<(usize, bool)>;
struct Link {
use antt_values::{DefId, Kind, Levels, Tag, Val, View};
use crate::matcher::{Frame, Way};
use crate::Tc;
use std::mem::discriminant;
use std::rc::Rc;
use super::{Made, Passed, Reading, Shown};
}
}
}
}
}
}
