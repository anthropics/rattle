





















                    _ => todo.extend(terms.children(t)),
                    break;
                    break;
                    break;
                    line = walked.body;
                    Node::Coe(_) | Node::TCoe(..) | Node::HCom(..) => return true,
                    Node::Let(..) | Node::The(..) => return true,
                    parts = grouped(&group, |k| k);
                    return Ok(Ok(walked));
                    self.gives_up();
                    self.round.waited_on.insert(place);
                && let Some(all) = all.take().or_else(|| walked.choice(tc, over.line))
                (again.apart, self.left.1) = (true, fits);
                (again.plain, self.left.1) = (true, had);
                _ => tc.check(cx, t, ty).is_ok(),
                add_new(&mut self.told.left_alone, [it.equation]);
                add_new(&mut self.told.left_alone_with, it.by.used.iter().copied());
                again.frozen.clear();
                all = walked.unnumber(tc, over.line);
                break;
                break;
                if again.frozen.is_empty() {
                if parts.len() == 1 {
                if self.round.waited_on.contains(&it.put) {
                if stops {
                if walked.is_typed(tc, over.line) {
                it.put = place;
                kids,
                kids: Vec::new(),
                let began = tc.steps();
                let moves = self.sorted_out(tc, over, &walked, all);
                let mut parts = grouped(&group, depth);
                let over = Over { began, ..over };
                let Some(first) = self.walk(tc, over, &Again::default())? else {
                let Some(moves) = moves.filter(|_| tc.steps() <= self.give_up_at) else {
                match terms.node(t) {
                now,
                now: it.put,
                parts.sort_by_key(|it| depth(it[0]));
                places,
                places: (k, k),
                return self.typed(tc, over, first, fits);
                return Some(true);
                self.left.1 = fits;
                self.told.left_alone.truncate(alone);
                self.told.left_alone.truncate(alone);
                stops = !self.leaves_alone(&walked, moves, &mut again);
                stops = true;
                tc.m.meter.tick(1);
                text: it.put,
                text: t,
                todo.extend(parts.into_iter().rev());
                Val::NONE => tc.sort(cx, t).is_ok(),
                }
                }
                }
                }
                }
                }
                };
                };
            (false, _) => self.over(m, it.text, &kids),
            (tc.m).rewrite(t, &mut |m, t, under| stays(m, t, under).then_some(t))
            (tc.steps() <= give_up_at).then_some(())?;
            (true, false) => self.at_start[first],
            (true, true) => it.text,
            // (a place that is used again under more binders still has its number)
            // (a wider reading tries it again, so that no other equation is tried in its place)
            // A walk that only reads the goal in another way has the fits of the one before, so that sharing changes no verdict.
            a_function: false,
            alike.push((equation, tc.unnamed(there)));
            all.parts.push(Above {
            at_start: Vec::new(),
            by,
            changed: Vec::new(),
            choice.at_start.push(at.inferring(tc, t));
            had = self.left.1;
            if !again.plain && walked.states_a_type(tc) {
            if !choice.takes(tc, on, (&group, ways))? && n > 1 {
            if !over.is_overtaken(tc) {
            if let Node::Both(place, _) = tc.m.node(it.put) {
            if over.is_overtaken(tc) {
            if self.is_typed(tc, line) {
            if self.rounds.depth == 0 {
            if terms.loose(t) > 0 && seen.insert(t) {
            kernel: Part::Kernel(over.line, line, Val::NONE),
            left.inspect(|&&k| self.set(k, false));
            left.inspect(|&&k| self.set(k, true));
            let (n, new) = (group.len(), group.len() < all.len());
            let now = self.over(m, t, &kids);
            let Some(next) = self.walk(tc, over, &again)? else {
            let stays = |m: &Machine, t, under| !may_name(m, t, cx.depth - line.depth + under);
            let t = (self.kept.written).of(tc, at.cx, (at.v, at.ty), How::Letter);
            let t = contracted(tc, cx, t);
            let there = tc.m.shift(t, deepest - at.cx.depth);
            let ways = [new, new && (3..=FEW).contains(&n)];
            match ty {
            moves: vec![true; n],
            new |= again.frozen.insert(it.way);
            parts: Vec::new(),
            return false;
            return false;
            return known;
            return Ok(Ok(first));
            return Some(choice.moves);
            return Some(vec![false]);
            return true;
            return;
            self.body = unnumbered(tc.m, (self.body, 0), &mut Map::default());
            self.changed.push(k);
            self.parts.len() - 1
            self.parts.push(Above {
            self.rounds.may_differ(Some(it.equation));
            walked = next;
            whole: 0,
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
            } else if (again.apart || walked.round.places == walked.fired.len() as u64)
            } else if again.apart || self.is_too_long(tc, walked.body) {
            } else {
            });
            });
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (group, [whole, less]): (&[usize], [bool; 2]),
        (line, give_up_at): (Cx, u64),
        (may_name(m, t, under) && !matches!(m.node(t), Node::Blank(_))).then_some(())?;
        (self.parts[at].now, self.parts[at].kids) = (now, kids);
        _ => {}
        _ if !may_name(m, t, under) => return t,
        all
        all.resize_with(all.len().max(at + 1), Vec::new);
        all.whole = all.lay(tc.m, (self.body, 0), &mut laid)?;
        all[at].push(k);
        at
        false
        fits: u32,
        for &Fired { equation, at, .. } in fired {
        for (it, _) in walked.fired.iter().zip(moves).filter(|it| !it.1) {
        for (k, it) in self.fired.iter_mut().enumerate() {
        for left in whole.then_some(None).into_iter().chain(less) {
        group.iter().for_each(|&k| self.set(k, false));
        group.iter().for_each(|&k| self.set(k, true));
        if !all.all(fits) {
        if !round.waited_on.any(record) || round.waited_on.any(alone) {
        if choice.takes(tc, on, (&all, [false, true]))? || all.len() <= 2 {
        if fired.len() == 1 {
        if first.is_typed(tc, over.line) {
        if let Some(&known) = laid.get(&it) {
        if self.changed.get(from).is_none_or(|&k| k > last) {
        if self.round.places != self.fired.len() as u64 {
        if std::mem::replace(&mut self.moves[k], moves) != moves {
        if tc.sort(line, self.body).is_ok() {
        is
        is
        it @ (t, under): (Tm, u32),
        kids.iter().flatten().for_each(|&k| self.write(m, k));
        laid.extend(self.fired.iter().map(at).zip((0..n).map(Some)));
        laid.insert(it, at);
        laid: &mut Map<(Tm, u32), Option<usize>>,
        let (alone, mut had, mut stops) = (self.told.left_alone.len(), fits, false);
        let (fired, on) = (&walked.fired, (over.line, self.give_up_at));
        let (first, last) = self.parts[at].places;
        let (mut line, mut walked, mut again) = (first.body, first, Again::default());
        let (n, mut laid) = (self.fired.len(), Map::default());
        let (round, m) = (&self.round, &*tc.m);
        let (terms, mut todo) = (tc.m.terms, vec![self.body]);
        let all = (self.fired.iter().any(numbered)).then(|| self.choice(tc, line))?;
        let all = Vec::from_iter(0..fired.len());
        let alone = |t: &Tm| record(t) && round.shared.iter().all(|it| it.1 != *t);
        let at = *known.entry(key(k)).or_insert(all.len());
        let at = places.map(|places| {
        let at = |it: &Fired| (it.put, it.at.cx.depth - line.depth);
        let body = contracted(tc, line, self.body);
        let by = once(first.fired.iter().map(|it| it.equation));
        let contracted = |tc: &mut Tc, cx: Cx, t| {
        let deepest = all.iter().map(|&k| depth(k)).max().unwrap_or(0);
        let depth = |k: usize| fired[k].at.cx.depth;
        let fits = |&(cx, t, ty): &(Cx, Tm, Val)| {
        let from = self.changed.partition_point(|&k| k < first);
        let is = self.give_up_at < u64::MAX && tc.steps().saturating_add(steps) > self.give_up_at;
        let is = tc.sort(line, body).is_ok();
        let it = &self.parts[at];
        let kids = m.terms.kids(t);
        let kids = std::mem::take(&mut self.parts[at].kids);
        let kids = Vec::from_iter(kids.map(|it| self.lay(m, (it.0, under + it.1), laid)));
        let kids = Vec::from_iter(m.terms.children(text).iter().zip(kids).map(now));
        let less = group.iter().map(Some).filter(|_| less);
        let mut alike = Vec::new();
        let mut all = (round.shared.iter()).filter(|it| seen.insert((it.1, it.0.depth)));
        let mut all = Choice {
        let mut all = first.unnumber(tc, over.line);
        let mut new = false;
        let mut seen = Set::default();
        let mut seen = Set::from_iter(self.fired.iter().map(|it| it.put));
        let mut todo = grouped(&all, |k| alike[k]);
        let now = match (kids.is_empty(), self.moves[first]) {
        let now = |(&t, kid): (_, &Option<usize>)| kid.map_or(t, |k| self.parts[k].now);
        let numbered = |it: &Fired| matches!(tc.m.node(it.put), Node::Both(..));
        let places = kids.iter().flatten().map(|&k| self.parts[k].places);
        let places = places.reduce(|a, b| (a.0.min(b.0), a.1.max(b.1)));
        let record = |&t: &Tm| matches!(m.node(t), Node::Rec(..));
        let refused = Refused {
        let steps = self.kept.written.size(tc, line).saturating_mul(FOR_A_NODE);
        loop {
        m.deeper();
        m.deeper();
        m.out().remake(text, &kids)
        m: &mut Machine,
        mut choice: Choice,
        mut first: Walked,
        new
        Node::Both(place, _) => return place,
        Node::Var(_) | Node::Blank(_) => return t,
        Ok(Err((refused, stops)))
        over: Over,
        over: Over,
        return known;
        self.body = all.parts[all.whole].now;
        self.body = if is { body } else { self.body };
        self.changed.clear();
        self.changed.sort_unstable();
        self.cut_at_the_count |= is;
        self.cut_at_the_count |= self.gave_up;
        self.write(tc.m, self.whole);
        Some(all)
        Some(choice.moves)
        Some(false)
        tc.m.meter.probe();
        tc.refused_a_line |= self.rounds.depth == 0;
        tc.sort(line, self.parts[self.whole].now).is_ok()
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        todo.reverse();
        walked: &Walked,
        while let Some(group) = todo.pop() {
        while let Some(t) = todo.pop() {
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
        });
        };
        };
        };
        };
        };
    ) -> Option<bool> {
    ) -> Option<usize> {
    ) -> Option<Vec<bool>> {
    ) -> Res<Result<Walked, (Refused, bool)>> {
    /// `Err`: no place can be rewritten, or the work was given up; with whether the rounds end at that. `fits`: those that were left
    /// apart, and then with the places at fault left alone (`told.left_alone` has their equations).
    /// as it was written last
    /// before the first walk.
    /// For each place of a walk whose line is refused, whether it is rewritten: all but one, if that will do. Else, since typing mostly
    /// Freezes the places that do not move. Whether one of them is new.
    /// if each of these records stands at another place too, and all that stands twice has the type of its place.
    /// its text, with the parts among its children; a place has none
    /// Lets the group move, `whole` or `less` one place, if the line is then typed, and tells whether. `None`: given up at the count.
    /// of each place: the term for it at the start of the line, and whether it moves
    /// place, and then in parts, by the number of binders around or one by one. `None`: given up at the count.
    /// since the line was written
    /// Takes the numbers out of the line, if there are any, and gives the choice that keeps the places apart.
    /// The choice in which all places move. Their numbers are taken out of the line.
    /// the least and the greatest of their numbers
    /// the places first
    /// The walk, if its line is well typed. Else the goal is walked again: with no type stated in unchanged parts, with shared places
    /// ties a place to one that is written alike, the groups of such places are tried beside what is taken already: whole, less one
    /// Whether a part that has not changed states a type, which the round may have moved.
    /// Whether a walk with the places apart would pass `give_up_at`.
    /// Whether the line is a type. A written record that is projected tells no type, so such a line is taken with its redexes contracted,
    /// Whether the line is typed at this choice.
    all
    at_start: Vec<Tm>,
    changed: Vec<usize>,
    done.insert(it, new);
    fn choice(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
    fn is_too_long(&mut self, tc: &mut Tc, line: Tm) -> bool {
    fn is_typed(&mut self, tc: &mut Tc, line: Cx) -> bool {
    fn is_typed(&mut self, tc: &mut Tc, line: Cx) -> bool {
    fn lay(
    fn leaves_alone(&mut self, walked: &Walked, moves: Vec<bool>, again: &mut Again) -> bool {
    fn over(&self, m: &mut Machine, text: Tm, kids: &[Option<usize>]) -> Tm {
    fn set(&mut self, k: usize, moves: bool) {
    fn sorted_out(
    fn states_a_type(&self, tc: &mut Tc) -> bool {
    fn takes(
    fn unnumber(&mut self, tc: &mut Tc, line: Cx) -> Option<Choice> {
    fn write(&mut self, m: &mut Machine, at: usize) {
    for &k in places {
    if let Some(&known) = done.get(&it) {
    kids: Vec<Option<usize>>,
    let (mut all, mut known) = (Vec::<Vec<usize>>::new(), Map::default());
    let it = tc.mk(Node::ExtApp(proof, &[dimension]));
    let kids = m.terms.kids(t);
    let kids = Vec::from_iter(kids.map(|it| unnumbered(m, (it.0, under + it.1), done)));
    let new = m.out().remake(t, &kids);
    let number = number.map(|k| tc.m.nat_node(k as u64));
    m.deeper();
    match m.node(t) {
    moves: Vec<bool>,
    new
    now: Tm,
    number.map_or(it, |k| tc.mk(Node::Both(it, k)))
    parts: Vec<Above>,
    places: (usize, usize),
    pub(super) fn typed(
    text: Tm,
    whole: usize,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The check of a round's line, and the places that are left alone if it fails.
/// A part of a line that holds places.
/// Of a group of so many places at most, each is left out in turn.
/// The part of a line without the numbers of places. No redex is contracted.
/// The path `proof` at the round's dimension. A number that goes with it tells the place from all others.
/// The places in groups, by a key of each, in the order met.
/// The steps that it may take to walk a line with its places apart, for each node of its tree.
/// Which places of a line move. To change the choice writes anew only what lies above the places that change.
const FEW: usize = 8;
const FOR_A_NODE: u64 = 8;
fn grouped<K: Eq + std::hash::Hash>(places: &[usize], key: impl Fn(usize) -> K) -> Vec<Vec<usize>> {
fn unnumbered(m: &mut Machine, it @ (t, under): (Tm, u32), done: &mut Map<(Tm, u32), Tm>) -> Tm {
impl Choice {
impl Rules {
impl Walked {
pub(super) fn put(tc: &mut Tc, proof: Tm, dimension: Tm, number: Option<usize>) -> Tm {
struct Above {
struct Choice {
use antt_values::{Cx, Machine, Map, Node, Set, Tm, Val};
use crate::no::{Part, Res};
use crate::rules::Rules;
use crate::tc::Tc;
use crate::written::How;
use super::places::{Again, Over, Walked};
use super::rounds::{Fired, Refused, may_name};
use super::{add_new, once};
}
}
}
}
}
}
}
}
