// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a call of a key fits a term: at its top as the term is written, and below that up to terms that are alike.

use super::keys::Lemma;
use super::read::quoted;
use super::terms::{Brought, Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::{Search, Stop, Try};
use crate::int::Int;
use crate::omega::kit::K;
use crate::tc::within;
use antt_values::{Level, Levels, Map, Name, Ren, Set, Tag, Tm, Val, View};

/// The most ways that are sought for one part of a key at one term.
pub const WAYS: usize = 16;
/// The most parts that are fitted by their writings along one way.
const SPELLED: usize = 64;
/// How many parts with several ways are gone into, one under the other.
const DEEP: u32 = 400;
/// The count of comparisons in a search.
const MATCHES: u64 = 12_000_000;
/// A part of a key from this height on may be shared, so it is compared with a class once.
const TALL: u32 = 6;

/// How far a call that has computed to a term is unfolded.
const UNFOLDINGS: usize = 8;

/// The steps in which a call's arguments, or a function at a new variable, are read.
const A_READING: u64 = 30_000;

/// For one call at one term: how many choices among alike terms are gone into.
const BRANCHES: u32 = 128;

/// A head, whatever its levels.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Symbol {
    Head(Head),
    Match(Tm),
    /// it fits itself alone
    Itself(N),
    /// under which all numerals are filed
    Numeral,
}

/// The head under all applications, and how many these are.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Top(pub Symbol, pub u32);

#[derive(Default)]
pub struct Kept {
    tops: Vec<Option<Top>>,
    /// a part could not be evaluated
    pub short: bool,
    /// a part that need not fit did not
    pub loose: bool,
    written: Map<Val, Option<N>>,
    /// the types that were asked whether they have one proof
    asked: Set<Val>,
    /// the answers of `ways_for`, by part and class, with the count of changes at which they hold
    ways: (u64, Map<(N, N), Vec<N>>),
}

/// For each argument of the lemma, the term that stands for it.
pub type Way = Vec<Option<N>>;

/// What a late key lets pass.
#[derive(Clone, Copy, Default)]
pub struct Lets {
    /// a variable that occurs twice, at two numbers that are equal at the values
    pub twice: bool,
    /// a variable that an earlier call of the key has told, at any number
    pub told: bool,
    /// a number with no variable, at one that is equal to it at the values
    pub closed: bool,
    /// a variable that occurs twice, at two numbers whose equation follows, if the key is tried ahead of its stage
    pub follows: bool,
}

#[derive(Clone, Copy)]
enum Task {
    /// against the term as it is written
    At(N, N),
    /// against any term that is alike
    Below(N, N),
    /// a type, or an argument that a type or a look-up tells, which need not fit
    Type(N, N),
}

#[derive(Default)]
struct Fitting<'l> {
    /// the level of the first hole, and the lemma whose arguments the holes are
    first: u32,
    lemma: Option<&'l Lemma>,
    lets: Lets,
    way: Way,
    /// parts that are compared once the holes are filled, by evaluating them
    later: Vec<(N, N)>,
    done: (Set<(N, N)>, Vec<(N, N)>),
    /// parts whose writings have been gone into, lest one hold the part again
    spelled: (Set<N>, Vec<N>),
    found: Vec<Way>,
    most: usize,
    branches: u32,
    /// how many parts with several ways stand around
    deep: u32,
}

impl Search<'_, '_, '_> {
    pub fn top(&mut self, n: N) -> Top {
        let (mut way, mut at) = (Vec::new(), n);
        let mut top = loop {
            let known = self.of_matching.tops.get(at.0 as usize).copied().flatten();
            match known {
                Some(it) => break it,
                None if self.head(at) == Head::App => way.push(at),
                None => {
                    let it = Top(self.symbol(at), 0);
                    break self.noted(at, it);
                }
            }
            at = self.kid(at, 0);
        };
        for at in way.into_iter().rev() {
            top = self.noted(at, Top(top.0, top.1 + 1));
        }
        top
    }

    fn noted(&mut self, n: N, top: Top) -> Top {
        let all = &mut self.of_matching.tops;
        if all.len() <= n.0 as usize {
            all.resize(n.0 as usize + 1, None);
        }
        *all[n.0 as usize].insert(top)
    }

    fn symbol(&mut self, n: N) -> Symbol {
        Symbol::Head(match self.head(n) {
            Head::Hole(_) => Head::Hole(0),
            Head::Const(d, _) | Head::Op(d) => Head::Op(d),
            Head::Data(d, sort, _) => Head::Data(d, sort, Levels::NONE),
            Head::Record(r, _) => Head::Record(r, Levels::NONE),
            Head::Type(_) => Head::Type(Level(0)),
            Head::Elim(_) => match self.head(self.kid(n, 1)) {
                Head::Code(_, text) => return Symbol::Match(self.levelless(text)),
                _ => return Symbol::Itself(self.kid(n, 1)),
            },
            Head::Code(Code::Pi, _) => Head::Code(Code::Pi, Tm(0)),
            Head::Code(kind, text) => Head::Code(kind, self.levelless(text)),
            Head::Unknown(text) => Head::Unknown(self.levelless(text)),
            Head::Num(_) | Head::Lit(_) | Head::Unread(_) | Head::Untold => {
                return Symbol::Itself(n);
            }
            head => head,
        })
    }

    /// Its *writings*: the calls that have computed to the term, as they are written.
    pub fn writings(&mut self, n: N) -> Vec<N> {
        self.writings_by(n, None)
    }

    /// The writings whose definitions are among `names`.
    pub fn writings_by(&mut self, n: N, names: Option<&Set<u32>>) -> Vec<N> {
        let Some(calls) = self.terms.calls.get(&n).cloned() else {
            return Vec::new();
        };
        let brought = Brought {
            chain: self.node(n).chain,
            ..Brought::default()
        };
        let (mut all, outer) = (
            Vec::new(),
            std::mem::replace(&mut self.terms.brought, brought),
        );
        for call in self.on_the_way(&calls) {
            if names.is_some_and(|it| !it.contains(&self.tc.m.aux(call))) {
                continue;
            }
            let known = self.of_matching.written.get(&call).copied();
            let it = known
                .unwrap_or_else(|| within(self, |s| s.tc, A_READING, |s| s.call_as_written(call)));
            self.of_matching
                .written
                .insert(call, it.or_broken(&self.broken));
            all.extend(it.filter(|it| !all.contains(it)));
        }
        self.terms.brought = outer;
        all
    }

    /// The calls, and those to which they unfold.
    pub fn on_the_way(&mut self, from: &[Val]) -> Vec<Val> {
        let mut all = Vec::new();
        for &(mut call) in from {
            for _ in 0..UNFOLDINGS {
                all.push(call);
                let next = self.tc.m.step(call);
                call = self.tc.fold(next);
                // (and on through a field that is taken of an instance)
                while let (Tag::Flex, View::App(on, _) | View::Proj(on, _)) =
                    (call.tag(), self.view(call))
                    && let head = self.force(on)
                    && !head.neutral()
                {
                    let next = self.tc.m.replay(call, head);
                    call = self.tc.fold(next);
                }
                if call.tag() != Tag::Call || self.tc.m.is_operation(call) {
                    break;
                }
            }
        }
        all
    }

    fn is_a_written_type(&self, n: N) -> bool {
        matches!(self.head(n), Head::Code(Code::Pi | Code::RecTy, _))
    }

    /// A part of a key and its writings: those of a written type at once, since its name may show what the type has dropped, and
    /// the others under `Means::wide`.
    pub fn forms_of_a_part(&mut self, p: N) -> Vec<N> {
        let more = match self.how.means.wide || self.is_a_written_type(p) {
            true => self.writings(p),
            false => Vec::new(),
        };
        Vec::from_iter([p].into_iter().chain(more))
    }

    /// The ways, no more than `most`, in which the call fits the term as it is written, each an extension of `from`.
    pub fn fits(
        &mut self,
        lemma: &Lemma,
        (call, term): (N, N),
        from: Way,
        (lets, most): (Lets, usize),
    ) -> Try<Vec<Way>> {
        let (first, lemma, way) = (lemma.first, Some(lemma), from);
        let mut it = Fitting {
            first,
            lemma,
            lets,
            way,
            most,
            ..Default::default()
        };
        self.fit(&mut it, vec![Task::At(call, term)])?;
        Ok(it.found)
    }

    /// The terms, the earliest first and no two alike, that stand for the hole where the call fits a term in sight.
    pub fn terms_for(&mut self, call: N, hole: N, most: usize) -> Try<Vec<N>> {
        let top = self.top(call);
        let terms = self.in_sight_at(top).to_vec();
        self.terms_among(terms, call, hole, most)
    }

    /// The same, where it fits one of these.
    pub fn terms_among(&mut self, terms: Vec<N>, call: N, hole: N, most: usize) -> Try<Vec<N>> {
        let levels = Vec::from_iter(self.holes_in(call).into_iter().map(|it| it.0));
        let (Some(&first), Some(&last), Head::Hole(own)) =
            (levels.iter().min(), levels.iter().max(), self.head(hole))
        else {
            return Ok(Vec::new());
        };
        let mut all = Vec::<N>::new();
        for term in terms {
            let way = vec![None; (last - first) as usize + 1];
            let mut it = Fitting {
                first,
                way,
                most,
                ..Default::default()
            };
            self.fit(&mut it, vec![Task::At(call, term)])?;
            for n in
                (it.found.iter()).filter_map(|way| *way.get(own.wrapping_sub(first) as usize)?)
            {
                if all.len() < most && !all.iter().any(|&had| self.alike(had, n)) {
                    all.push(n);
                }
            }
        }
        Ok(all)
    }

    /// The holes in the term, each once, with its level.
    pub fn holes_in(&mut self, p: N) -> Vec<(u32, N)> {
        let all = self.over_holes(&[p]).into_iter();
        let hole = |n| match self.head(n) {
            Head::Hole(level) => Some((level, n)),
            _ => None,
        };
        all.filter_map(hole).collect()
    }

    fn a_comparison(&mut self, it: &Fitting) -> Try {
        let more = 1 + it.way.len() as u64 / 64;
        let before = self.used.matches / 4;
        self.used.matches += more;
        self.toil(self.used.matches / 4 - before);
        match self.used.matches > self.most(MATCHES) {
            true => Err(Stop::Count(Count::Matches)),
            false => Ok(()),
        }
    }

    /// Goes through the tasks, the last first. Where a part has several ways, each is followed to its end.
    fn fit(&mut self, it: &mut Fitting, mut todo: Vec<Task>) -> Try {
        self.probe();
        while let Some(task) = todo.pop() {
            self.a_comparison(it)?;
            let (p, t) = match task {
                Task::At(p, t) => {
                    if self.fit_the_top(p, t, &mut todo) {
                        continue;
                    }
                    return Ok(());
                }
                Task::Type(p, t) if !self.node(p).holes || self.head(t) == Head::Untold => continue,
                Task::Type(p, t) if !matches!(self.head(p), Head::Hole(_)) => {
                    let tried = (p, N(1 << 31 | self.root_alike(t).0));
                    if !it.done.0.insert(tried) {
                        continue;
                    }
                    it.done.1.push(tried);
                    let way = self.fit_apart(it, |s, part| s.fit(part, vec![Task::Below(p, t)]))?;
                    self.of_matching.loose |= way.is_none();
                    it.way = way.unwrap_or(std::mem::take(&mut it.way));
                    continue;
                }
                Task::Below(p, t) | Task::Type(p, t) => (p, t),
            };
            let wide = self.how.means.wide;
            if let Head::Hole(level) = self.head(p) {
                // (a hole that is not the lemma's, at which two functions are compared, fits itself alone and is captured by nothing)
                match it.way.get_mut(level.wrapping_sub(it.first) as usize) {
                    None if p == t => {}
                    None => return Ok(()),
                    Some(None) if self.node(t).holes => return Ok(()),
                    Some(None) if self.is_another_class(it.lemma, p, t) => {}
                    Some(open @ None) => *open = Some(t),
                    Some(&mut Some(u)) => {
                        let passes = self.alike(u, t) || matches!(task, Task::Type(..));
                        if passes
                            || it.lets.twice && self.of_one_value(u, t)
                            || it.lets.told && self.is_a_number(u) && self.is_a_number(t)
                            || it.lets.follows && self.are_one_number(u, t)?
                            || self.are_one_type(u, t)
                        {
                            continue;
                        }
                        let code = |n| matches!(self.head(n), Head::Code(Code::Lam, _));
                        self.met.wants.wide |= code(u) || code(t);
                        if !(wide && self.is_a_function(t)) {
                            return Ok(());
                        }
                        todo.push(Task::Below(u, t));
                    }
                }
                continue;
            }
            let holes = self.node(p).holes;
            if self.terms.proofs.get(&t) == Some(&t) {
                continue;
            }
            if !holes && (self.alike(p, t) || it.lets.closed && self.of_one_value(p, t)) {
                continue;
            }
            if self.node(p).height >= TALL {
                let both = (p, self.root_alike(t));
                if !it.done.0.insert(both) {
                    continue;
                }
                it.done.1.push(both);
            }
            let mut all = Vec::new();
            let forms = match it.spelled.1.len() == SPELLED || it.spelled.0.contains(&p) {
                true => vec![p],
                false => self.forms_of_a_part(p),
            };
            if forms.len() > 1 {
                it.spelled.0.insert(p);
                it.spelled.1.push(p);
            }
            for q in forms {
                all.extend(self.ways_for(q, t).into_iter().map(|u| (q, u)));
            }
            match all[..] {
                [] if let Some(f) = self.as_a_function(it, p, t) => {
                    todo.push(Task::Below(self.kid(p, 0), f));
                }
                [] if holes && self.may_evaluate(p, t) => it.later.push((p, t)),
                [] => match self.a_late_way(p, t) {
                    Some(more) => todo.extend(more),
                    None => return Ok(()),
                },
                [(q, u)] => todo.push(Task::At(q, u)),
                _ if self.is_filled(it, p) => {
                    // (it binds nothing, so whether it fits does not turn on the rest)
                    if (self.fit_apart(it, |s, part| s.fit_each(part, &[], &all))?).is_none() {
                        return Ok(());
                    }
                }
                _ => return self.fit_each(it, &todo, &all),
            }
        }
        self.a_way_is_found(it)
    }

    /// The first way in which a part fits by itself.
    fn fit_apart(
        &mut self,
        it: &mut Fitting,
        work: impl FnOnce(&mut Self, &mut Fitting) -> Try,
    ) -> Try<Option<Way>> {
        if it.deep == DEEP {
            return Ok(None);
        }
        let mut part = Fitting {
            way: it.way.clone(),
            most: 1,
            spelled: std::mem::take(&mut it.spelled),
            later: Vec::new(),
            done: std::mem::take(&mut it.done),
            found: Vec::new(),
            deep: it.deep + 1,
            ..*it
        };
        self.toil(1 + it.way.len() as u64 / 4);
        let done = part.done.1.len();
        work(self, &mut part)?;
        if part.found.is_empty() {
            for both in part.done.1.drain(done..) {
                part.done.0.remove(&both);
            }
        }
        (it.spelled, it.branches, it.done) = (part.spelled, part.branches, part.done);
        Ok(part.found.pop())
    }

    /// Joins two writings of one type or function.
    fn are_one_type(&mut self, a: N, b: N) -> bool {
        let alike = match (self.head(a), self.head(b)) {
            (Head::Code(c, _), Head::Code(d, _)) => c == d && c != Code::Cases,
            (c @ (Head::Data(..) | Head::Record(..)), d) => c == d,
            _ => false,
        };
        alike && self.is_added(a) && self.is_added(b) && self.join_if_they_convert(a, b)
    }

    /// Whether keys fit more terms than at first.
    pub(super) fn fits_late(&self) -> bool {
        self.how.means.wide || self.instances.stage.0 >= 2
    }

    fn is_a_function(&mut self, n: N) -> bool {
        self.type_head(n).tag() == Tag::Pi
    }

    /// What is left where no term of the class has the part's head.
    fn a_late_way(&mut self, p: N, t: N) -> Option<Vec<Task>> {
        let means = self.how.means;
        if !self.met.wants.one_proof && self.is_added(t) {
            let ty = self.type_head(t);
            let new = ty.tag() == Tag::Obj && self.of_matching.asked.insert(ty);
            self.met.wants.one_proof = new && self.has_one_proof(ty);
        }
