// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Equalities that are looked for: by conversion, and across the parts that keep two terms apart.

use super::proof::P;
use super::says::{Says, St};
use super::search::Goal;
use super::splits::Split;
use super::terms::{Code, Head, N};
use super::told::Count;
use super::told::OrBroken;
use super::trail::{Lists, Now, Number, Once, Stack, kept, undone};
use super::{Search, Stop, Try};
use antt_values::cube::FIELDS;
use antt_values::{Map, Set, Tag, View};
use std::hash::{Hash, Hasher};

/// With how many terms of its shape or head a term is compared.
const OTHERS: usize = 8;
/// How many records and unread values are opened for equations that are wanted.
const PAIRS: u64 = 200;
/// Through how many nested calls two terms are compared.
const CALLS: u32 = 4;
/// So many calls of one class are kept apart by the constructors in their arguments.
const BUILT_OTHERWISE: usize = 16;
/// How many parts of two terms are gone through.
const PARTS: usize = 64;
/// The steps of a conversion, and those that failed conversions may take before none is made at length.
const A_LOOK: u64 = 2_000;
const IN_VAIN: u64 = 1_000_000;
/// The steps of a comparison at new variables and of all these, and how deep they nest.
const AT_VARIABLES: u64 = 30_000;
const ALL_AT_VARIABLES: u64 = 100_000;
const NESTED: u64 = 4;

/// A head, and the class of the function that is applied or of the term that is matched on.
type Function = (Head, Option<N>);

undone! {
    pub struct Sought {
        /// pairs that the goal or a premise wants equal
        pub wanted: Once<(N, N)>,
        elements: Once<N>,
        /// the terms in sight that hold code at any depth, by their outlines
        outlined: Lists<u64, N>,
        /// the calls in sight by their functions as written, and how far the terms in sight have been gone through
        calls: Lists<(Head, N, usize), N>,
        called: Once<(Head, N, usize)>,
        seen_calls: Number,
        /// how many terms were in sight when functions at two arguments were last looked for
        two_at: Number,
        opened: Number,
        shown: Once<N>,
        unread: Stack<N>,
        seen_unread: Number,
        /// the terms in sight with a part that is `compared_whole`, by their functions
        with_code: Lists<Function, N>,
        functions: Once<Function>,
        /// these functions by the classes of their parts, and how far the joins and the terms in sight have been gone through
        beside_code: Lists<N, Function>,
        joins: Number,
        seen: Number,
        /// the `epoch` at which codes were last compared; how far the case had grown when two other means last looked (`has_grown`)
        looked_at: [Number; 3],
        at_variables: Once<(N, N, u64)>,
        asked: Now<Option<Split>>,
        /// how many comparisons at new variables are under way
        comparing: Number,
    }
}

/// What lasts for the search.
#[derive(Default)]
pub struct Kept {
    convert: Map<(N, N, bool), Option<bool>>,
    in_vain: u64,
    /// for each term, its *outline*: a hash of its tree with all code left blank; and whether it holds code
    outlines: Map<N, (u64, bool)>,
    /// functions that were proved equal at new variables
    equal: Map<(N, N), P>,
    spent: u64,
}

/// The pairs of classes that have been gone through, each with whether only gaps keep it apart, and the most there may be.
struct Left {
    met: Map<(N, N), bool>,
    most: usize,
}

/// What keeps two terms apart, and may be closed.
#[derive(Clone, Copy)]
enum Gap {
    Numbers(N, N),
    Functions(N, N),
    /// two proofs of one proposition, with their path; two values whose proofs have types that move
    Proofs(P),
    OverProofs(N, N),
    Unread(N),
    Record(N),
    Flat(N),
}

impl Search<'_, '_, '_> {
    pub fn wants_equal(&mut self, a: N, b: N) -> Try {
        self.sought.wanted.insert((a, b));
        self.face_to_face(a, b)
    }

    /// An element of this type is wanted, and none is at hand.
    pub fn wants_an_element(&mut self, it: St) {
        let ty = self.type_term(it);
        self.sought.elements.insert(ty);
    }

    /// Pairs each such type with the types of the same head that have an element.
    fn types_to_join(&mut self) -> Vec<(N, N)> {
        let mut had = Map::<_, Vec<N>>::default();
        let none = self.sought.elements.all().is_empty();
        for k in (0..self.facts.all.len()).filter(|_| !none) {
            let fact = self.facts.all[k].says;
            if !matches!(self.says(fact), Says::Le(..) | Says::Eq(..) | Says::Data) {
                let ty = self.type_term(fact);
                had.entry(self.function_of(ty)).or_default().push(ty);
            }
        }
        self.toil(self.facts.all.len() as u64);
        let mut pairs = Vec::new();
        for ty in self.sought.elements.all().to_vec() {
            let like = self.function_of(ty).and_then(|it| had.get(&Some(it)));
            let like = like.map_or(&[][..], |it| it);
            pairs.extend(like.iter().map(|&it| (it, ty)));
            self.toil(like.len() as u64 / 4);
        }
        pairs
    }

    /// Opens both: a record shows its fields, and an unread value is read.
    pub fn face_to_face(&mut self, a: N, b: N) -> Try {
        for n in [a, b] {
            if let Some(gap @ (Gap::Unread(_) | Gap::Record(_))) = self.shut(n) {
                match self.sought.opened.0 < self.most(PAIRS) {
                    true => _ = self.show(gap),
                    false => self.cut(Count::Pairs),
                }
            }
        }
        self.follow()
    }

    /// What would show the form of a term that has none.
    fn shut(&mut self, n: N) -> Option<Gap> {
        self.form(n).is_none().then_some(())?;
        let unread = |&it: &N| matches!(self.head(it), Head::Unread(_));
        if let Some(it) = self.class(n).into_iter().find(unread) {
            return Some(Gap::Unread(it));
        }
        let ty = self.type_head(n);
        let public = match self.view(ty) {
            View::Record(r, ..) => crate::fields::private_field(self.tc, r).is_none(),
            View::RecTy(..) => true,
            _ => return self.is_flat(n).then_some(Gap::Flat(n)),
        };
        let fields = self.tc.m.tele(ty, FIELDS);
        let mut plain = || !self.tc.m.named_later(fields).contains(&true);
        let plain = self.ground || self.how.means.proofs || plain();
        self.met.wants.proofs |= public && !plain && !self.call.for_search;
        (public && plain).then_some(Gap::Record(n))
    }

    pub fn show_unread(&mut self, n: N) -> bool {
        self.show(Gap::Unread(n))
    }

    /// Whether anything new was shown.
    fn show(&mut self, it: Gap) -> bool {
        self.sought.opened.0 += 1;
        match it {
            Gap::Unread(n) if self.sought.shown.insert(n) => {
                let read = self.read_on(n);
                self.see(read);
                let path = self.converts(n, read);
                self.join(path);
                true
            }
            Gap::Record(n) => self.sought.shown.insert(n) && self.show_fields(n),
            _ => false,
        }
    }

    pub fn is_code(&self, n: N) -> bool {
        let code = |n| matches!(self.head(n), Head::Code(..) | Head::Unknown(_));
        code(n) || self.form(n).is_some_and(code)
    }

    /// The head of a call, a type or a value, and its parts; an application's are all its arguments.
    fn taken_apart(&self, n: N) -> (Head, Option<N>, Vec<N>) {
        match self.head(n) {
            Head::App => {
                let (f, args) = self.spine(n);
                (Head::App, Some(self.root(f)), args)
            }
            head => (head, None, self.kids(n).to_vec()),
        }
    }

    /// For each part: whether it is code, or an instance that has unfolded.
    fn compared_whole(&mut self, n: N, parts: &[N]) -> Vec<bool> {
        let head = self.node(self.spine(n).0).val;
        let record = |s: &Self, it| matches!(s.form(it).map(|it| s.head(it)), Some(Head::Rec(_)));
        let whole = |(k, &it)| {
            self.is_code(it) || k < 64 && record(self, it) && self.tc.in_brackets(head, k)
        };
        parts.iter().enumerate().map(whole).collect()
    }

    /// Whether two terms have one type and convert: within `A_LOOK`, or `at_length` on half the steps that are left, up to `IN_VAIN`.
    pub fn convert(&mut self, a: N, b: N, at_length: bool) -> bool {
        let at_length = at_length && self.of_sought.in_vain < IN_VAIN;
        if let Some(&known) = self.of_sought.convert.get(&(a, b, at_length)) {
            return known.or_broken(&self.broken) == Some(true);
        }
        let (s, t, depth) = (self.type_of(a), self.type_of(b), self.cx.depth as usize);
        let (x, y) = (self.shown(a), self.shown(b));
        let typed = s.some().zip(t.some());
        let look = |tc: &mut crate::Tc| {
            typed.is_some_and(|_| tc.m.conv_ty(depth, s, t) && tc.m.conv(depth, s, x, y))
        };
        let left = self.until.saturating_sub(self.steps()) / 2;
        let (began, left) = (
            self.steps(),
            left.min(IN_VAIN.saturating_sub(self.of_sought.in_vain)),
        );
        let found = (self.tc).a_look(if at_length { left.max(A_LOOK) } else { A_LOOK }, look);
        if found != Some(true) {
            self.of_sought.in_vain += self.steps() - began;
        }
        if found.is_none() {
            self.cut(Count::Comparisons);
        }
        (self.of_sought.convert).insert((a, b, at_length), found);
        found == Some(true)
    }

    pub fn join_if_they_convert(&mut self, a: N, b: N) -> bool {
        self.join_if_so(a, b, false)
    }

    fn join_if_so(&mut self, a: N, b: N, at_length: bool) -> bool {
        let found = self.convert(a, b, at_length);
        if found {
            let path = self.converts(a, b);
            self.join(path);
        }
        found
    }

    /// Compares by conversion the calls, types and values that differ only in code, in unfolded instances or in `Head::Unknown`.
    pub fn compare_codes(&mut self) -> Try<bool> {
        let (mut moved, mut more) = (Vec::new(), false);
        while let Some(&n) = self.equal.seen.get(self.sought.seen.at()) {
            self.sought.seen.0 += 1;
            more |= self.join_a_like_outline(n);
            let (head, f, parts) = self.taken_apart(n);
            let holds = !matches!(self.head(n), Head::Code(Code::Lam | Code::Cases, _))
                && self.compared_whole(n, &parts).contains(&true);
            let applied = |it| self.head(it) == Head::App && self.kid(it, 0) == n;
            let goes_on = self.head(n) == Head::App && self.users_of(n).any(applied);
            if holds && !goes_on {
                let on = matches!(head, Head::Elim(_)).then(|| self.root(parts[0]));
                let it = (head, f.or(on));
                self.sought.with_code.push(it, n);
                self.sought.functions.insert(it);
                for part in parts.into_iter().chain(f) {
                    self.sought.beside_code.push(self.root(part), it);
                }
                moved.push(it);
            }
        }
        let mut stayed = Set::default();
        while let Some(&(gone, root)) = self.equal.joined.get(self.sought.joins.at()) {
            self.sought.joins.0 += 1;
            if stayed.insert(root) {
                moved.extend(self.sought.beside_code.get(&root));
            }
            for it in self.sought.beside_code.get(&gone).to_vec() {
                self.toil(2);
                self.sought.beside_code.push(root, it);
                moved.push(it);
                for n in self.sought.with_code.get(&(it.0, Some(gone))).to_vec() {
                    self.toil(1 + self.sought.with_code.get(&(it.0, Some(root))).len() as u64 / 16);
                    if !self.sought.with_code.get(&(it.0, Some(root))).contains(&n) {
                        self.sought.with_code.push((it.0, Some(root)), n);
                    }
                }
            }
        }
        let epoch = self.epoch();
        if std::mem::replace(&mut self.sought.looked_at[0].0, epoch) != epoch {
            moved = self.sought.functions.all().to_vec();
        }
        self.toil(moved.len() as u64);
        let mut once = Set::default();
        let moved = moved.iter().map(|it| (it.0, it.1.map(|n| self.root(n))));
        let waits =
            |it: &Function| it.0 == Head::App || it.1.is_none_or(|on| self.form(on).is_none());
        let moved = moved.filter(|&it| once.insert(it)).filter(waits);
        let calls = moved.map(|it| self.sought.with_code.get(&it));
        let calls = Vec::from_iter(calls.filter(|it| it.len() > 1).flatten().copied());
        let mut shapes = Map::<_, Vec<N>>::default();
        for n in calls {
            let (head, f, parts) = self.taken_apart(n);
            self.toil(parts.len() as u64);
            let whole = self.compared_whole(n, &parts);
            let rest = (parts.iter().zip(whole)).map(|it| (!it.1).then(|| self.root_alike(*it.0)));
            let others = shapes.entry((head, f, Vec::from_iter(rest))).or_default();
            let twin = |&it: &N| self.same(it, n) && self.congruent(it, n);
            if others.iter().any(twin) {
                continue;
            }
            let most = self
                .most(OTHERS as u64)
                .max(OTHERS as u64)
                .min(others.len() as u64) as usize;
            let (likely, cut) = (others[..most].to_vec(), most < others.len());
            others.push(n);
            if (likely.into_iter()).any(|it| !self.same(it, n) && self.join_codes(it, n)) {
                more = true;
            } else if cut {
                self.cut(Count::Comparisons);
            }
            self.has_steps()?;
        }
        Ok(more)
    }

    fn outline(&mut self, n: N) -> (u64, bool) {
        self.probe();
        if let Head::Code(..) | Head::Unknown(_) | Head::Unread(_) = self.head(n) {
            return (0, true);
        }
        kept!(self.of_sought.outlines, n, {
            let mut h = antt_values::hash::Words::default();
            self.head(n).hash(&mut h);
            self.toil(1);
            let each = Vec::from_iter(self.kids(n).to_vec().into_iter().map(|it| self.outline(it)));
            each.hash(&mut h);
            (h.finish(), each.iter().any(|it| it.1))
        })
    }

    /// A call, a type or a value that differs from one in sight only in code, however deep that lies, is the same if the two convert.
    fn join_a_like_outline(&mut self, n: N) -> bool {
        let whole = match self.head(n) {
            Head::App
            | Head::Data(..)
            | Head::Record(..)
            | Head::Con(_)
            | Head::Rec(_)
            | Head::Proj(_) => self.outline(n),
            _ => return false,
        };
        if !whole.1 || self.type_head(n).tag() == Tag::Pi {
            return false;
        }
        let others = self.sought.outlined.get(&whole.0);
        let (known, others) = (
            others.iter().any(|&it| self.same(it, n)),
            others[..others.len().min(OTHERS)].to_vec(),
        );
        self.toil(others.len() as u64);
        let joined = !known && others.into_iter().any(|it| self.join_if_so(it, n, true));
        if !(known || joined) {
            self.sought.outlined.push(whole.0, n);
        }
        joined
    }

    /// Joins the parts of two terms of one shape that are `compared_whole`, if all convert.
    fn join_codes(&mut self, a: N, b: N) -> bool {
        if let Head::Elim(_) = self.head(a) {
            return self.join_matches(a, b);
        }
        let code = |s: &Self, n| s.form(n).unwrap_or(n);
        let parts = self.taken_apart(a).2;
        let whole = self.compared_whole(a, &parts);
        let pairs = (parts.into_iter().zip(self.taken_apart(b).2)).zip(whole);
        let pairs = pairs.filter(|&((x, y), whole)| whole && !self.same(x, y));
        let pairs = Vec::from_iter(pairs.map(|((x, y), _)| (code(self, x), code(self, y))));
        let all = !pairs.is_empty() && pairs.iter().all(|&(x, y)| self.convert(x, y, true));
        all && pairs.into_iter().all(|(x, y)| self.join_if_so(x, y, true))
    }

    /// Cases have no type of their own, so the matches are compared, at one subject.
    fn join_matches(&mut self, a: N, b: N) -> bool {
        let (x, y) = (self.kid(a, 0), self.kid(b, 0));
        if x == y {
            return self.join_if_so(a, b, true);
        } else if !self.same(x, y) || self.is_leaned_on(a, 0) {
            return false;
        }
        let (v, ty) = (self.with_parts(a, &[(0, y)]), self.type_of(a));
        let moved = self.read_from(&[a, y], v, ty);
        self.add(moved);
        self.join_if_so(moved, b, true)
    }

    /// The split that would let two terms be joined.
    pub fn a_join_asks(&mut self) -> Option<Split> {
        (*self.sought.asked.get()).filter(|&it| match it {
            Split::Term(n) => self.form(n).is_none(),
            Split::Equal(a, b) => !self.same(a, b) && self.value(a) == self.value(b),
            _ => true,
        })
    }

    /// Whether only gaps keep two terms apart; `found` gets them.
    fn gaps(&mut self, (a, b): (N, N), calls: u32, left: &mut Left, found: &mut Vec<Gap>) -> bool {
        self.probe();
        self.toil(1);
        if self.alike(a, b) {
            return true;
        }
        let classes = (self.root(a), self.root(b));
        if let Some(&known) = left.met.get(&classes) {
            return known;
        } else if left.met.len() >= left.most {
            return false;
        }
        left.met.insert(classes, false);
