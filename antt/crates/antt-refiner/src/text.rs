





























                        all.push(it.body);
                        left.extend(&tree[it.wheres]);
                    all.extend([ty].into_iter().chain(tree[cons].iter().map(|it| it.ty)));
                    all.extend([ty].into_iter().chain(tree[fields].iter().map(|it| it.ty)));
                    all.push(ty);
                    all.retain(|it| it.2 != inside);
                    contents: Some(e), ..
                    for it in tree[clauses].iter().filter(|_| whole) {
                    let whole = self.mode.ask == Ask::Whole && !self.sketch;
                    params, ty, fields, ..
                    tree[h].is_spine() && !matches!(tree[h], Text::Proj(..) | Text::ProjN(..))
                    true
                    types(params);
                    types(params);
                    work.extend(Some(kid).filter(|&kid| Some(kid) != head))
                    }
                _ => None,
                _ => {}
                continue;
                DeclKind::Data { params, ty, cons } => {
                DeclKind::Function { ty, clauses } => {
                DeclKind::Mutual(members) => left.extend(&tree[members]),
                DeclKind::Open { value, .. } => all.extend((!self.sketch).then_some(value)),
                DeclKind::Record {
                DeclKind::Ruleset(_) => {}
                each[t.ix()] = it;
                let mut it = own(t.ix());
                let unread = || Finding::internal(tree.at(e), "antt did not check this text");
                return Err(CannotInfer::DimensionWhereATermIsRead.at(tree.at(e)));
                return Err(self.no_that_hides(e).unwrap_or_else(unread));
                self.read.set(t, |it| it & !LOST);
                Text::App(h, _) | Text::Section(h, _) => Some(h).filter(|&h| {
                Text::Hole {
                Text::Refused(k) => all.push((tree.at(t), k, t)),
                tree.kids(e, |kid| {
                tree.kids(t, |kid| it |= each[kid.ix()]);
                }
                }
                }
                } => tree.walk(e, |inside| {
                } => {
                }),
                }),
                });
            && to(*it) != *it
            (self.read.named).extend(mention(self.m, node).map(|it| (e, it)));
            *it = to(*it);
            ..Default::default()
            .find(|it| seen[it.0.ix()] && self.read.each[it.0.ix()] & !IN_RESERVE != PASSED);
            .map(TmId::new)
            // (a blank says nothing)
            // (a name at the head is read with what it heads)
            // (and what a name passes is read with the name)
            0
            _ => 0,
            any,
            apart: 0,
            each,
            each,
            each.resize(tree.tms(), 0);
            Err(Finding::internal(tree.at(e), what))
            Err(Finding::new(at, Matter::BySession(k)))
            found = found.or(wanted(t).then_some(t));
            found.is_none() && seen.insert(t)
            if !matches!(tree[e], Text::Global(..) | Text::Derived { .. }) {
            if it & (READ | LOST) != READ && !matches!(tree[e], Text::Blank) {
            if it & AS_A_DIMENSION == 0 && self.built_as_a_dimension(e) {
            if self.find_text(e, |it| it == t).is_some() {
            if std::mem::replace(&mut seen[e.ix()], true) || it & !IN_RESERVE == PASSED {
            let head = match tree[e] {
            let it = self.read.each[e.ix()];
            let mut types = |binders: List<Binder>| all.extend(tree[binders].iter().map(|b| b.ty));
            let what = "the kernel did not check this text";
            match tree[d].kind {
            match tree[t] {
            return Ok(());
            return Ok(());
            self.read.passed = None;
            self.read.set(e, |it| it | READ);
            self.was.push((e, *it));
            Text::Hole { .. } => HOLE,
            Text::Refused(_) => REFUSED,
            Text::Sibling(_) => MEMBER,
            Text::Sibling(d) if d == tree.root() => MEMBER | ITSELF,
            Text::Unfold(..) => UNFOLD,
            tree.parts_first(|t| {
            tree.tms()
            }
            }
            }
            }
            }
            }
            }
            });
            };
        (named.iter().filter(|it| put.contains(&it.1))).for_each(|it| seen[it.0.ix()] = false);
        (self.was.drain(was..).rev()).for_each(|(e, it)| self.each[e.ix()] = it);
        // (a run up to an `open` line admits nothing, and what is derived has no text)
        [self.was.len(), self.named.len()]
        all.map(TmId::new)
        first.map_or(Ok(()), |(at, k, _)| {
        for t in (0..if self.group_holds(REFUSED) {
        for t in Vec::from_iter(was.iter().skip(since).filter(new).map(|it| it.0)) {
        found
        Holds {
        if !matches!(self.m.node(node), Node::Con(c, _) if self.m.may_be_a_literal(c)) {
        if !stands || !matches!(self.mode.ask, Ask::Whole | Ask::Statement) {
        if any & (MEMBER | HOLE) != 0 {
        if let DeclKind::Open { defines: false, .. } = tree[tree.root()].kind {
        if let Some(it) = self.each.get_mut(e.ix())
        if self.read.passed != Some(e) {
        let (mut found, mut seen) = (None, antt_values::Set::default());
        let (tree, mut all) = (self.tree, Vec::new());
        let (tree, mut left) = (self.tree, vec![self.tree.root()]);
        let (tree, mut work) = (self.tree, Vec::new());
        let (was, each) = (&self.read.was, &self.read.each);
        let all = (0..self.each.len()).filter(|&k| self.each[k] & IN_RESERVE != 0);
        let any = (0..tree.tms()).fold(0, |any, k| any | own(k));
        let blocks = tree[tree.blocks].iter().flat_map(|it| &tree[it.params]);
        let each = vec![0; tree.tms()];
        let first = all.into_iter().min();
        let form = |t| matches!(self.tree[t], Text::Unfold(..));
        let lost = (named.iter())
        let lost = self.read.each.iter().position(|it| it & LOST != 0);
        let mut each = Vec::new();
        let mut seen = vec![false; tree.tms()];
        let named = &self.read.named;
        let new = |it: &&(TmId, u8)| it.1 & LOST == 0 && each[it.0.ix()] & LOST != 0;
        let none = self.group_holds(UNFOLD) && texts.is_some_and(none);
        let none = |all: &[TmId]| !all.iter().any(|&t| self.find_text(t, form).is_some());
        let own = |k| match tree[TmId::new(k)] {
        let put = Set::from_iter(self.items.writer.mentions[..self.items.mentioned].iter());
        let reserve = IN_RESERVE * u8::from(matches!(rule, Rule::Reserve));
        let stands = !self.sketch || self.read.by_signatures;
        lost.map_or(Ok(()), |&(e, _)| {
        Reading {
        self.decls.holds.any & !self.decls.holds.apart & what != 0
        self.decls.holds.any & UNFOLD != 0
        self.decls.holds.apart = if none { UNFOLD } else { 0 };
        self.group_holds(HOLE) && self.decls.holds.each[t.ix()] & HOLE != 0
        self.group_holds(MEMBER) && self.decls.holds.each[t.ix()] & MEMBER != 0
        self.mark_read(e);
        self.named.truncate(named);
        self.outermost(&mut work);
        self.read.each.get(e.ix()) == Some(&PASSED)
        self.read.named.truncate(mark[1]);
        self.read.passed = Some(e);
        self.read.set(e, |it| it & LOST | PASSED);
        self.read.set(e, |it| it | ((it & READ) * AS_A_DIMENSION));
        self.read.set(e, |it| it | LOST);
        self.read.set(e, |it| it | PASSED | reserve);
        self.tree.walk(t, |t| {
        while let Some(d) = left.pop() {
        while let Some(e) = work.pop() {
        work.extend(blocks.map(|b| b.ty));
        work.extend(lost.filter(|_| !self.sketch).map(TmId::new));
        {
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
        } else {
        })
        })
        })
        });
        };
    #[inline]
    #[inline]
    /// `elim y [ ]` as a whole body, which the match compiler reads (matches 4.8)
    /// a `use` line that passes on what another passes lists that one's terms (s4 §4.12)
    /// a variable or literal at which a printed blank stands (s4 §4.7)
    /// Also while its statement is read.
    /// in the lists of a `first_of`, it cannot be read without a call that gave no term (s4 §4.13)
    /// it has gone to the kernel, and was then withdrawn with a try (s4 §4.13)
    /// it stands on a face that cannot hold (s4 §4.1)
    /// it was passed over, and nothing has been read since
    /// Not seen: a term that is dropped after its check, if it names variables alone, or what stands elsewhere too.
    /// of the whole tree
    /// Of what is admitted, each term has been read, or stands in text that a rule passes over; and what a term names, the kernel has seen.
    /// Passes over the term, though parts of it have been read. What was lost in it since the mark goes with it.
    /// Text that the scope pass refused refuses the group, read or not, but in a hole.
    /// the bare name of an item in a tactic's list, which the tactic reads (s4 §4.13)
    /// The first term in `t`, as it is written, of which `wanted` holds.
    /// the group has a hole, and stands by its signatures
    /// the item, constructor or universe that a term was read as
    /// the name that an `open` line opens is read, and put where a field of it is used (s4 §4.12)
    /// The rule of this term has ended.
    /// the term of an `or_else` that does not stand, and one that a tactic may leave
    /// The term's head is this node, which the kernel is to see. (What may be written as a literal tells nothing.)
    /// The terms that stand in no other.
    /// what does not count while a statement is read
    /// What has been read since the mark is in no part.
    /// What was to be made of this term has been given up.
    /// While these texts of a statement are read, no form counts but theirs; none: all count again.
    any: u8,
    apart: u8,
    DeadFace,
    each: Vec<u8>,
    each: Vec<u8>,
    fn outermost(&self, all: &mut Vec<TmId>) {
    fn set(&mut self, e: TmId, to: impl Fn(u8) -> u8) {
    Name,
    named: Vec<(TmId, u64)>,
    NeedsACall,
    NoCase,
    OpensAName,
    passed: Option<TmId>,
    PassesOn,
    PrintedBlank,
    pub by_signatures: bool,
    pub fn all_text_is_read(&self) -> Res {
    pub fn back_to(&mut self, [was, named]: [usize; 2]) {
    pub fn find_text(&self, t: TmId, wanted: impl Fn(TmId) -> bool) -> Option<TmId> {
    pub fn forget_read(&mut self, mark: [usize; 2], _: Rule) {
    pub fn group_holds(&self, what: u8) -> bool {
    pub fn group_holds_a_form(&self) -> bool {
    pub fn has_a_hole(&self, t: TmId) -> bool {
    pub fn in_reserve(&self) -> impl Iterator<Item = TmId> {
    pub fn is_only_passed_over(&self, e: TmId) -> bool {
    pub fn mark(&self) -> [usize; 2] {
    pub fn mark_lost(&mut self, e: TmId) {
    pub fn mark_read(&mut self, e: TmId) {
    pub fn mark_read_as(&mut self, e: TmId, node: Tm) {
    pub fn mark_read_as_a_dimension(&mut self, e: TmId) {
    pub fn names_a_member(&self, t: TmId) -> bool {
    pub fn no_text_is_refused(&self) -> Res {
    pub fn of(tree: &Tree) -> Holds {
    pub fn of(tree: &Tree) -> Reading {
    pub fn pass_over(&mut self, e: TmId, rule: Rule) {
    pub fn pass_over_all(&mut self, e: TmId, [since, _]: [usize; 2], _: Rule) {
    pub fn reads_a_statement(&mut self, texts: Option<&[TmId]>) {
    Reserve,
    was: Vec<(TmId, u8)>,
    Withdrawn,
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
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the text holds, by its form alone.
/// For each term, what it holds.
/// For each term, whether its rule has ended or a rule has passed it over; and what each change replaced, for a trial that is dropped.
/// Of one of its readings nothing has come, whatever the others give.
/// The name of a member of the group.
/// The name of the group's first declaration.
/// The rules by which written text is not read.
const AS_A_DIMENSION: u8 = 16;
const IN_RESERVE: u8 = 8;
const LOST: u8 = 4;
const PASSED: u8 = 2;
const READ: u8 = 1;
const REFUSED: u8 = 8;
impl El<'_, '_> {
impl Holds {
impl Reading {
pub const HOLE: u8 = 2;
pub const ITSELF: u8 = 16;
pub const MEMBER: u8 = 1;
pub const UNFOLD: u8 = 4;
pub enum Rule {
pub struct Holds {
pub struct Reading {
use antt_tree::finding::{CannotInfer, Matter};
use antt_tree::made::Ask;
use antt_tree::syntax::{Binder, DeclKind, List, Tm as Text, TmId};
use antt_tree::{Finding, Tree};
use antt_values::hash::Set;
use antt_values::write::mention;
use antt_values::{Node, Tm};
use crate::{El, Res};
}
}
}
}
}
}
