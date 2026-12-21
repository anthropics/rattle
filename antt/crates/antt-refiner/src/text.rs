// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the text holds, by its form alone.

use crate::{El, Res};
use antt_tree::finding::{CannotInfer, Matter};
use antt_tree::made::Ask;
use antt_tree::syntax::{Binder, DeclKind, List, Tm as Text, TmId};
use antt_tree::{Finding, Tree};
use antt_values::hash::Set;
use antt_values::write::mention;
use antt_values::{Node, Tm};

/// The name of a member of the group.
pub const MEMBER: u8 = 1;
pub const HOLE: u8 = 2;
pub const UNFOLD: u8 = 4;
const REFUSED: u8 = 8;
/// The name of the group's first declaration.
pub const ITSELF: u8 = 16;

/// For each term, what it holds.
#[derive(Default)]
pub struct Holds {
    /// of the whole tree
    any: u8,
    /// what does not count while a statement is read
    apart: u8,
    each: Vec<u8>,
}

impl Holds {
    pub fn of(tree: &Tree) -> Holds {
        let own = |k| match tree[TmId::new(k)] {
            Text::Sibling(d) if d == tree.root() => MEMBER | ITSELF,
            Text::Sibling(_) => MEMBER,
            Text::Hole { .. } => HOLE,
            Text::Unfold(..) => UNFOLD,
            Text::Refused(_) => REFUSED,
            _ => 0,
        };
        let any = (0..tree.tms()).fold(0, |any, k| any | own(k));
        let mut each = Vec::new();
        if any & (MEMBER | HOLE) != 0 {
            each.resize(tree.tms(), 0);
            tree.parts_first(|t| {
                let mut it = own(t.ix());
                tree.kids(t, |kid| it |= each[kid.ix()]);
                each[t.ix()] = it;
            });
        }
        Holds {
            any,
            apart: 0,
            each,
        }
    }
}

const READ: u8 = 1;
const PASSED: u8 = 2;
/// Of one of its readings nothing has come, whatever the others give.
const LOST: u8 = 4;
const IN_RESERVE: u8 = 8;
const AS_A_DIMENSION: u8 = 16;

/// For each term, whether its rule has ended or a rule has passed it over; and what each change replaced, for a trial that is dropped.
#[derive(Default)]
pub struct Reading {
    each: Vec<u8>,
    was: Vec<(TmId, u8)>,
    /// it was passed over, and nothing has been read since
    passed: Option<TmId>,
    /// the item, constructor or universe that a term was read as
    named: Vec<(TmId, u64)>,
    /// the group has a hole, and stands by its signatures
    pub by_signatures: bool,
}

impl Reading {
    pub fn of(tree: &Tree) -> Reading {
        let each = vec![0; tree.tms()];
        Reading {
            each,
            ..Default::default()
        }
    }

    fn set(&mut self, e: TmId, to: impl Fn(u8) -> u8) {
        if let Some(it) = self.each.get_mut(e.ix())
            && to(*it) != *it
        {
            self.was.push((e, *it));
            *it = to(*it);
        }
    }

    pub fn in_reserve(&self) -> impl Iterator<Item = TmId> {
        let all = (0..self.each.len()).filter(|&k| self.each[k] & IN_RESERVE != 0);
        all.map(TmId::new)
    }

    pub fn mark(&self) -> [usize; 2] {
        [self.was.len(), self.named.len()]
    }

    pub fn back_to(&mut self, [was, named]: [usize; 2]) {
        (self.was.drain(was..).rev()).for_each(|(e, it)| self.each[e.ix()] = it);
        self.named.truncate(named);
    }
}

/// The rules by which written text is not read.
pub enum Rule {
    /// it stands on a face that cannot hold (s4 §4.1)
    DeadFace,
    /// a variable or literal at which a printed blank stands (s4 §4.7)
    PrintedBlank,
    /// `elim y [ ]` as a whole body, which the match compiler reads (matches 4.8)
    NoCase,
    /// the bare name of an item in a tactic's list, which the tactic reads (s4 §4.13)
    Name,
    /// the term of an `or_else` that does not stand, and one that a tactic may leave
    Reserve,
    /// in the lists of a `first_of`, it cannot be read without a call that gave no term (s4 §4.13)
    NeedsACall,
    /// it has gone to the kernel, and was then withdrawn with a try (s4 §4.13)
    Withdrawn,
    /// the name that an `open` line opens is read, and put where a field of it is used (s4 §4.12)
    OpensAName,
    /// a `use` line that passes on what another passes lists that one's terms (s4 §4.12)
    PassesOn,
}

impl El<'_, '_> {
    /// The rule of this term has ended.
    #[inline]
    pub fn mark_read(&mut self, e: TmId) {
        if self.read.passed != Some(e) {
            self.read.passed = None;
            self.read.set(e, |it| it | READ);
        }
    }

    pub fn mark_read_as_a_dimension(&mut self, e: TmId) {
        self.mark_read(e);
        self.read.set(e, |it| it | ((it & READ) * AS_A_DIMENSION));
    }

    /// The term's head is this node, which the kernel is to see. (What may be written as a literal tells nothing.)
    #[inline]
    pub fn mark_read_as(&mut self, e: TmId, node: Tm) {
        if !matches!(self.m.node(node), Node::Con(c, _) if self.m.may_be_a_literal(c)) {
            (self.read.named).extend(mention(self.m, node).map(|it| (e, it)));
        }
    }

    /// What was to be made of this term has been given up.
    pub fn mark_lost(&mut self, e: TmId) {
        self.read.set(e, |it| it | LOST);
    }

    pub fn pass_over(&mut self, e: TmId, rule: Rule) {
        let reserve = IN_RESERVE * u8::from(matches!(rule, Rule::Reserve));
        self.read.passed = Some(e);
        self.read.set(e, |it| it | PASSED | reserve);
    }

    pub fn is_only_passed_over(&self, e: TmId) -> bool {
