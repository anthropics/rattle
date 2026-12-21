// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that the parts of `rw` share, the refusals and notes of a family, and what a call says when it ends.

use super::Call;
use super::family::{Family, Look};
use super::open::{as_a_blank, is_own};
use super::path::Path;
use crate::iff::{Converses, End};
use crate::matcher::Binds;
use crate::motive::{Found, Turn};
use crate::no::{Class, Fields, Part};
use crate::walk::IN_THE_CASES;
use crate::{Made, No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{Binder, BlankId, Cx, DefId, Lenv, Node, Set, Tm, Val, View};

/// The steps of one search that serves words alone.
pub const FOR_WORDS: u64 = 1_000_000;

/// Marks a refusal at which `first_of` stops.
pub const STANDS: u8 = antt_tree::call::No::STANDS;

/// The field that quotes an entry.
pub fn entry(text: TmId) -> (&'static str, Part) {
    ("entry", crate::rules::quoted(text))
}

/// The call, or the text around it, may be given up for another.
pub fn is_tried(tc: &Tc) -> bool {
    tc.stands.tried || tc.stands.in_a_try
}

pub fn rewrites(of_a_hypothesis: bool) -> Part {
    Part::Word(match of_a_hypothesis {
        true => "TheTypeOfAHypothesis",
        false => "TheGoal",
    })
}

fn number(n: impl Into<u64>) -> Part {
    Part::Number(n.into().into())
}

impl Look {
    /// For words: whether a quick search finds the term. No, if that takes too long to tell.
    fn finds(mut self, tc: &mut Tc) -> bool {
        self.target.late = false;
        let search = |tc: &mut Tc| tc.a_later_step(FOR_WORDS, |tc| self.search(tc).run(tc));
        matches!(tc.for_words(search), Some(Ok(Found { body: Some(_), .. })))
    }
}

impl Call {
    /// What is rewritten, as a sentence calls it.
    pub fn in_words(&self) -> &'static str {
        match self.at_h {
            true => "the hypothesis's type",
            false => "the goal",
        }
    }

    fn whole_in_words(&self) -> (&'static str, Part) {
        ("whole", Part::Word(self.in_words()))
    }

    /// The two fields with which most refusals begin.
    pub fn who(&self) -> Fields {
        vec![
            ("tactic", Part::Word(self.tactic)),
            ("rewrites", rewrites(self.at_h)),
        ]
    }

    pub fn no(&self, kind: Kind, class: Class, code: &'static str, at: Place) -> Box<No> {
        let mut no = No::new(kind, class, code, at);
        no.fields = self.who();
        no
    }

    /// Equation `k` has its right side rewritten.
    pub fn goes_back(&self, k: usize) -> bool {
        self.list.equations[k].back != self.inverse
    }

    /// The edit that reverses equation `k`: an arrow more, or one less.
    pub fn turned(&self, k: usize) -> Part {
        let it = &self.list.equations[k];
        let by = match it.back {
            true => "DroppingTheArrow",
            false => "WritingTheArrow",
        };
        Part::Row(vec![entry(it.text), ("by", Part::Word(by))])
    }

    /// The tactic that takes an unmarked equation the way in which equation `k` is taken.
    fn by_its_way(&self, k: usize) -> (&'static str, Part) {
        let tactic = if self.goes_back(k) { "rw⁻¹" } else { "rw" };
        ("tactic", Part::Word(tactic))
    }

    /// For `Tc::doing`, while a side of equation `k` is sought.
    pub fn doing(&self, k: usize) -> Part {
        let side = if self.goes_back(k) { "right" } else { "left" };
        let fields = vec![
            ("side", Part::Word(side)),
            self.by_its_way(k),
            ("path", crate::rules::quoted(self.list.equations[k].text)),
        ];
        Part::Form("rw", fields)
    }

    /// Advice to add if the last term or a later equation is refused.
    pub fn advises(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
        tc.later.push((Remark::Advice, (tc.at, code, fields)));
    }

    /// A note beside such a refusal. Nothing follows inside `L at h`, so there it is told at once.
    fn remarks(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
        match self.at_h {
            true => tc.note(tc.at, code, fields),
            false => tc.later.push((Remark::Later, (tc.at, code, fields))),
        }
    }

    /// Refuses what is to be rewritten, if something in it is open.
    pub fn is_determined(&mut self, tc: &mut Tc) -> Res {
        let (whole, code) = (self.whole, "rw-what-it-rewrites-is-not-determined");
        if !std::mem::take(&mut self.may_be_open) || tc.m.first_open(whole).is_none() {
            return Ok(());
        }
        tc.give_units();
        let open = match tc.determined(tc.cx, whole) {
            Ok(it) => {
                self.whole = it;
                return Ok(());
            }
            Err(open) => open,
        };
        // (it goes by how the type is written: a relation's last two arguments are its ends)
        let (written, terms) = (tc.m.quote(tc.cx, whole), tc.m.terms);
        let ends = match (terms.node(written), terms.applied(written)) {
            (Node::Ext(1, _, faces), _) => Vec::from_iter(faces.iter().map(|it| it[1])),
            (_, (f, args)) if terms.def(f).is_some() => {
                args.last_chunk::<2>().map_or(Vec::new(), Vec::from)
            }
            _ => Vec::new(),
        };
        let is_open = |b: BlankId| is_own(tc, b) || !self.list.is_a_hole(tc, b);
        let an_end = (ends.iter()).any(|&t| as_a_blank(tc, terms.head_of(t)).is_some_and(is_open));
        Err(self
            .not_determined(code, tc.at, (tc.cx, whole, self.in_words()), open)
            .with("an_end_is_open", Part::Flag(an_end)))
    }

    /// `shown`: the value in which `open` stands; `what`: what the message calls it.
    pub fn not_determined(
        &self,
        code: &'static str,
        at: Place,
        (cx, shown, what): (Cx, Val, &'static str),
        open: Result<BlankId, u32>,
    ) -> Box<No> {
        let refusal = Part::Open(Part::Val(cx, shown).into(), what);
        self.no(Kind::RewriteUndetermined, Class::NotDeterminedYet, code, at)
            .with("refusal", refusal)
            .about(open)
    }

    fn stand(&self, found: &Found) -> Part {
        let fields = vec![
            self.whole_in_words(),
            ("places", Part::List(found.out.occurrences.clone())),
            ("all", number(found.out.count)),
        ];
        Part::Form("where-occurrences-stand", fields)
    }

    fn unsearched(&self, found: &Found) -> Option<Fields> {
        (!found.skipped.is_empty() || found.untyped > 0).then(|| {
            vec![
                self.whole_in_words(),
                ("places", Part::List(found.skipped.clone())),
                ("untested", number(found.untyped)),
            ]
        })
    }

    fn left_unsearched(&self, found: &Found) -> Part {
        (self.unsearched(found)).map_or(Part::Absent, |it| Part::Form("left-unsearched", it))
    }

    pub fn ill_typed(
        &self,
        tc: &Tc,
        (start, body): (Cx, Tm),
        found: &Found,
        gave_up: bool,
    ) -> Box<No> {
        let mut motive = self.who();
        motive.extend([
            ("refusal", Part::Kernel(start, body, Val::NONE)),
            ("occurrences", number(found.out.count)),
            ("gave_up", Part::Flag(gave_up)),
            ("where_they_stand", self.stand(found)),
            ("left_unsearched", self.left_unsearched(found)),
        ]);
        let (kind, code) = (Kind::RewriteMotiveIllTyped, "rw-motive-is-ill-typed");
        No::new(kind, Class::KernelRefusedWhatWasBuilt, code, tc.at)
            .with("motive", Part::Row(motive))
