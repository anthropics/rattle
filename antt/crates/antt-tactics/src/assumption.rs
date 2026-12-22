








                            .any(|(&ty, x)| seeker.tc.m.terms.mentions(ty, x, x + 1))
                            .iter()
                            .zip(0..)
                        break;
                        || types[here + 1..]
                    .map_err(|parts| left = parts)
                    .ok())
                    .prove(seeker, inner, whole)?
                    if self.goes_on.is_none()
                    left.extend(more);
                    self.more |= here + 1 < types.len();
                    tc.note(tc.at, "assumption-is-read-by-others", Vec::new());
                    unreachable!("a binder")
                    Val::DEAD
                    {
                    }
                ("binders", Part::Number(under.into())),
                ("outside", Part::Number((under - inside).into())),
                ("part", Part::Tm(cx, it)),
                ("record", Part::Tm(at, record)),
                (at, rest) = (seeker.tc.m.assume(at, dom).0, cod);
                .for_each(|it| it.2 = record.map(|record| (it.1, record)));
                .note(seeker.tc.at, "assumption-names-the-first-alone", Vec::new()),
                .or(declared.filter(|_| self.goes_on.is_some() && !self.last));
                .record
                .tc
                Err(more) => {
                if (tc.read_by_others() || tc.stands.unfoldable) && takes != Takes::Nothing {
                let bound = seeker.hypotheses.last().map(|it| (it.var, it.ty));
                let dom = seeker.tc.m.eval_in(at.env, dom);
                let Node::Pi(dom, cod) = seeker.tc.m.node(rest) else {
                let tc = &mut *seeker.tc;
                Ok(proof) => proof,
                Ok(self
                return Ok(Made::of(tc.m.quote_at(cx, proof, goal)));
                return Ok(Ok(proof));
                return Ok(Ok(proof.val));
                seeker.tc.m.terms.binder(seeker.tc.m.text_in(pi)),
                self.lay_out(seeker, bound.as_slice());
                written(seeker, dom),
                }
                }
                };
            &[]
            (seeker.cx, next) = (cx, again(seeker));
            (self.takes == Takes::Large, &mut self.known),
            (walked, self.takes == Takes::Near),
            );
            .at_hand
            .chain(within.into_iter().flatten())
            .collect(),
            .collect(),
            .extend(found.fields.iter().map(|it| (it.value, it.ty)));
            .extend(roots.iter().filter(|_| self.takes != Takes::Nothing));
            .filter(|_| seeker.tc.goes_by_fields(cx, head));
            .find(|it| seeker.tc.one_former(goal, it.1) && seeker.converts(goal, it.1))
            .into_iter()
            .iter()
            .iter()
            .m
            .map(|it| Part::computed(cx, it.0))
            .record_fields(head)
            .tc
            [
            [
            ]
            ]
            _ => again(seeker),
            at_hand: Vec::new(),
            continue;
            cut: false,
            Err(left) => left,
            fields::STEPS
            for _ in inside..under {
            goes_on: Some(0),
            if let Some(proof) = (seeker.fits(&Rule::Fact(n), goal)).and_then(|it| seeker.made(it))
            if let Some(proof) = entered {
            known: Structures::default(),
            large: false,
            last: false,
            left.iter_mut()
            let (dom, name) = (
            let (had, mut left) = (self.at_hand.len(), Vec::new());
            let (mut at, mut rest) = (cx, it);
            let entered = seeker.enters(pi, |seeker, inner| {
            let part = seeker.tc.m.eval_with(at, &parts, part);
            let record = self.last.then(|| written(seeker, goal));
            let under = |it: Left| (seeker.tc.m.out().pi(name, dom, it.0), it.1 + 1, it.2);
            more: false,
            None => seeker
            Ok(proof) => {
            parts.push(match self.prove(seeker, part, false)? {
            proved: Map::default(),
            record: None,
            return Ok(Err(left));
            return Ok(Err(left.into_iter().map(under).collect()));
            return Ok(Err(vec![(written(seeker, goal), 0, None)]));
            return Ok(Ok(it.0));
            return Ok(Ok(proof));
            return Ok(Ok(seeker.tc.m.eval_in(cx.env, path)));
            roots
            seeker,
            seeker,
            seeker.cx.depth,
            seeker.hypotheses.retain(|it| it.level < cx.depth);
            seeker.tc,
            self.at_hand.truncate(had);
            self.goes_on = self.goes_on.and_then(|it| it.checked_sub(1));
            self.more = true;
            self.record = self
            Some(all) => left = all?.err().unwrap_or(left),
            steps,
            steps,
            takes,
            Takes::Near if it.cut => Some(Takes::All),
            Takes::Near | Takes::All if it.large => Some(Takes::Large),
            Takes::NoField => Some(Takes::Near),
            Takes::Nothing => Some(Takes::NoField),
            u64::MAX
            {
            |seeker| (it.lay_out(seeker, &roots), it.prove(seeker, goal, true)),
            |seeker| it.prove(seeker, goal, true),
            |seeker| seeker.tc,
            |seeker| seeker.tc,
            }
            }
            }
            }
            });
            })?;
        "assumption-not-at-hand",
        &mut self,
        (seeker.cx, it.goes_on, it.last) = (cx, Some(SHOWN.0), true);
        )
        ) {
        );
        );
        .and_then(|r| fields::shut(seeker.tc, r))
        .cloned()
        .collect();
        .facts
        .filter(|it| it.of.args.is_empty() && !it.of.levels.is_empty())
        .for_each(|it| once.extend((!once.iter().any(|had| had.0 == it.0)).then_some(it)));
        .iter()
        .record
        .take(SHOWN.0)
        .unwrap_or(Part::Absent);
        .with("@parts", parts))
        .with("also_left", also)
        .with("and_more", Part::Flag(and_more));
        .with("fields", walked.missed.told(cx))
        .with("left", Part::computed(cx, first))
        .with("shut", shut)
        // (what is spelled as it is wanted comes first)
        // a constant with levels, at the goal's
        and_more = left.len() > SHOWN.0;
        Class::NothingFound,
        for (here, &part) in types.iter().enumerate() {
        for n in (0..seeker.rules.has.facts.len()).filter(|_| self.takes != Takes::Nothing) {
        found
        goal: Val,
        if !left.is_empty() && !whole && declared.is_some() {
        if !left.is_empty() {
        if let Some(&proof) = self.proved.get(&(head, cx.env.list)) {
        if let Some((dom, pi)) = seeker.tc.term_pi(goal) {
        if let Some(it) = self
        if let Some(path) = seeker.tc.refl(cx, goal) {
        Kind::NoProofFound,
        last = Some((left, walked, it));
        let (mut parts, mut left) = (Vec::new(), Vec::new());
        let again = |seeker: &mut Seeker| seeker.tc.turns_to_eta().then_some(Takes::Nothing);
        let by_fields = seeker
        let cx = seeker.cx;
        let declared = fields::declared_record(seeker.tc.m, head);
        let found = fields::once(
        let head = seeker.tc.m.force(goal);
        let left = match came_to? {
        let mut it = Try {
        let proof = seeker.tc.m.record_value(labels, &parts);
        let Some((at, types, labels)) = by_fields else {
        let Some((walked, came_to)) = tried else {
        let steps = if takes == Takes::Large {
        let steps = seeker.tc.for_a_step(SHOWN.1);
        let t = tc.lemma_term(&it.of.lemma, cx.depth, &[]);
        let tried = crate::tc::within(
        let walked = if matches!(self.takes, Takes::Nothing | Takes::NoField) {
        let within = within.map(|(inside, record)| {
        let written = |seeker: &mut Seeker, ty| seeker.tc.m.quote(cx, ty);
        match crate::tc::within(
        next = match takes {
        Ok(Ok(proof))
        once[1..]
        Part::Row(
        roots.push((tc.m.eval_in(cx.env, t), it.of.whole));
        seeker.hypotheses.retain(|it| it.level < cx.depth);
        seeker.tc.at,
        seeker.tc.m.deeper();
        seeker: &mut Seeker,
        self.at_hand
        self.at_hand
        self.cut |= found.missed.cut != Cut::No;
        self.large |= found.may_be_no_structure;
        self.proved.insert((head, cx.env.list), proof);
        whole: bool,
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
        } else {
        } else {
        });
        };
        };
        };
        };
        };
        };
        };
    (rules.left, rules.rounds.second) = ((u32::MAX, u32::MAX), true);
    ) -> Res<Result<Val, Vec<Left>>> {
    );
    );
    /// a longer look has more to tell
    /// A proof; or the parts that have none, as types of the context in hand. `whole`: it is the call's goal, beneath its binders.
    /// a walk has met a field that may be no structure
    /// a walk over fields has met its counts
    /// also those of records above Type 0 that are no structures
    /// past how many more parts with no proof the try goes on
    /// the fields within the walk's counts
    /// the first part with no proof, if it is a declared record
    /// the records that were built, by goal and context
    /// this is the longer look
    All,
    at_hand: Vec<(Val, Val)>,
    cut: bool,
    determined(tc, "assumption-goal-is-not-determined")?;
    Err(no
    fn lay_out(&mut self, seeker: &mut Seeker, roots: &[(Val, Val)]) -> Fields {
    fn prove(
    for it in list.facts.iter().filter(|it| it.of.levels.is_empty()) {
    goes_on: Option<usize>,
    if it.more && !tried {
    known: Structures,
    Large,
    large: bool,
    last: bool,
    left.into_iter()
    let (cx, goal, mut rules) = (tc.cx, tc.goal, list.rules());
    let (first, mut once) = (left[0].0, Vec::<Left>::new());
    let (mut last, mut next) = (None, Some(Takes::Nothing));
    let (mut left, walked, mut it) = last.expect("the tries were made");
    let also = Part::List(
    let list = List::read(tc, &given, false)?;
    let mut and_more = false;
    let mut roots = Vec::from_iter(list.givens.iter().map(|it| (it.val, it.ty)));
    let no = no
    let no = No::new(
    let part = |&(it, under, within): &Left| {
    let parts = Part::List(once.iter().filter(|_| !tried).map(part).collect());
    let seeker = &mut Seeker::new(tc, &mut rules, cx);
    let shut = it
    let tried = seeker.tc.stands.tried;
    more: bool,
    Near,
    NoField,
    Nothing,
    proved: Map<(Val, Val), Val>,
    record: Option<RecId>,
    roots.extend(seeker.hypotheses.iter().rev().map(|it| (it.var, it.ty)));
    rules.has.facts = list
    rules.has.givens.clear();
    seeker.tc.has_refused(&no);
    takes: Takes,
    tc.doing = Part::Word("assumption-looks");
    while let Some(takes) = next {
    }
    }
    }
    }
    }
    };
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `assumption` (s4 §4.13): the goal by its parts, from the listed terms, the hypotheses and their fields, by conversion. No lemma is applied.
/// A part that has no proof; how many binders of the goal's it begins with; the outermost declared record around it, with how many of those lie inside that.
/// How many of the parts that have no proof a refusal shows, and the steps of the look for those after the first.
/// What one try puts at hand. A goal that needs less does not pay for more.
const SHOWN: (usize, u64) = (12, 1_000_000);
enum Takes {
impl Try {
pub fn assumption(tc: &mut Tc, given: Given) -> Res<Made> {
struct Try {
type Left = (Tm, u32, Option<(u32, Tm)>);
use antt_tree::finding::Kind;
use antt_values::{Map, Node, RecId, Tm, Val};
use crate::added::*;
use crate::fields::{self, Cut, Fields, Structures};
use crate::no::{Class, Part};
use crate::search::fit::Rule;
use crate::search::seeker::Seeker;
use crate::search::{List, determined};
use crate::{Given, Made, No, Res, Tc};
}
}
}
}
