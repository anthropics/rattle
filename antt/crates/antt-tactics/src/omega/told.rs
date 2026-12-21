// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refusals and advice. Nothing is read back here: the parts are written out if the refusal is heard.

use super::Call;
use super::atoms::Is;
use super::goal::{PARTS, Step};
use super::kit::K;
use super::lemmas::{GROWN, TAKEN, TRIED};
use super::means::{Ended, PAST, Refusal};
use super::read::{Atom, MONOMIALS};
use super::solve::Stop;
use crate::fields::{self, Missed};
use crate::int::Int;
use crate::matcher::Frame;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use antt_tree::Place;
use antt_tree::finding::Kind;
use antt_values::{Cx, Machine, Tag, Tm, Val, View};

pub const NOT_READ: &str = "omega-goal-is-not-read";
pub const TOO_MANY_PARTS: &str = "omega-goal-has-too-many-parts";
/// How many atoms and premises are shown, and how many bytes of each.
const SHOWN: [usize; 2] = [8, 3];
const BYTES: u32 = 300;
/// The nodes of a goal with no atom that is shown, and the steps of a look for advice.
const SHORT: u64 = 64;
const A_LOOK: u64 = 20_000;

pub fn no(class: Class, code: &'static str, at: Place) -> Box<No> {
    No::new(Kind::TacticRefused, class, code, at)
}

fn number(n: usize) -> Part {
    Part::Number(n as i128)
}

fn maybe<T>(it: Option<T>, part: impl FnOnce(T) -> Part) -> Part {
    it.map_or(Part::Absent, part)
}

fn more(no: Box<No>, code: &'static str, fields: Fields) -> Box<No> {
    no.with("@more", Part::Form(code, fields))
}

pub fn too_many_parts(tc: &Tc) -> Box<No> {
    no(Class::BoundMet, TOO_MANY_PARTS, tc.at)
        .with("parts", number(PARTS as usize))
        .with("steps", Part::Number(tc.more(super::SHARE).into()))
}

pub fn ill_typed(tc: &Tc, cx: Cx, proof: Tm, ty: Val) -> Box<No> {
    let code = "omega-built-what-the-kernel-refuses";
    no(Class::KernelRefusedWhatWasBuilt, code, tc.at).with("refusal", Part::Kernel(cx, proof, ty))
}

pub fn not_determined(
    tc: &mut Tc,
    (ty, what, at): (Val, &'static str, Place),
    open: antt_values::Opening,
) -> Box<No> {
    let (code, ty) = ("omega-goal-is-not-determined", tc.without_lets(tc.cx, ty));
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
        .with("refusal", Part::Open(Part::Tm(tc.cx, ty).into(), what))
        .about(open)
}

/// For a call that breaks off: the part in hand, unless the way to it is long.
pub fn doing(call: &mut Call) -> Part {
    let way = call.place.way.clone();
    let told = call.place.part.is_some() && way.len() <= PARTS as usize;
    let way = call.way(if told { &way } else { &[] });
    Part::Form("omega-solving", vec![("way", way)])
}

fn bound(stop: Stop, [splits, cases]: [&'static str; 2]) -> Part {
    let (form, most) = match stop {
        Stop::Atoms(n) => ("Atoms", n),
        Stop::Facts(n) => ("Facts", n),
        Stop::Splits(n) => (splits, n),
        Stop::Cases(n) => (cases, n),
        Stop::Steps(n) => ("Steps", n as usize),
    };
    Part::Form(form, vec![("most", number(most))])
}

impl Call<'_, '_, '_> {
    /// A value of a context that extends the call's by the variables bound on the way here.
    fn under_names(&self, cx: Cx, v: Val) -> Part {
        let bound = (cx.depth - self.cx.depth) as usize;
        Part::Under(
            cx,
            v,
            self.place.names[..bound.min(self.place.names.len())].into(),
        )
    }

    fn says(&self, cx: Cx, v: Val) -> Part {
        Part::Form("@says", vec![("", self.under_names(cx, v))])
    }

    /// The variable that `cx` has bound last, as prints call it.
    fn last_bound(&mut self, cx: Cx) -> Part {
        let bound = (cx.depth - self.cx.depth) as usize;
        Part::TmUnder(
            cx,
            self.tc.m.out().var(0),
            self.place.names[..bound.min(self.place.names.len())].into(),
        )
    }

    fn way(&mut self, way: &[Step]) -> Part {
        let step = |it: &Step| match *it {
            Step::Field(name) => Part::Form("Field", vec![("name", Part::label(name))]),
            Step::Under(cx) => Part::Form("Under", vec![("binder", self.last_bound(cx))]),
        };
        Part::List(way.iter().map(step).collect())
    }

    fn kind_of(&mut self, cx: Cx, head: Val) -> Option<Part> {
        let named = |form, name| Part::Form(form, vec![("name", name)]);
        Some(match self.tc.m.view(head) {
            View::Type(_) => Part::Word("Universe"),
            View::Pi(..) if self.tc.term_pi(head).is_some() => Part::Word("Function"),
            View::Pi(..) => Part::Word("FunctionOfADimension"),
            View::Ext(1, family, _) => {
                let one = !self.tc.m.terms.mentions(family, 0, 1);
                let ends_in = (self.tc.ends(head).filter(|_| one)).map(|it| self.says(cx, it.2));
                Part::Form("Path", vec![("ends_in", ends_in.unwrap_or(Part::Absent))])
            }
            View::Ext(..) => Part::Word("Extension"),
            View::RecTy(labels, all)
                if all.len() > 1 && labels == self.tc.m.out().positions(all.len()) =>
            {
                Part::Form("Product", vec![("of", number(all.len()))])
            }
            View::RecTy(_, all) => Part::Form("RecordType", vec![("fields", number(all.len()))]),
            View::Data(d, sort, ..) => {
                let which = vec![("of", Part::Ref(d.0)), ("at", number(sort as usize))];
                named("DataType", Part::Form("sort", which))
            }
            View::Record(r, ..) => named("Record", Part::Writable(r.0)),
            View::Sub(..) => Part::Word("CubicalSubtype"),
            _ => return None,
        })
    }

    /// What the part is by its head form; and the definition that it is stuck on.
    fn what_it_is(&mut self, cx: Cx, head: Val) -> (Part, Option<u32>) {
        if let Some(kind) = self.kind_of(cx, head) {
            let declared = fields::declared_record(self.tc.m, head);
            let form = match declared.and_then(|r| fields::private_field(self.tc, r)) {
                Some(f) => Part::Form(
                    "HasAPrivateField",
                    vec![("kind", kind), ("field", Part::label(f))],
                ),
                None => Part::Form("OfAKind", vec![("kind", kind)]),
            };
            return (form, None);
        }
        let (mut on, mut taken_apart) = (head, false);
        while self.tc.m.is_frame(on) {
            self.tc.m.deeper();
            taken_apart = matches!(self.tc.m.view(on), View::Elim(..));
            let below = self.tc.m.part(on, 0);
            on = self.tc.m.force(below);
        }
        match self.tc.m.view(on) {
            View::Var(l) if l < cx.depth => {
                let written = l >= self.tc.cx.depth || self.tc.written.contains(&l);
                let fields = vec![
                    ("variable", self.under_names(cx, on)),
                    ("splitting_helps", Part::Flag(taken_apart && written)),
                ];
                (Part::Form("StuckOnAVariable", fields), None)
            }
            View::Rigid(d, ..) if self.tc.m.is_operation(on) => {
                let fields = vec![("operation", Part::Writable(d.0))];
                (Part::Form("StuckOnANativeOperation", fields), None)
            }
            View::Rigid(d, ..) if self.tc.is_sealed(d) => {
                let fields = vec![
                    ("definition", Part::Writable(d.0)),
                    ("in_a_signature", Part::Flag(self.tc.stands.signature)),
                ];
                (Part::Form("StuckOnWhatDoesNotUnfold", fields), Some(d.0))
            }
            _ => (Part::Absent, None),
        }
    }

    pub fn not_read(&mut self, cx: Cx, ty: Val) -> Box<No> {
        let head = self.tc.m.force(ty);
        self.a_function_may_turn |= match self.tc.m.view(head) {
            View::Type(_) => false,
            View::Data(d, sort, ..) => !self.tc.m.data(d).sorts[sort as usize].indices.is_empty(),
            _ => true,
        };
        let mut it = no(Class::CallIllFormed, NOT_READ, self.tc.at);
        it.says_little = Some(4);
        if self.for_search {
            return it;
        }
        let (is, shut) = self.what_it_is(cx, head);
        let (way, stand_ins) = (self.place.way.clone(), self.place.stand_ins.clone());
        let whole = self.tc.m.force(self.goal);
        let whole = (!way.is_empty())
            .then(|| self.kind_of(self.cx, whole))
            .flatten();
        let stand_in = |(cx, way): &(Cx, Vec<Step>)| {
            Part::Row(vec![
                ("variable", self.last_bound(*cx)),
                ("way", self.way(way)),
            ])
        };
        let stand_ins = stand_ins.iter().map(stand_in).collect();
        let computed = Part::Form("@head", vec![("", self.under_names(cx, ty))]);
        if let Some(d) = shut {
            it.says_little = Some(2);
            it = it.with("@abstract", Part::Ref(d));
        }
        it.with("way", self.way(&way))
            .with("shown", self.says(cx, ty))
            .with("computes_to", computed)
            .with("is", is)
            .with("whole_is", whole.unwrap_or(Part::Absent))
            .with("stand_ins", Part::List(stand_ins))
    }

    pub fn did_not_enter(&mut self, no: Box<No>) -> Box<No> {
        match self
            .large
            .filter(|it| it.0.depth == self.cx.depth && !self.for_search)
        {
            Some((cx, field)) => more(
                no,
                "omega-did-not-enter",
                vec![("field", Part::Val(cx, field))],
            ),
            None => no,
        }
    }

    fn part(&mut self) -> [Part; 2] {
        let (place, way) = (self.place.mark().0, self.place.way.clone());
        let (cx, ty) = place.part.expect("a statement is proved for a part");
        let under = way.iter().any(|it| matches!(it, Step::Under(_)));
        let part = (!way.is_empty()).then(|| {
            Part::Row(vec![
                ("way", self.way(&way)),
                ("shown", self.says(cx, ty)),
                ("statement", number(place.statement[0])),
                ("statements", number(place.statement[1])),
                ("under_a_binder", Part::Flag(under)),
            ])
        });
        let turned = |it| self.says(cx, it);
        [part.unwrap_or(Part::Absent), maybe(place.turned, turned)]
    }

    fn reading(&mut self, cx: Cx, it: &Refusal) -> Part {
        let ([part, turned], seen) = (self.part(), &it.seen);
        let last = |stop| bound(stop, ["SplitsRead", "SplitsMade"]);
        let at_atoms = it
            .at_atoms
