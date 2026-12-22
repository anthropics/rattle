






























                        "more_wanted",
                        by.is_some_and(|it| Machine::is_literal(tc.m.force(it)))
                        number(its.wanted.len().saturating_sub(SHOWN[1])),
                    "HasAPrivateField",
                    "omega-chooses-by-a-term",
                    (
                    ("cut_at", maybe(its.cut.then_some(()), bounds)),
                    ("definition", Part::Writable(d.0)),
                    ("facts", number(seen.instances)),
                    ("in_a_signature", Part::Flag(self.tc.stands.signature)),
                    ("splitting_helps", Part::Flag(taken_apart && written)),
                    ("stopped_at", maybe(its.stopped, last)),
                    ("variable", self.under_names(cx, on)),
                    ("wanted", Part::List(wanted.collect())),
                    ),
                    .ends(ty)
                    .find_map(|it| Some((it, chooses(tc, cx, it)?)))
                    .into_iter()
                    .map(|it| [it.0, it.1].map(|end| tc.fold(end).tag() == Tag::Con0));
                    .with("met", bound(stop, ["Splits", "Cases"]))
                    .with("part", part)
                    .with("turned", turned)
                    [atom, on].map(|v| Part::Clipped(self.under_names(cx, v).into(), 120));
                    _ => !(spine.frames.iter()).any(|it| matches!(it, Frame::Elim(_))),
                    let x = cx.depth - 1 - it.0;
                    no,
                    number,
                    seen.a_product_was_left.then_some(MONOMIALS as usize),
                    tc.m.terms.mentions(t, x, x + 1)
                    vec![("atom", atom), ("on", on)],
                    vec![("kind", kind), ("field", Part::label(f))],
                    View::Call(..) | View::Rigid(..) => {
                    }
                "a_product_was_left_past",
                "omega-did-not-enter",
                "omega-gave-up-past-its-bounds",
                (!tied).then_some(())?;
                ("atom", atom),
                ("shown", self.says(cx, ty)),
                ("statement", number(place.statement[0])),
                ("statements", number(place.statement[1])),
                ("under_a_binder", Part::Flag(under)),
                ("value", Part::Number(value)),
                ("variable", self.last_bound(*cx)),
                ("way", self.way(&way)),
                ("way", self.way(way)),
                (Part::Form("StuckOnANativeOperation", fields), None)
                (Part::Form("StuckOnAVariable", fields), None)
                (Part::Form("StuckOnWhatDoesNotUnfold", fields), Some(d.0))
                ),
                ),
                );
                .with("most", Part::Number(most.into()))
                .with("read", self.reading(cx, &it)),
                // (a variable may be any function)
                ])
                ];
                ];
                atoms
                ends.is_some_and(|[a, b]| a != b)
                if all.len() > 1 && labels == self.tc.m.out().positions(all.len()) =>
                let [atom, on] =
                let [part, turned] = self.part();
                let bounds = [("taken", TAKEN), ("grown", GROWN), ("tried", TRIED)];
                let bounds = |()| Part::Row(bounds.map(|it| (it.0, number(it.1))).into());
                let call = tc.fold(atom);
                let ends = tc
                let ends_in = (self.tc.ends(head).filter(|_| one)).map(|it| self.says(cx, it.2));
                let fields = vec![
                let fields = vec![
                let fields = vec![("operation", Part::Writable(d.0))];
                let named = |it: &&(u32, Val)| {
                let one = !self.tc.m.terms.mentions(family, 0, 1);
                let spine = tc.spine(call)?;
                let t = tc.m.quote(cx, atom);
                let tied = match tc.m.view(spine.head) {
                let wanted = its.wanted.iter().take(SHOWN[1]);
                let wanted = wanted.map(|&ty| Part::Clipped(self.says(cx, ty).into(), BYTES));
                let which = vec![("of", Part::Ref(d.0)), ("at", number(sort as usize))];
                let written = l >= self.tc.cx.depth || self.tc.written.contains(&l);
                maybe(
                named("DataType", Part::Form("sort", which))
                no = more(
                no(Class::BoundMet, "omega-reading-stopped", at)
                no,
                None => Part::Form("OfAKind", vec![("kind", kind)]),
                Part::Form("Path", vec![("ends_in", ends_in.unwrap_or(Part::Absent))])
                Part::Form("Product", vec![("of", number(all.len()))])
                Part::Row(vec![
                Some((atom, variables.iter().find(named)?.1))
                Some(f) => Part::Form(
                told,
                vec![("field", Part::Val(cx, field))],
                vec![("steps", steps)],
                };
                };
            "at_zero",
            "omega-goal-does-not-follow",
            &Ended::Stopped(stop) => {
            &Ended::Stopped(Stop::Steps(most)) => no(Class::BoundMet, "omega-solving-stopped", at)
            (
            ("apart", number(seen.apart)),
            ("at_atoms", at_atoms.unwrap_or(Part::Absent)),
            ("atom", Part::Clipped(self.says(cx, atom).into(), BYTES)),
            ("beyond", number(seen.beyond + it.sums_left_out)),
            ("fields", maybe(missed, |it| it.told(cx))),
            ("from_fields", maybe(missed, |_| number(seen.from_fields))),
            ("goal", Part::Val(self.cx, self.goal)),
            ("hypotheses_read", number(seen.read)),
            ("multiplying_stopped_at", maybe(it.multiplying, number)),
            ("part", part),
            ("quoted", Part::List(quoted)),
            ("splits", number(seen.splits)),
            ("splitting_stopped_at", maybe(it.splitting, last)),
            ("turned", turned),
            ("unread", number(self.unread_in_reach(by_functions))),
            ("untried", number(seen.untried)),
            ("variable", self.under_names(cx, variable)),
            ),
            ),
            );
            .all(|it| it.fields.is_empty() && it.dims == 0)
            .as_ref()
            .at_atoms
            .cons
            .filter(|it| it.0.depth == self.cx.depth && !self.for_search)
            .filter(|it| it.fitted || it.cut)
            .filter_map(|it| Some((it.0, it.1.to_i128()?)))
            .flatten();
            .flatten();
            .iter()
            .large
            .map(|its| {
            .take(SHOWN[0]);
            .then(|| self.kind_of(self.cx, whole))
            .then(|| self.untied(cx, values, &it.seen.atoms))
            .with("computes_to", computed)
            .with("entry", entry)
            .with("fields", missed.told(cx));
            .with("is", is)
            .with("its_type", Part::says(cx, ty))
            .with("shown", self.says(cx, ty))
            .with("stand_ins", Part::List(stand_ins))
            .with("whole_is", whole.unwrap_or(Part::Absent))
            ])
            ])
            ]));
            _ => (Part::Absent, None),
            _ => None,
            _ => None,
            _ => return None,
            _ => true,
            atoms.into_iter().find_map(|(atom, by)| {
            Class::NothingFound,
            cx,
            cx,
            Ended::Fails(values) => self.fails(cx, ty, values, &it),
            fails_at.push(Part::Row(vec![
            false => more(it, "omega-write-the-levels", Vec::new()),
            if let Some((atom, on)) = chooses {
            Is::Op(K::Div | K::Mod, _, by) => Some((it, Some(by))),
            Is::Plain | Is::Op(K::Mul | K::Pow, ..) => Some((it, None)),
            it = it.with("@abstract", Part::Ref(d));
            it.says_little = Some(2);
            let atom = Part::Clipped(self.says(cx, atom).into(), BYTES);
            let atom = self.shown(atom);
            let atoms = Vec::from_iter(values.iter().map(|it| self.shown(it.0)));
            let below = self.tc.m.part(on, 0);
            let chooses = self.for_words(|tc| {
            let declared = fields::declared_record(self.tc.m, head);
            let equation = Part::Clipped(self.under_names(cx, equation).into(), 120);
            let form = match declared.and_then(|r| fields::private_field(self.tc, r)) {
            let head = tc.m.force(ty);
            let it = tc.m.quote(cx, head);
            let steps = Part::Number(self.tc.more(PAST).into());
            more(no, "searched-in-vain", vain)
            no
            no = more(no, "looked-up-or-written", Vec::new());
            no = more(no, "omega-found-no-levels", vec![("entry", entry)]);
            no = more(no, "omega-reads-no-flag", vec![("equation", equation)]);
            None => no,
            number(values.iter().filter(|it| it.1.is_zero()).count()),
            on = self.tc.m.force(below);
            Part::Row(vec![
            Part::Row(vec![
            quoted.push(atom.clone());
            return (form, None);
            return it;
            return no;
            return told;
            self.place.names[..bound.min(self.place.names.len())].into(),
            self.place.names[..bound.min(self.place.names.len())].into(),
            self.tc.at,
            self.tc.m.deeper();
            self.tc.m.out().var(0),
            Some((cx, field)) => more(
            Step::Field(name) => Part::Form("Field", vec![("name", Part::label(name))]),
            Step::Under(cx) => Part::Form("Under", vec![("binder", self.last_bound(cx))]),
            taken_apart = matches!(self.tc.m.view(on), View::Elim(..));
            tc.m.terms.sizes(it, SHORT).1.map(|_| it)
            told = more(
            true => it,
            types.into_iter().find(|&ty| {
            v,
            View::Data(d, sort, ..) => !self.tc.m.data(d).sorts[sort as usize].indices.is_empty(),
            View::Data(d, sort, ..) => {
            View::Ext(..) => Part::Word("Extension"),
            View::Ext(1, family, _) => {
            View::Pi(..) => Part::Word("FunctionOfADimension"),
            View::Pi(..) if self.tc.term_pi(head).is_some() => Part::Word("Function"),
            View::Record(r, ..) => named("Record", Part::Writable(r.0)),
            View::RecTy(_, all) => Part::Form("RecordType", vec![("fields", number(all.len()))]),
            View::RecTy(labels, all)
            View::Rigid(d, ..) if self.tc.is_sealed(d) => {
            View::Rigid(d, ..) if self.tc.m.is_operation(on) => {
            View::Sub(..) => Part::Word("CubicalSubtype"),
            View::Type(_) => false,
            View::Type(_) => Part::Word("Universe"),
            View::Var(l) if l < cx.depth => Some((l, v)),
            View::Var(l) if l < cx.depth => {
            {
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            });
            });
            };
        (if heard {
        )
        )
        )
        );
        .about(open)
        .with(
        .with("atoms", number(values.len()))
        .with("closed", closed.unwrap_or(Part::Absent))
        .with("fails_at", Part::List(fails_at))
        .with("parts", number(PARTS as usize))
        .with("read", self.reading(cx, it))
        .with("refusal", Part::Open(Part::Tm(tc.cx, ty).into(), what))
        .with("steps", Part::Number(tc.more(super::SHARE).into()))
        .with("untied", untied.unwrap_or(Part::Absent))
        // (the host looks in the goal for definitions that do not unfold)
        // (what is known of an operation ties it to its operands, but for these; of a division, if it is by a numeral)
        [part.unwrap_or(Part::Absent), maybe(place.turned, turned)]
        ])
        ]))
        ];
        for (atom, value) in Vec::from_iter(told) {
        head = tc.m.force(f);
        if at_atoms.no_instance {
        if it.gave_up {
        if let Ended::Fails(values) = &it.ended {
        if let Some(d) = shut {
        if let Some(entry) = at_atoms.no_levels.iter().find_map(|&it| self.entry_of(it)) {
        if let Some(equation) = self.flag(&it.laid.items) {
        if let Some(kind) = self.kind_of(cx, head) {
        if self.for_search {
        if self.for_search || !self.tc.advises() {
        it.says_little = Some(4);
        it.with("way", self.way(&way))
        let ([part, turned], seen) = (self.part(), &it.seen);
        let (at, entry) = (it.at, maybe(it.text, crate::rules::quoted));
        let (atom, variable) = self.for_words(|tc| {
        let (cx, it) = (self.cx, &self.list[k]);
        let (cx, ty) = place.part.expect("a statement is proved for a part");
        let (f, missed) = (self.function(k), self.missed_in(k));
        let (f, missed): (_, Missed) = (f.expect("an entry that has a type"), missed);
        let (is, shut) = self.what_it_is(cx, head);
        let (mut fails_at, mut quoted) = (Vec::new(), Vec::new());
        let (mut on, mut taken_apart) = (head, false);
        let (place, way) = (self.place.mark().0, self.place.way.clone());
        let (way, stand_ins) = (self.place.way.clone(), self.place.stand_ins.clone());
        let at = self.tc.at;
        let at_atoms = it
        let atoms = values.iter().map(|it| it.0).chain(all.iter().copied());
        let atoms = Vec::from_iter(atoms.filter_map(loose));
        let atoms = Vec::from_iter(atoms.into_iter().map(|it| (self.shown(it.0), it.1)));
        let bound = (cx.depth - self.cx.depth) as usize;
        let bound = (cx.depth - self.cx.depth) as usize;
        let by_functions = (it.at_atoms.as_ref()).is_some_and(|it| it.by_functions);
        let closed = closed.then(|| self.closed(cx, ty)).flatten();
        let closed = heard && it.seen.atoms.is_empty();
        let computed = Part::Form("@head", vec![("", self.under_names(cx, ty))]);
        let few = values.len() <= SHOWN[0];
        let head = self.tc.m.force(ty);
        let heard = !(self.for_search || self.tc.may_be_passed_over());
        let it = no(Class::EntryUnusable, "omega-entry-is-not-read", at)
        let it = Part::TmUnder(cx, short, self.place.names.as_slice().into());
        let last = |stop| bound(stop, ["SplitsRead", "SplitsMade"]);
        let level = |tc: &Tc, v| match tc.m.view(v) {
        let loose = |it: Atom| match self.class(it).is {
        let missed = it.laid.missed.as_ref();
        let mut it = no(Class::CallIllFormed, NOT_READ, self.tc.at);
        let mut told = match &it.ended {
        let named = |form, name| Part::Form(form, vec![("name", name)]);
        let no = no(
        let part = (!way.is_empty()).then(|| {
        let short = self.for_words(|tc| {
        let shown = Vec::from_iter(all.iter().map(|&it| self.shown(it)));
        let Some(at_atoms) = &it.at_atoms else {
        let stand_in = |(cx, way): &(Cx, Vec<Step>)| {
        let stand_ins = stand_ins.iter().map(stand_in).collect();
        let step = |it: &Step| match *it {
        let told = told
        let told = values.iter().filter(|it| few || !it.1.is_zero());
        let turned = |it| self.says(cx, it);
        let ty = self.tc.at_level_0(cx, (f.term, f.ty), &f.levels).1;
        let types = Vec::from_iter(unread.map(|&it| self.hand.items[it].given.ty));
        let under = way.iter().any(|it| matches!(it, Step::Under(_)));
        let unread = items.iter().filter(|&&it| !self.has_been_read(it));
        let untied = heard
        let vain = vec![
        let variables = Vec::from_iter(shown.into_iter().filter_map(|v| level(self.tc, v)));
        let whole = (!way.is_empty())
        let whole = self.tc.m.force(self.goal);
        match f.levels.is_empty() {
        match self
        match self.tc.m.view(on) {
        no
        Part::Form("@says", vec![("", self.under_names(cx, v))])
        Part::List(way.iter().map(step).collect())
        Part::Row(vec![
        Part::TmUnder(
        Part::Under(
        quoted.extend(closed.clone());
        return None;
        self.a_function_may_turn |= match self.tc.m.view(head) {
        self.advised(cx, told, &it)
        self.enters(cx);
        self.for_words(|tc| {
        self.tc.for_a_note(A_LOOK, work).flatten()
        self.tc.has_refused(&no);
        Some(match self.tc.m.view(head) {
        Some(Part::Form("@written", vec![("", it)]))
        Some(Part::Row(vec![
        Stop::Atoms(n) => ("Atoms", n),
        Stop::Cases(n) => (cases, n),
        Stop::Facts(n) => ("Facts", n),
        Stop::Splits(n) => (splits, n),
        Stop::Steps(n) => ("Steps", n as usize),
        tc.m.data(d)
        while self.tc.m.is_frame(on) {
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
        } else {
        })
        })
        })
        });
        })?;
        })?;
        };
        };
        };
        };
        };
        };
        };
    (ty, what, at): (Val, &'static str, Place),
    /// A value of a context that extends the call's by the variables bound on the way here.
    /// An atom that names a variable which is an atom too.
    /// The type of an equation such as `t ≡ true` that is not read.
    /// The variable that `cx` has bound last, as prints call it.
    /// What the part is by its head form; and the definition that it is stuck on.
    /// Work for words alone, whose steps are given back.
    fn advised(&mut self, cx: Cx, mut no: Box<No>, it: &Refusal) -> Box<No> {
    fn closed(&mut self, cx: Cx, ty: Val) -> Option<Part> {
    fn fails(&mut self, cx: Cx, ty: Val, values: &[(Atom, Int)], it: &Refusal) -> Box<No> {
    fn for_words<T>(&mut self, work: impl FnOnce(&mut Tc) -> Option<T>) -> Option<T> {
    fn kind_of(&mut self, cx: Cx, head: Val) -> Option<Part> {
    fn last_bound(&mut self, cx: Cx) -> Part {
    fn part(&mut self) -> [Part; 2] {
    fn reading(&mut self, cx: Cx, it: &Refusal) -> Part {
    fn says(&self, cx: Cx, v: Val) -> Part {
    fn under_names(&self, cx: Cx, v: Val) -> Part {
    fn untied(&mut self, cx: Cx, values: &[(Atom, Int)], all: &[Atom]) -> Option<Part> {
    fn way(&mut self, way: &[Step]) -> Part {
    fn what_it_is(&mut self, cx: Cx, head: Val) -> (Part, Option<u32>) {
    it.map_or(Part::Absent, part)
    let (code, ty) = ("omega-goal-is-not-determined", tc.without_lets(tc.cx, ty));
    let (form, most) = match stop {
    let code = "omega-built-what-the-kernel-refuses";
    let mut head = tc.m.force(atom);
    let plain = |d| {
    let told = call.place.part.is_some() && way.len() <= PARTS as usize;
    let ty = tc.m.force(ty);
    let ty = tc.type_in(cx, on)?;
    let View::Elim(_, on, ..) = tc.m.view(head) else {
    let way = call.place.way.clone();
    let way = call.way(if told { &way } else { &[] });
    matches!(tc.m.view(ty), View::Data(d, ..) if plain(d)).then_some(on)
    no(Class::BoundMet, TOO_MANY_PARTS, tc.at)
    no(Class::KernelRefusedWhatWasBuilt, code, tc.at).with("refusal", Part::Kernel(cx, proof, ty))
    no.with("@more", Part::Form(code, fields))
    No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at)
    No::new(Kind::TacticRefused, class, code, at)
    open: antt_values::Opening,
    Part::Form("omega-solving", vec![("way", way)])
    Part::Form(form, vec![("most", number(most))])
    Part::Number(n as i128)
    pub fn did_not_enter(&mut self, no: Box<No>) -> Box<No> {
    pub fn entry_not_read(&mut self, k: usize) -> Box<No> {
    pub fn flag(&mut self, items: &[usize]) -> Option<Val> {
    pub fn not_read(&mut self, cx: Cx, ty: Val) -> Box<No> {
    pub fn refusal(&mut self, cx: Cx, ty: Val, it: Refusal) -> Box<No> {
    tc: &mut Tc,
    while let View::App(f, _) = tc.m.view(head) {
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
    };
    };
    };
) -> Box<No> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Refusals and advice. Nothing is read back here: the parts are written out if the refusal is heard.
/// For a call that breaks off: the part in hand, unless the way to it is long.
/// How many atoms and premises are shown, and how many bytes of each.
/// The nodes of a goal with no atom that is shown, and the steps of a look for advice.
/// What the atom takes apart, if that is of a type whose constructors have no fields.
const A_LOOK: u64 = 20_000;
const BYTES: u32 = 300;
const SHORT: u64 = 64;
const SHOWN: [usize; 2] = [8, 3];
fn bound(stop: Stop, [splits, cases]: [&'static str; 2]) -> Part {
fn chooses(tc: &mut Tc, cx: Cx, atom: Val) -> Option<Val> {
fn maybe<T>(it: Option<T>, part: impl FnOnce(T) -> Part) -> Part {
fn more(no: Box<No>, code: &'static str, fields: Fields) -> Box<No> {
fn number(n: usize) -> Part {
impl Call<'_, '_, '_> {
pub const NOT_READ: &str = "omega-goal-is-not-read";
pub const TOO_MANY_PARTS: &str = "omega-goal-has-too-many-parts";
pub fn doing(call: &mut Call) -> Part {
pub fn ill_typed(tc: &Tc, cx: Cx, proof: Tm, ty: Val) -> Box<No> {
pub fn no(class: Class, code: &'static str, at: Place) -> Box<No> {
pub fn not_determined(
pub fn too_many_parts(tc: &Tc) -> Box<No> {
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_values::{Cx, Machine, Tag, Tm, Val, View};
use crate::fields::{self, Missed};
use crate::int::Int;
use crate::matcher::Frame;
use crate::no::{Class, Fields, No, Part};
use crate::tc::Tc;
use super::atoms::Is;
use super::Call;
use super::goal::{PARTS, Step};
use super::kit::K;
use super::lemmas::{GROWN, TAKEN, TRIED};
use super::means::{Ended, PAST, Refusal};
use super::read::{Atom, MONOMIALS};
use super::solve::Stop;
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
