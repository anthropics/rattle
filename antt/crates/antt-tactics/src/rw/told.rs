
































                    .then_some(("taken", Part::Val(tc.cx, path.from))),
                    _ => tc.note(at, code, fields),
                    _ if code.is_empty() => {}
                    Remark::Advice => no.fields.push(("@more", Part::Form(code, fields))),
                "rw-no-occurrence-of-the-endpoint",
                && Look::new(tc, self.whole, sought, &self.list.opened).serves(tc)
                ("all", number(found.out.count)),
                ("all", number(found.out.count)),
                ("aside", self.left_unsearched(found)),
                ("it", Part::Word(if left == 1 { "it" } else { "them" })),
                ("left", number(left)),
                ("left", number(left)),
                ("looked", Part::List(looked.collect())),
                ("motive", Part::Clipped(Part::plain(motive).into(), 4_000)),
                ("places", Part::List(found.skipped.clone())),
                ("stand", self.stand(found)),
                ("steps", number(steps)),
                ("untested", number(found.untyped)),
                .extend(besides.map(|it| ("@more", Part::Form(it.0, it.1))));
                .with("@more", found.says_if_cut())
                .with("@more", super::one_more(cx, self.whole, path.from))
                .with("@vain", Part::Val(cx, self.whole))
                args.last_chunk::<2>().map_or(Vec::new(), Vec::from)
                false => "rw-unfolded-a-call",
                Kind::RewriteNoOccurrence,
                match is {
                path.chosen
                return Ok(());
                return true;
                self.by_its_way(k),
                self.by_its_way(k),
                self.whole = it;
                self.whole_in_words(),
                self.whole_in_words(),
                true => "rw-went-into-cases",
                }
            !path.stands_in_its_other_end(tc)
            !states_a_path(tc, d) && look.opening(&opened).finds(tc)
            && k + 1 == self.list.equations.len()
            && let Some(Some(n)) = tc.for_a_note(FOR_WORDS, plainly)
            && tc.for_a_note(IN_THE_CASES, again) == Some(true)
            ("all", number(found.out.count)),
            ("endpoint", Part::Val(cx, path.from)),
            ("gave_up", Part::Flag(gave_up)),
            ("left_as_they_stand", number(found.skipped.len() as u64)),
            ("left_unsearched", self.left_unsearched(found)),
            ("looked_inside", Part::List(looked.collect())),
            ("looked_inside_in_all", number(exposed.len() as u64)),
            ("not_tested", number(found.untyped)),
            ("occurrences", number(found.out.count)),
            ("path", crate::rules::quoted(self.list.equations[k].text)),
            ("places", Part::List(found.out.occurrences.clone())),
            ("refusal", Part::Kernel(start, body, Val::NONE)),
            ("rewrites", rewrites(self.at_h)),
            ("said_of_those", self.left_unsearched(found)),
            ("side", Part::Word(side)),
            ("side", Part::Word(side)),
            ("tactic", Part::Word(self.tactic)),
            ("where_they_stand", self.stand(found)),
            ("whole", Part::Val(cx, self.whole)),
            (_, (f, args)) if terms.def(f).is_some() => {
            (No::new(kind, Class::NothingFound, code, tc.at).with("what", Part::Row(what)))
            (Node::Ext(1, _, faces), _) => Vec::from_iter(faces.iter().map(|it| it[1])),
            );
            );
            .about(open)
            .not_determined(code, tc.at, (tc.cx, whole, self.in_words()), open)
            .with("an_end_is_open", Part::Flag(an_end)))
            .with("motive", Part::Row(motive))
            .with("refusal", refusal)
            ]
            ]
            ];
            _ => Vec::new(),
            Err(open) => open,
            false => "the goal",
            false => "WritingTheArrow",
            false => tc.later.push((Remark::Later, (tc.at, code, fields))),
            fields.extend(
            fields.push(("rewrote", number(found.out.count - left)));
            for (is, (at, code, fields)) in std::mem::take(&mut tc.later) {
            if tc.m.terms.head_of(t) == tc.m.shift(head, under) && t == tc.m.shift(from, under) {
            let (kind, code) = (
            let arrow = Part::Word(if equation.back { "← " } else { "" });
            let besides = call.list.besides(tc);
            let code = match it.left == 0 && n < out.count {
            let fields = vec![
            let fields = vec![self.whole_in_words(), ("place", place.clone())];
            let kids = tc.m.terms.kids(t).map(|(kid, more)| (kid, under + more));
            let looked = found.out.exposed.iter().map(|d| Part::Ref(d.0));
            let motive = Part::Tm(tc.cx, tc.m.out().lam(x, Binder::Term, body));
            let mut fields = vec![("arrow", arrow), entry(equation.text)];
            let opened = Vec::from_iter([d].into_iter().chain(tc.holder(d)));
            let sought = (path.from, path.at);
            let what = [what, &[("the_other_endpoint_occurs", other)][..]].concat();
            let x = tc.m.name("x");
            no.fields
            Ok(it) => {
            return false;
            return Ok(());
            return plain;
            return;
            self.advises(tc, "rw-list-it-once-more", fields);
            self.advises(tc, "rw-took-it-as-written", vec![entry(equation.text)]);
            self.advises_on(tc, k, path, (it, body));
            self.by_its_way(k),
            self.remarks(tc, "rw-went-into-a-record", fields);
            self.remarks(tc, code, Vec::new());
            self.whole_in_words(),
            tc.later.push((Remark::Later, (tc.at, "", Vec::new())));
            tc.note(tc.at, "rw-left-records-whole", Vec::new());
            tc.note(tc.at, "rw-left-some-occurrences", fields);
            tc.note(tc.at, "rw-left-unsearched", fields);
            tc.note(tc.at, "tactic-kept-the-calls", Vec::new());
            todo.extend(kids.filter(|&it| seen.insert(it)));
            true => "DroppingTheArrow",
            true => "the hypothesis's type",
            true => tc.note(tc.at, code, fields),
            vec![
            vec![
            }
            }
            }
            }
            };
        &self,
        &self,
        &self,
        &self,
        (!found.skipped.is_empty() || found.untyped > 0).then(|| {
        ("tactic", Part::Word(tactic))
        ("whole", Part::Word(self.in_words()))
        (cx, shown, what): (Cx, Val, &'static str),
        (if other { turned } else { plain }).with("@shut", Part::List(shut))
        (it, body): (&Family, Tm),
        (self.unsearched(found)).map_or(Part::Absent, |it| Part::Form("left-unsearched", it))
        (start, body): (Cx, Tm),
        // (it goes by how the type is written: a relation's last two arguments are its ends)
        ]
        ]);
        ]);
        ];
        ];
        at: Place,
        call.advises(tc, "rw-found-for-a-recursive-call", Vec::new());
        code: &'static str,
        Err(self
        false
        false => "TheGoal",
        found: &Found,
        found: &Found,
        gave_up: bool,
        if !it.look.target.held
        if !std::mem::take(&mut self.may_be_open) || tc.m.first_open(whole).is_none() {
        if kept.is_empty() && !other || !tc.is_the_last_run() {
        if left > 0 {
        if let (Some(place), 0) = (&out.in_a_whole_record, it.left) {
        if let Some(mut fields) = self.unsearched(found) {
        if no.class != Class::Kept {
        if path.found && tc.for_a_note(IN_THE_CASES, computed) == Some(true) {
        if self.at_h {
        if self.has_a_rest
        if target.held {
        if target.only == Some(Turn::Whole) {
        if tc.advises() {
        k: usize,
        k: usize,
        kept.retain(|&d| alone && tc.unfolds_here(d));
        kept.retain(|&d| {
        let (cx, exposed) = (tc.cx, &found.out.exposed);
        let (found, target, left) = (&it.found, it.look.target, it.left);
        let (from, x) = (tc.without_lets(tc.cx, self.from), tc.cx.depth - 1 - l);
        let (kind, code) = (Kind::RewriteMotiveIllTyped, "rw-motive-is-ill-typed");
        let (mut todo, mut seen) = (vec![(to, 0)], Set::default());
        let (out, equation) = (&it.found.out, &self.list.equations[k]);
        let (plain, turned) = (no(&what, Part::Absent), no(&what, self.turned(k)));
        let (whole, code) = (self.whole, "rw-what-it-rewrites-is-not-determined");
        let (written, terms) = (tc.m.quote(tc.cx, whole), tc.m.terms);
        let [from, to] = [self.from, self.to].map(|it| tc.m.quote_at(tc.cx, it, self.at));
        let again = |tc: &mut Tc| {
        let alone = self.list.equations.len() == 1;
        let an_end = (ends.iter()).any(|&t| as_a_blank(tc, terms.head_of(t)).is_some_and(is_open));
        let by = match it.back {
        let computed = |tc: &mut Tc| tc.has_computed(path.from, 2);
        let ends = match (terms.node(written), terms.applied(written)) {
        let fields = vec![
        let fields = vec![
        let head = tc.m.terms.head_of(from);
        let is_open = |b: BlankId| is_own(tc, b) || !self.list.is_a_hole(tc, b);
        let it = &self.list.equations[k];
        let looked = exposed.iter().take(5).map(|d| Part::Ref(d.0));
        let mut kept = Vec::from_iter(found.out.kept.iter().copied().take(4));
        let mut motive = self.who();
        let mut no = No::new(kind, class, code, at);
        let mut what = self.who();
        let no = |what: &Fields, other: Part| {
        let open = match tc.determined(tc.cx, whole) {
        let other = !path.names_its_other_end(tc);
        let other = other && Look::new(tc, self.whole, (path.to, path.at), &look.opened).finds(tc);
        let plainly = |tc: &mut Tc| it.look.search(tc).in_plain_sight(tc, body);
        let refusal = Part::Open(Part::Val(cx, shown).into(), what);
        let search = |tc: &mut Tc| tc.a_later_step(FOR_WORDS, |tc| self.search(tc).run(tc));
        let shut = kept.into_iter().map(|d| Part::Ref(d.0)).collect();
        let side = if path.right { "Right" } else { "Left" };
        let side = if self.goes_back(k) { "right" } else { "left" };
        let tactic = if self.goes_back(k) { "rw⁻¹" } else { "rw" };
        let to = tc.fold(self.to);
        let View::Var(l) = tc.m.view(to) else {
        look: &Look,
        match self.at_h {
        match self.at_h {
        matches!(tc.for_words(search), Some(Ok(Found { body: Some(_), .. })))
        motive.extend([
        no
        no
        no.fields = self.who();
        No::new(kind, Class::KernelRefusedWhatWasBuilt, code, tc.at)
        open: Result<BlankId, u32>,
        Part::Form("rw", fields)
        Part::Form("where-occurrences-stand", fields)
        Part::Row(vec![entry(it.text), ("by", Part::Word(by))])
        path: &Path,
        path: &Path,
        self.found = tc.advises() && noted.terms.iter().any(|it| tc.has_fields(it.1));
        self.list.equations[k].back != self.inverse
        self.no(Kind::RewriteUndetermined, Class::NotDeterminedYet, code, at)
        self.target.late = false;
        steps: u64,
        tc.give_units();
        tc.has_refused(&plain);
        tc.hover("rw", |tc| {
        tc.later.push((Remark::Advice, (tc.at, code, fields)));
        tc.m.terms.mentions(from, x, x + 1)
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &Tc,
        true => "TheTypeOfAHypothesis",
        vec![
        what.extend([
        while let Some((t, under)) = todo.pop() {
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
        }
        }
        }
        }
        } else if self.at_h {
        })
        });
        });
        };
        };
        };
        };
        };
        };
    ("entry", crate::rules::quoted(text))
    ) -> Box<No> {
    ) -> Box<No> {
    ) -> Box<No> {
    ) {
    /// `shown`: the value in which `open` stands; `what`: what the message calls it.
    /// A note beside such a refusal. Nothing follows inside `L at h`, so there it is told at once.
    /// Advice to add if the last term or a later equation is refused.
    /// Equation `k` has its right side rewritten.
    /// For `Tc::doing`, while a side of equation `k` is sought.
    /// For words: whether a quick search finds the term. No, if that takes too long to tell.
    /// Refuses what is to be rewritten, if something in it is open.
    /// Sets `found` from the notes of the place that was taken.
    /// The edit that reverses equation `k`: an arrow more, or one less.
    /// The end that is rewritten is written in the other one.
    /// The notes on the family that serves equation `k`, the hover, and what is told if the rest is refused. `self.whole` is what it has left.
    /// The other end is a variable, which the end that is rewritten names.
    /// The tactic that takes an unmarked equation the way in which equation `k` is taken.
    /// The two fields with which most refusals begin.
    /// What is rewritten, as a sentence calls it.
    ends == Some(End::Path)
    fn advises_on(&self, tc: &mut Tc, k: usize, path: &Path, (it, body): (&Family, Tm)) {
    fn by_its_way(&self, k: usize) -> (&'static str, Part) {
    fn finds(mut self, tc: &mut Tc) -> bool {
    fn left_unsearched(&self, found: &Found) -> Part {
    fn remarks(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
    fn stand(&self, found: &Found) -> Part {
    fn stands_in_its_other_end(&self, tc: &mut Tc) -> bool {
    fn unsearched(&self, found: &Found) -> Option<Fields> {
    fn whole_in_words(&self) -> (&'static str, Part) {
    if made.is_ok() && call.has_a_rest && blanks.any(|it| it.1 == For::Recursion) {
    let ends = tc.for_a_note(IN_THE_CASES, |tc| tc.ends_in(tc.cx, ty));
    let level = |j| tc.m.level_param(tc.first_pattern + j);
    let levels = Vec::from_iter((0..own).map(level));
    let lv = Lenv::new(tc.m.levels(&levels), tc.cx.held());
    let made = made.and_then(|made| call.list.ends(tc).map(|()| made));
    let mut blanks = call.list.equations.iter().flat_map(|it| &it.entry.blanks);
    let own = tc.m.levels_of(d);
    let ty = tc.m.def_type(d, lv);
    made.map_err(|mut no| {
    Part::Number(n.into().into())
    Part::Word(match of_a_hypothesis {
    pub fn advises(&self, tc: &mut Tc, code: &'static str, fields: Fields) {
    pub fn doing(&self, k: usize) -> Part {
    pub fn goes_back(&self, k: usize) -> bool {
    pub fn ill_typed(
    pub fn in_words(&self) -> &'static str {
    pub fn is_determined(&mut self, tc: &mut Tc) -> Res {
    pub fn names_its_other_end(&self, tc: &mut Tc) -> bool {
    pub fn no(&self, kind: Kind, class: Class, code: &'static str, at: Place) -> Box<No> {
    pub fn no_occurrence(
    pub fn not_determined(
    pub fn tells_of(
    pub fn turned(&self, k: usize) -> Part {
    pub fn was_found(&mut self, tc: &mut Tc, noted: &Binds) {
    pub fn who(&self) -> Fields {
    tc.stands.tried || tc.stands.in_a_try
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
    }
    })
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The words that the parts of `rw` share, the refusals and notes of a family, and what a call says when it ends.
/// Marks a refusal at which `first_of` stops.
/// The answer, with what is told of the list beside it. A refusal of the call's own carries what was kept for a refusal of its rest.
/// The call, or the text around it, may be given up for another.
/// The field that quotes an entry.
/// The steps of one search that serves words alone.
/// Whether the definition's type ends in a path, so that its name in a list would be an equation.
fn number(n: impl Into<u64>) -> Part {
fn states_a_path(tc: &mut Tc, d: DefId) -> bool {
impl Call {
impl Look {
impl Path {
pub const FOR_WORDS: u64 = 1_000_000;
pub const STANDS: u8 = antt_tree::call::No::STANDS;
pub fn at_the_end(tc: &mut Tc, call: &mut Call, made: Res<Made>) -> Res<Made> {
pub fn entry(text: TmId) -> (&'static str, Part) {
pub fn is_tried(tc: &Tc) -> bool {
pub fn rewrites(of_a_hypothesis: bool) -> Part {
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::{Binder, BlankId, Cx, DefId, Lenv, Node, Set, Tm, Val, View};
use crate::iff::{Converses, End};
use crate::matcher::Binds;
use crate::motive::{Found, Turn};
use crate::no::{Class, Fields, Part};
use crate::walk::IN_THE_CASES;
use crate::{Made, No, Res, Tc};
use super::Call;
use super::family::{Family, Look};
use super::open::{as_a_blank, is_own};
use super::path::Path;
}
}
}
}
}
}
}
}
}
