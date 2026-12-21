// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic from outside this crate gets what antt's own tactics get. This file is a crate of its own, so
//! that it compiles shows that what it names is public: the task's handle, its machine, and refusals as data.

use std::sync::Arc;

use antt_elab::elab::error::ElabError;
use antt_elab::hash::Map;
use antt_elab::matter::clauses::Undetermined;
use antt_elab::matter::reason::Reason;
use antt_elab::matter::{Class, Data, HeldMessage, Matter, Quoted, ShownTerm, Worded, Wording};
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
use antt_elab::tactic::on_values::{self as v, Made, No, Part};
use antt_elab::tactic::{At, Draft, Mode, Place, Shape, Tactic};
use antt_elab::tactic::{Kind, Reads, Runs};

antt_elab::shaped! {
/// What `first` finds: its failures as data. After each code stand the kind of the error that is made of it, and what sort of failure it is.
pub enum Failure of a tactic {
    /// No entry of the list can be tried: each is the name of something that is no plain constant.
    NothingToTry = "first-nothing-to-try" in TacticRefused, CallIllFormed,
    /// No entry has the goal's type.
    NoEntryFits = "first-no-entry-fits" in TacticRefused, NothingFound {
        goal: ShownTerm,
        tried: Vec<Tried>,
    },
    /// An entry is not determined yet, so no kernel can be asked for its type. The elaborator's own refusal says which unknown is open.
    EntryNotDetermined = "first-entry-not-determined" in TacticRefused, NotDeterminedYet {
        entry: Quoted,
        refusal: HeldMessage,
    },
}
}

antt_elab::shaped! {
/// An entry that was tried, with the type that the kernel found for it. (A row of a list is a struct: no tuple is a datum.)
pub struct Tried {
    pub written: Quoted,
    pub read_as: ReadAs,
    pub its_type: ShownTerm,
}
}

antt_elab::shaped! {
/// How `first` read an entry. (One of a few things is a small enum.)
pub enum ReadAs {
    /// the bare name of a definition
    AName,
    /// a term, which it elaborated
    ATerm,
}
}

impl Worded for Failure {
    fn word(&self, to: &mut Wording) {
        match self {
            Failure::NothingToTry => {
                to.words("`first`: no entry of the list can be tried")
                    .advice()
                    .words("list a term, or the name of a definition with no level parameter");
            }
            Failure::EntryNotDetermined { entry, refusal } => {
                to.words("`first` cannot try `")
                    .quoted(entry)
                    .words("` yet: ")
                    .held(refusal);
            }
            Failure::NoEntryFits { goal, .. } => {
                to.words("`first`: no entry has the type `")
                    .term(goal)
                    .words("`");
            }
        }
    }
}

/// `first L`: the first entry of `L` whose type the kernel finds equal to the goal. An entry is a term, the bare name of a
/// definition with no level parameter. (It knows nothing of sets: where a set's name is written it is given the members.)
struct First;

impl Tactic for First {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::Code {
            subjects: &[],
            reads: Reads::Applied,
            matches: true,
            leaves_unread: true,
        })
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, goal, at) = (tc.cx, tc.goal, tc.at);
        let says = [
            (
                "what",
                Part::Word("which entry of `first`'s list has the goal's type"),
            ),
            (
                "about",
                Part::Word("`first` asks the kernel for the type of each entry in turn"),
            ),
        ];
        tc.doing = Part::Form("in-words", says.into());
        let mut candidates = Vec::new();
        for entry in given.list.iter().flatten() {
            let quoted = Part::Clipped(Part::Text(entry.text).into(), 60);
            match &entry.is {
                v::Is::Name(heads) => {
                    let plain = heads.first().filter(|it| {
                        tc.own_levels(it) == 0 && it.args.is_empty() && it.levels.is_empty()
                    });
                    let constant = plain.and_then(|it| Some((tc.definition(it)?.0, it.item)));
                    candidates.extend(constant.map(|(d, item)| {
                        (
                            tc.def(d, &[]),
                            Part::Item(item),
                            quoted,
                            Draft::<ReadAs>::AName,
                        )
                    }));
                }
                v::Is::Term(it) | v::Is::Where(it, _) => {
                    let it = tc.opened(it);
                    if let Some(open) = tc.m.first_in_term(it.term) {
                        let refusal = Part::Open(Part::Tm(cx, it.term).into(), "this entry");
                        let no = Draft::<Failure>::EntryNotDetermined {
                            entry: quoted,
                            refusal,
                        };
                        return Err(no.at(entry.at).about(open));
                    }
                    tc.dropped(entry.text, it.term, it.ty);
                    candidates.push((
                        it.term,
                        Part::Text(entry.text),
                        quoted,
                        Draft::<ReadAs>::ATerm,
                    ));
                }
            }
        }
        if candidates.is_empty() {
            return Err(Draft::<Failure>::NothingToTry.at(at));
        }
        let mut tried = Vec::new();
        for (tm, name, written, read_as) in candidates {
            let ty = tc.infer(cx, tm).expect("it was read");
            if tc.m.conv_ty(cx.depth as usize, ty, goal) {
                tc.note(at, "`first` took `{name}`", vec![("name", name)]);
                tc.hover("`first`: {it}", |_| vec![("it", Part::Tm(cx, tm))]);
                return Ok(Made::of(tm));
            }
            let its_type = Part::Clipped(Part::Val(cx, ty).into(), 60);
            tried.push(
                Draft::<Tried> {
                    written,
                    read_as: read_as.part(),
                    its_type,
                }
                .part(),
            );
        }
        Err(Draft::<Failure>::NoEntryFits {
            goal: Part::Val(cx, goal),
            tried: Part::List(tried),
        }
        .at(at))
    }
    fn finding(
        &self,
        code: &str,
        fields: &[(String, antt_elab::matter::Part)],
        by: &mut dyn antt_elab::matter::Makes,
        at: At,
    ) -> Option<ElabError> {
        assert_eq!(
            (by.can_write("M.yes").as_deref(), by.can_write("N.yes")),
            (Some("yes"), None)
        );
        Some(at.found(antt_elab::matter::of_code::<Failure>(
            Failure::VARIANTS,
            code,
            fields,
            by,
        )?))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::List],
            mode: Mode::Check,
            shown: "L",
        }]
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L` that has the goal's type"
    }
}

/// `via e`: an unknown of the goal's type, solved by `e`.
struct Via;

impl Tactic for Via {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (blank, unknown, value) = tc.blank(tc.goal, tc.at);
        assert!(tc.m.solution(blank).is_none());
        let e = tc.checked(given.rests[0], tc.goal)?;
        let e = tc.m.eval_in(tc.cx.env, e);
        // (it does not hold while it waits for what is open outside the call, and then the call gives no term)
        _ = tc.unify(Some(tc.goal), value, e);
        Ok(Made::of(unknown))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term],
            mode: Mode::Check,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`, by way of an unknown"
    }
}

/// `assumption`: the innermost variable of the context whose type the kernel finds equal to the goal.
struct Assumption;

impl Tactic for Assumption {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, _) = (tc.cx, given);
        let (first, second) = (tc.rigid(tc.goal).0, tc.rigid(tc.goal).0);
        assert!(cx.depth < first && first < second);
        let fits = |&l: &u32| {
            let ty = tc.m.type_at(cx, l);
            tc.m.first_open(ty).is_none() && tc.m.conv_ty(cx.depth as usize, ty, tc.goal)
        };
        match (0..cx.depth).rev().find(fits) {
            Some(l) => Ok(Made::of(tc.var(cx, l))),
            None => Err(No::in_words(tc.at, "no variable has the goal's type")),
        }
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[],
            mode: Mode::Check,
            shown: "",
        }]
    }
    fn summary(&self) -> &'static str {
        "the innermost variable that has the goal's type"
    }
}

/// `then`: antt's `cc`, and after its no another of antt's tactics.
struct Then(fn(&mut v::Tc<'_, '_>, v::Given) -> v::Res<Made>);

impl Tactic for Then {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, _: v::Given) -> v::Res<Made> {
        tc.options = v::ours::OF_SEARCH.into();
        v::ours::cc(tc, v::Given::default()).or_else(|_| self.0(tc, v::Given::default()))
    }
    fn shapes(&self) -> &'static [Shape] {
        Assumption.shapes()
    }
    fn summary(&self) -> &'static str {
        "`cc`, or else another"
    }
}

/// `same e`: `e`, with the type that it states.
struct Same;

impl Tactic for Same {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        Ok(Made {
            term: given.subjects[0].term,
            ty: Some(ty),
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term],
            mode: Mode::Synth,
            shown: "e",
        }]
    }
    fn summary(&self) -> &'static str {
        "`e`"
    }
}

antt_elab::shaped! {
/// What `function` finds.
pub enum NoFunction of a tactic {
    /// The term's type is no function type.
    OfAnotherType = "function-of-another-type" in TacticRefused, CallIllFormed { its_type: ShownTerm, whose: Reason },
    /// The term's type is an open unknown.
    OfAnUnknownType = "function-of-an-unknown-type" in TacticRefused, NotDeterminedYet { its_type: Box<Undetermined> },
}
}

impl Worded for NoFunction {
    fn word(&self, to: &mut Wording) {
        match self {
            NoFunction::OfAnotherType { its_type, whose } => {
                to.words("`function`: this has the type `").term(its_type);
                to.words("`").clause(whose);
            }
            NoFunction::OfAnUnknownType { its_type } => {
                to.words("`function`: the type of this is not known yet");
                its_type.which_it_is(to);
                its_type.or_else(to);
                to.words("state it");
            }
        }
    }
}

/// `function e`: `e`, if its type is a function type.
struct Function;

impl Tactic for Function {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let head = tc.m.force(ty);
        let its_type = Part::Val(tc.cx, ty);
        match (tc.m.view(head), tc.m.blocker(head)) {
            (v::values::View::Pi(..), _) => Ok(Made {
                term: given.subjects[0].term,
                ty: Some(ty),
            }),
            (_, Some(open)) => Err(Draft::<NoFunction>::OfAnUnknownType { its_type }
                .at(tc.at)
                .about(Ok(open))),
            _ => Err(Draft::<NoFunction>::OfAnotherType {
                whose: its_type.clone(),
                its_type,
            }
            .at(tc.at)),
        }
    }
    fn finding(
        &self,
        code: &str,
        fields: &[(String, antt_elab::matter::Part)],
        by: &mut dyn antt_elab::matter::Makes,
        at: At,
    ) -> Option<ElabError> {
        Some(at.found(antt_elab::matter::of_code::<NoFunction>(
            NoFunction::VARIANTS,
            code,
            fields,
            by,
        )?))
    }
    fn shapes(&self) -> &'static [Shape] {
        Same.shapes()
    }
    fn summary(&self) -> &'static str {
        "`e`, which must be a function"
    }
}

/// `pick L`: the first entry of `L`, checked against the goal; `never L` looks at nothing and finds nothing.
struct Pick(bool);

impl Tactic for Pick {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        if !self.0 {
            return Err(No::new(
                Kind::TacticRefused,
                v::Class::NothingFound,
                "never",
                tc.at,
            ));
        }
        let text = given.list.iter().flatten().next().expect("an entry").text;
        Ok(Made::of(tc.checked(text, tc.goal)?))
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L`"
    }
}

/// `leave L`: as `pick L`, and the other entries are not read.
struct Leave;

impl Tactic for Leave {
    fn runs(&self) -> Option<Runs> {
        let (reads, matches, leaves_unread) = (antt_elab::tactic::Reads::OnDemand, false, true);
        Some(Runs::Code {
            subjects: &[],
            reads,
            matches,
            leaves_unread,
        })
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        Pick(true).answer(tc, given)
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L`"
    }
}

/// `orelse a b`: `a`, or `b` if a call in `a` finds nothing.
struct OrElse;

impl Tactic for OrElse {
    fn runs(&self) -> Option<Runs> {
        Some(Runs::OrElse)
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term, Place::Term],
            mode: Mode::Check,
            shown: "a b",
        }]
    }
    fn summary(&self) -> &'static str {
        "`a`, or else `b`"
    }
}

/// `like e`: `e` is checked at the type of the last variable but one, and the last is the term.
struct Like;

impl Tactic for Like {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let (cx, last) = (tc.cx, tc.cx.depth - 1);
        let ty = tc.m.type_at(cx, last - 1);
        tc.checked(given.rests[0], ty)?;
        Ok(Made::of(tc.var(cx, last)))
    }
    fn shapes(&self) -> &'static [Shape] {
        Via.shapes()
    }
    fn summary(&self) -> &'static str {
        "the innermost variable"
    }
}

/// What is made of a last term `e` that is asked at the type of `a`: `stated a e` is `e` with that type, `bare a e` is `e` at the
/// goal, and `twice a e` is its first part twice.
enum Last {
    Stated,
    Bare,
    Twice,
}

impl Tactic for Last {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true, false]])
    }
    fn sees_all(&self) -> bool {
        false
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let term = tc.rest(given.rests[0], Some(ty));
        Ok(match self {
            Last::Stated => Made { term, ty: Some(ty) },
            Last::Bare => Made::of(term),
            Last::Twice => {
                let head = tc.m.former(ty);
                let (labels, zero) = (tc.m.labels(head), tc.m.out().position(0));
                let first = tc.mk(v::values::Node::Proj(term, zero));
                Made::of(tc.mk(v::values::Node::Rec(labels, &[first, first])))
            }
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        const PLACES: &[Place] = &[Place::Term, Place::Term];
        match self {
            Last::Stated => &[Shape {
                places: PLACES,
                mode: Mode::Synth,
                shown: "a e",
            }],
            _ => &[Shape {
                places: PLACES,
                mode: Mode::Check,
                shown: "a e",
            }],
        }
    }
    fn summary(&self) -> &'static str {
        "`e`, or a part of it"
    }
}

/// `value e`: the value of `e`, read back, with the type that `e` states.
struct Value;

impl Tactic for Value {
    fn runs(&self) -> Option<Runs> {
        Runs::asking(&[&[true]])
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let [it, ty] =
            [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
        Ok(Made {
            term: tc.m.quote_at(tc.cx, it, ty),
            ty: Some(ty),
        })
    }
    fn shapes(&self) -> &'static [Shape] {
        Same.shapes()
    }
    fn summary(&self) -> &'static str {
        "the value of `e`"
    }
}

/// `fits L`: the first entry of `L` that `tc.check` takes at the goal; `spelled L` asks by spelling, after `fits` was broken off and has then asked;
/// `cut L` is `fits L` after work by spelling that was broken off.
enum Fits {
    Plain,
    Spelled,
    Cut,
}

impl Tactic for Fits {
    fn runs(&self) -> Option<Runs> {
        First.runs()
    }
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
        let mut all = Vec::new();
        for entry in given.list.iter().flatten() {
            if let v::Is::Term(it) = &entry.is {
                let it = tc.opened(it);
                tc.dropped(entry.text, it.term, it.ty);
                all.push(it.term);
            }
        }
        let first =
            |tc: &mut v::Tc| (all.iter()).position(|&t| tc.check(tc.cx, t, tc.goal).is_ok());
        let endless = |tc: &mut v::Tc| loop {
            tc.m.meter.tick(1);
        };
        let found = match self {
            Fits::Plain => first(tc),
            Fits::Spelled => match tc.within(0, first) {
                None => first(tc).and(tc.by_spelling(first)),
                Some(_) => None,
            },
            Fits::Cut => (tc.within(10, |tc| tc.by_spelling(endless))).or_else(|| first(tc)),
        };
        let k = found.ok_or_else(|| No::in_words(tc.at, "no entry fits"))?;
        tc.note(tc.at, "entry {k}", vec![("k", Part::Number(k as i128))]);
        Ok(Made::of(all[k]))
    }
    fn shapes(&self) -> &'static [Shape] {
        First.shapes()
    }
    fn summary(&self) -> &'static str {
        "the first entry of `L` that checks"
    }
}

struct Host;

impl Plugin for Host {
    fn root(&self) -> &str {
        "Host"
    }
    fn describe(&self) -> String {
        "a plug-in whose tactics take the handle apart".into()
    }
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
        Some(antt_elab::session::Child::among(["Host.Tactics"], name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        match name {
            "Host.Tactics" => Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module {name}")),
        }
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let named = |name: &str, code: Arc<dyn Tactic>| NamedTactic {
            name: name.into(),
            code,
        };
        match name {
            "Host.Tactics" => vec![
                named("first", Arc::new(First)),
                named("via", Arc::new(Via)),
                named("assumption", Arc::new(Assumption)),
                named("same", Arc::new(Same)),
                named("function", Arc::new(Function)),
                named("like", Arc::new(Like)),
                named("orelse", Arc::new(OrElse)),
                named("pick", Arc::new(Pick(true))),
                named("never", Arc::new(Pick(false))),
                named("leave", Arc::new(Leave)),
                named("stated", Arc::new(Last::Stated)),
                named("bare", Arc::new(Last::Bare)),
                named("twice", Arc::new(Last::Twice)),
                named("value", Arc::new(Value)),
                named("fits", Arc::new(Fits::Plain)),
                named("spelled", Arc::new(Fits::Spelled)),
                named("cut", Arc::new(Fits::Cut)),
                named("then_assumption", Arc::new(Then(v::ours::assumption))),
                named("then_search", Arc::new(Then(v::ours::search))),
            ],
            _ => Vec::new(),
        }
    }
    fn build(
        &self,
        _: &Bracket<'_>,
        _: &mut Scope<'_, '_, '_>,
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
    fn format(
        &self,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
    ) -> Result<String, antt_elab::plugin::Refusal> {
        unreachable!("it exports no syntax")
    }
}

const PRE: &str = "\
from Host.Tactics use first, via, assumption, same, function, pick, never, orelse, like, leave, stated, bare, twice, value

data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true false : Bool

one : ℕ
one = suc zero

yes : Bool
yes = true

";

fn check(decls: &str) -> Checked {
    let entry = format!("{PRE}{decls}");
    antt_terms::with_large_stack(move |stack| {
        let plugins = Plugins::new(vec![Arc::new(Host)]).expect("one plug-in");
        // (the plug-in's one module is an empty text, which it does not build)
        let texts = Map::from_iter([("Host.Tactics".to_string(), String::new())]);
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
            .expect("each root is a library");
        check_with(&entry, "M", &mut resolve, CheckOptions::on(stack))
    })
}

/// The first error; empty if all is admitted.
fn said(c: &Checked) -> String {
    if let Some(e) = &c.stopped {
        return e.message.finding();
    }
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .map_or(String::new(), |e| e.message.finding())
}

fn first_error(c: &Checked) -> &ElabError {
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .expect("something is refused")
}

/// What a HOST does with a tactic's failure: whose it is; what sort, without knowing the tactic; the typed enum, if it knows the tactic; the fields by name, if it does not.
fn explained(c: &Checked) {
    let error = first_error(c);
    // (first: the matter still says what the error means, and the words say no more than the data)
    assert!(!error.reclassed());
    assert_eq!(error.message.since(), antt_elab::message::Since::Whole);
    assert!(error.message.added().is_empty());
    let by = (error.message.matter())
        .and_then(Matter::by_a_tactic)
        .expect("a tactic's own finding");
    assert_eq!(by.tactic().map(|t| t.spelled()), Some("first"));
    assert_eq!(by.class(), Class::NothingFound);
    assert_eq!(by.finding().code(), "first-no-entry-fits");
    let Some(Failure::NoEntryFits { goal, tried }) = by.as_a::<Failure>() else {
        panic!("{by:?}")
    };
    assert_eq!(&*goal.print(), "ℕ → ℕ");
    let rows: Vec<(Option<&str>, String)> = (tried.iter())
        .map(|t| (t.written.text(), t.its_type.print().into_text()))
        .collect();
    assert_eq!(
        rows,
        [
            (Some("yes"), "Bool".to_string()),
            (Some("one"), "ℕ".to_string())
        ]
    );
    // a stranger's: each field by its name
    let mut fields = Vec::new();
    by.finding().fields(&mut |name, datum| {
        fields.push((
            name,
            match datum.data() {
                Data::Term(term) => term.print().into_text(),
                // (a row is a struct: its own fields by name, in their turn)
                Data::Many(rows) => (rows.iter())
                    .map(|row| match row.data() {
                        Data::Shaped(row) => {
                            let mut names = Vec::new();
                            row.fields(&mut |name, _| names.push(name));
                            names.join("+")
                        }
                        _ => "no struct".to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(", "),
                _ => "something else".to_string(),
            },
        ));
    });
    assert_eq!(
        fields,
        [
            ("goal", "ℕ → ℕ".to_string()),
            (
                "tried",
                "written+read_as+its_type, written+read_as+its_type".to_string()
            )
        ]
    );
}

#[test]
