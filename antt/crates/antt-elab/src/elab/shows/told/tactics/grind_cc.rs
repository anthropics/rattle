




























                        said.push(m![words(", under `λ "), names, words("`")]);
                    " and `",
                    " holds since ",
                    "` holds ",
                    "at-a-limit" => "no call of `grind_qf` to offer: in the short try that antt makes from what can be written here, it stops at a limit",
                    "not-tried" => "no call of `grind_qf` to offer: antt has not tried one, because `grind` found this proof in its last round of search",
                    "proved" => "no call of `grind_qf` to offer: antt cannot write here all that it would list",
                    .filter(|it| matches!(it, Part::Form(form, _) if form == "ByALaw")),
                    .iter()
                    .rev()
                    _ => "no call of `grind_qf` to offer: in the short try that antt makes, it does not prove the goal from what can be written here",
                    both(&from),
                    both(&sides),
                    crate::message::antt_syntax::parts(it.as_slice())
                    false => "the body of an `abbrev`, with which others compute wherever it unfolds",
                    if j > 0 {
                    if named.is_some() { printed } else { heads(st, true) }
                    its
                    law.in_words(),
                    let fits = |(it, there): &(&(TmId, TmId, String), &TmId)| if whole { alike(ts, it.0, u) } else { !it.2.contains(' ') && alike(ts, **there, u) };
                    let here = on.what_the_text_writes(st, written);
                    let named = size_at_most(ts, printed, left).and_then(|_| on.show_tm_if_named(st, printed, cx.k.lvl().0 - j));
                    let printed = heads(st, false);
                    map_nodes_of_a_graph(ts, st, t, false, &mut |_, under, u| (under == front && (fields || !matches!(ts.get(u), K::Proj(..)))).then(|| marked(u, false))?)
                    names.push(name);
                    on.show_tm_with_texts(st, (written, &here), None, texts.iter().map(|it| (it.1, it.2.as_str().into())).collect())
                    plain = plain.zip(part.clone()).map(|(all, it)| [all, vec![it]].concat());
                    said.push(m![words(". `grind` used `"), Parts::joined(shown, "`, `"), words("`")]);
                    said.push(words(format!(". Instances that are not shown: {more}")));
                    self.t.el.as_written(self.t.back.nodes[text.ix()].1),
                    sides: self.sides(of(fields, "sides"))?,
                    t,
                    texts.iter().zip(&there).find(fits).map(|it| it.0.1)
                    true => "a signature (or in a `data` or `record` declaration, which is all signature)",
                    ts.add(K::I0),
                    }
                " : ",
                ""
                ""
                ". Not all was computed: "
                "a form of a term or a type took more than 50,000 steps to read, and was left out"
                "a side of the goal or of an equation was not computed to its normal form, since computing the sides had taken its 500,000 steps"
                "a term so written was not looked at by the kernel, and so not computed, since that had taken its 1,000,000 steps"
                "a term was not computed to its normal form, since that had taken its 1,000,000 steps"
                "a term's definitions were not opened one at a time, or not to the end, since that had taken its 550,000 steps"
                "after two such types, another took more than 10,000 steps to read, and was left out"
                "putting the constructors that the equations give into the terms was broken off, since that had taken its 250,000 steps"
                "the use of the laws of constructors was broken off, since that had taken its 250,000 steps"
                "{} time(s) {}",
                &**it
                (of(row(it), "text"), self.placed(of(row(it), "term")))
                ));
                *of(row(it), "kept") == Part::Flag(true),
                .as_slice()
                .iter()
                .map(|part| part.with_whole_paths()),
                // (the call stands under the premises that come before its last term)
                ]
                both(&sides)
                entry.text().unwrap_or("…").to_string(),
                equations
                field: self.begun(of(fields, "field"), 120)?.plain(),
                idle.dedup();
                if !names.iter().any(|had| reads(had) == reads(&name)) {
                if !shown.is_empty() {
                if *is_plain == Part::Flag(true) {
                if more > 0 {
                instance: self.begun(of(fields, "instance"), 120)?.plain(),
                let (name, reads) = (self.written(&equations[number(e)]), |it: &Parts| {
                let binders = if j > 0 { m![words("λ "), names, words(". ")] } else { Parts::default() };
                let bodies = std::iter::successors(ty.as_ref().map(|_| t), |t| if let K::Lam(_, body) = ts.get(*t) { Some(body) } else { None });
                let call = if shown.is_empty() { m![words(ground)] } else { m![words(format!("{ground} (")), Parts::joined(shown, ", "), words(")")] };
                let front = bodies.skip(1).count() as u32;
                let ground = on.spelled(crate::session::PRIM_MODULE_NAME, "grind_qf") + if only { " only" } else { "" };
                let heads = |st: &mut Reader<'_, '_>, fields| {
                let its = self.steps(of(row(it), "went_by"), equations);
                let marked = |u, whole| {
                let mut idle = Vec::from_iter(list(of(fields, "entries")).iter().map(|it| format!("`{}`", self.said(it))));
                let mut said = m![words(match word("without") {
                let named = size_at_most(ts, written, left).inspect(|nodes| left -= nodes).and_then(|_| on.show_tm_if_named(st, written, cx.k.lvl().0 - j));
                let part = named.and_then(|_| {
                let part = part.filter(can_be_written).map(Parts::from);
                let place = match *of(fields, "signature") == Part::Flag(true) {
                let steps = if let Part::Number(_, n) = of(fields, "steps") { format!(" steps {n}") } else { String::new() };
                let text = format!("`cc` took no step by {}. Such an entry may still be needed: the proof can pass through the terms in its sides. Check again after removing it", idle.join(", "));
                let there = Vec::from_iter(texts.iter().map(|it| crate::elab::termmap::shifted(ts, it.0, 0, front)));
                let went = self.went_by_in_a_note(of(fields, "went_by"));
                let written = marked(t, true).unwrap_or_else(|| {
                let written = ty.filter(|_| matches!(ts.get(written), K::Lam(..))).map_or(written, |ty| ts.add(K::The(ty.1, written)));
                m![
                m!["← ", names]
                m![words("`"), binders, call, words(steps), words("` in place of this call (in parentheses, if it is an argument) proves the same goal, with no search for lemmas")]
                more += all - shown.len() + shown.len().saturating_sub(24);
                name @ Some(_) => Taken::Hypothesis { name },
                names
                None => Taken::Unnamed {
                number(of(row(it), "rank")) as u32,
                number(of(row(it), "times")),
                said
                self.note(NoteKind::TacticIdleEntry, text);
                self.note(NoteKind::TacticReadByOthers, format!("`cc` stands in {place}, so the proof that it found is part of what others read. It went {went}"));
                shown.extend(bound.into_iter().filter(|_| only));
                shown.extend(part);
                shown.truncate(24);
                Some(term.part().into())
                texts.push((
                what(matter::form_of(of(row(it), "bound")).map_or("", |it| it.0))
                }
                }
                }
                }
                });
                });
                });
                })];
                },
                };
                };
                };
            "`cc` went {went}{}{met}",
            "`grind_qf` brings the type of each hypothesis in reach to its head form. Prove a part of the goal as a lemma of its own, with fewer hypotheses in reach, or list those that the call needs after `only`",
            "`grind` brings the type of each hypothesis in reach to its head form. Prove a part of the goal as a lemma of its own, with fewer hypotheses in reach, or list those that the call needs after `only`",
            "`grind` brings the type of each hypothesis in reach to its head form. Take `arith` out of the list if the search needs no arithmetic, list the hypotheses that it needs after `only`, or prove the goal as a lemma of its own, with fewer hypotheses in reach",
            "`{entry}` leaves a level open, and was taken at 0. For another, write it, as in `lemma {{1}}`"
            "`{entry}` leaves a level open, which is 0 unless a matching term shows the level. For another, write it, as in `lemma {{1}}`"
            "a type nests over 64 deep and was not read: if it is a statement, state it in halves"
            "ALaterType" => {
            "cc-others-read-the-proof" => {
            "cc-took-no-step-by" => {
            "ConstructorsPutIn" => {
            "Field" => Taken::Field {
            "FormsInBetween" => {
            "grind-as-grind-qf" => self.note(NoteKind::Tactic, "`grind` didn't find a value for a field of the goal, so it ran again as `grind_qf`, which may have made up a value or an error. Write the values and the side of each sum, as in `(v, grind L, inl (grind L))`".into()),
            "grind-used" => self.used(fields),
            "grind-used-stopped" => self.note(NoteKind::Tactic, "antt could not finish looking for a call of `grind_qf` that proves this goal, so it offers none".into()),
            "Hypothesis" => match self.written_name(of(fields, "name")) {
            "Instance" => Taken::Instance {
            "it does not choose a side of a sum if one side is data, so write the constructor of the side that you mean around the call, as in `inr grind` for the right side"
            "it opens a truncated hypothesis `h` only if `hlevel` proves that the goal is a proposition, so list a lemma that ends in `IsProp`, or write `∥∥₁_rec (hlevel L) {who} h`"
            "KernelsLook" => {
            "NormalForms" => {
            "OneForm" => {
            "Sides" => {
            "two terms differ in what may be proofs, so list a lemma that says those proofs' type is a proposition, as `le_prop` does of `≤`"
            "whether the goal follows by `grind`, which `search` asks since the list holds `arith`",
            "whether the goal follows from the hypotheses and the listed facts (`grind_qf`)",
            "whether the goal follows from the hypotheses and the listed lemmas (`grind`)",
            && (*kept || text(&it.term).len() + value.len() <= 200)
            && let value = text(&it.value)
            (
            (number(of(fields, "unwritten")), 2_000, Vec::<Parts>::new());
            )
            )
            ),
            .collect();
            .filter(whole)
            .filter_map(|it| self.taken(it))
            .finding()
            .iter()
            .iter()
            .map(|side| Some(self.begun(of(row(it), side), 400)?.in_a_list_of_values()));
            .take(24)
            .to_string()
            .zip(list(of(fields, "types")));
            // (without the entries that name what no text can write)
            0 => Parts::from("by computation alone"),
            0 => String::new(),
            ["left", "right"].map(|side| Some(self.begun(of(row(part), side), 60)?.plain()));
            ]),
            _ => None,
            _ => Parts::default(),
            _ => rest,
            _ => return false,
            _ => Taken::of_part(part, self)?,
            _ => {
            antt_text::readback::hash_the_node(ts, t, &mut h);
            At(self.at),
            At(self.at),
            bounds_met: matter::field(fields, "bounds_met", self)?,
            crate::elab::shows::tactic::showing_at(self.t.el, cx, |on| work(on, st));
            fields: matter::field(fields, "fields", self)?,
            for ((t, ty), is_plain) in entries.into_iter().zip(list(of(fields, "plain"))) {
            for e in list(of(row(it), "by")) {
            format!(
            if *of(row(it), "forward") == Part::Flag(true) {
            if let (Part::Text(text), Some((_, t))) =
            if let Part::Word(it) = of(fields, name) {
            if met.is_empty() {
            instances_at_most: number(of(fields, "instances_at_most")),
            left,
            left: left?,
            let (all, mut plain) = (entries.len(), Some(Vec::new()));
            let bound = Vec::from_iter((0..j).rev().map(|i| Parts::from(on.show_tm(st, ts.add(K::Var(Ix(i)))))));
            let mut h = std::hash::DefaultHasher::new();
            let mut names = Vec::<Parts>::new();
            let names = Parts::joined(bound.clone(), " ");
            let names = Parts::joined(names, " with ");
            let plain = plain.filter(|_| !whole && word("without") == "proved");
            let proved = whole || plain.is_some();
            let said = if proved {
            let whole = word("came_to") == "proved" && shown.len() == all;
            Lit(text) => rest.replace(&**text, ""),
            literals: matter::field(fields, "literals", self)?,
            m![went, ", where ", Parts::joined(told, "; "), more]
            matter::field(fields, "not_concluded", self)?;
            more => format!("; and {more} more hold by the laws of constructors"),
            more: number(of(fields, "more")) + all.len() - values.len(),
            more_instances_fitted: matter::field(fields, "more_instances_fitted", self)?,
            n => m![format!("by {n} step(s): "), Parts::joined(told, ", ")],
            not_concluded,
            not_concluded_in_all: number(of(fields, "not_concluded_in_all")),
            on.note_in_a_probe(at, said);
            on.searched_in_vain(st, (&v, t), &shown.part(), at)
            part: self.begun(of(fields, "part"), 400),
            return false;
            return None;
            return;
            return;
            right,
            right: right?,
            said.push(((*rank, value == "0"), it.clone()));
            self.placed(of(fields, "left"))?,
            self.placed(of(fields, "right"))?,
            self.placed(of(fields, "under")),
            self.placed(of(row(part), "searched")),
            self.steps(of(row(part), "steps"), equations),
            self.t.el.terms(),
            self.term(of(row(part), "shown")),
            self.unnamed.extend(unnamed);
            self.went_by(part)
            shown = plain.unwrap_or(shown);
            shut: matter::field(fields, "shut", self)?,
            Some(on.binder_named(ts.name(on.written_names(st).get(level)?.as_ref()?)))
            Some(Taken::ByALaw { sides, .. }) => Some(both(&sides)),
            Some(Taken::ByALaw { sides, law, from }) => {
            Some(Taken::Entry { entry }) => entry.text().map(|it| it.to_string().into()),
            Some(Taken::Field { field: term } | Taken::Instance { instance: term }) => {
            Some(Taken::Hypothesis { name: Some(name) }) => Some(name.spelled().to_string().into()),
            Some(Taken::InstanceNotCopied { entry, sides }) => Some(m![
            std::hash::Hasher::finish(&h)
            tactic: matter::field(fields, "tactic", self)?,
            taken,
            taken_in_all: number(of(fields, "taken_in_all")),
            term: term?,
            typed.filter_map(|(it, ty)| Some((self.placed(it)?.1, self.placed(ty)))),
            value: value?,
            values,
            Vec::from_iter(
            went
            Written(text) => rest.replace(&**text, ""),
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
            }
            }
            } else {
            } else {
            } else {
            } else {
            },
            },
            },
            };
        "grind-a-side-is-data" => {
        "grind-a-statement-is-deep" => {
        "grind-a-truncation-is-shut" => {
        "grind-deciding" => [
        "grind-deciding-for-a-search" => [
        "grind-level-left-open" => {
        "grind-proofs-keep-two-apart" => {
        "grind-qf-deciding" => [
        "grind-qf-level-left-open" => {
        &[]
        &mut self,
        )
        ) else {
        ) else {
        );
        );
        );
        );
        *n as usize
        .find(|it| it.0 == name)
        .fold(it.print().to_string(), |rest, node| match node {
        .iter()
        .map_or(&Part::Absent, |it| &it.1)
        .nodes()
        // (a leaf stands for an entry that the author wrote; one that is applied further is printed, since the print knows which arguments are implicit)
        // (a λ states no type, so its own is written beside it)
        0
        ],
        ],
        ],
        _ => return None,
        _ => return None,
        all
        crate::message::antt_syntax::parts(&whole)
        crate::message::Message::from(Parts::from(it.part()))
        cx: &Cx,
        done
        false => said.into_iter().map(|it| it.1).collect(),
        for it in list(of(fields, "texts")) {
        format!(
        if cx.k.lvl() == self.cx.k.lvl() {
        if let Some(it) = it
        if told.is_empty() {
        if x.len() != y.len() || own(a) != own(b) || blanks_differ {
        left -= 1;
        let ((cx, a), (_, b)) = (
        let (a, b) = (cx.k.eval(self.t.st, a), cx.k.eval(self.t.st, b));
        let (at, Some(shown), Some((cx, t))) = (
        let (cx, t) = self.placed(part)?;
        let (cx, t) = self.placed(part)?;
        let (done, unnamed, printed) =
        let (fields, all) = (row(part), list(of(row(part), "values")));
        let (form, fields) = matter::form_of(part)?;
        let (K::Var(x), ts) = (self.t.el.terms().get(t), self.t.el.terms()) else {
        let (mut more, mut left, mut shown) =
        let (Some((cx, _)), ts, at) = (
        let (went, laws) = (
        let (x, y, own) = (ts.children(a), ts.children(b), |t| {
        let [left, right] =
        let [left, right] = self.at(&cx, |on, st| on.shown_two(st, &a, &b));
        let [term, value] = ["term", "value"]
        let blanks_differ = matches!((ts.get(a), ts.get(b)), (K::Meta(m), K::Meta(n)) if m != n);
        let entries = Vec::from_iter(
        let equations = list(of(row(part), "equations"));
        let fields = row(part);
        let j = cx.k.lvl().0 - self.cx.k.lvl().0;
        let level = (cx.k.lvl().0 - 1 - x.0) as usize;
        let met = Vec::from_iter(list(of(fields, "bounds_met")).iter().map(met)).join("; ");
        let met = |it: &Part| {
        let more = match laws.len().saturating_sub(6) {
        let mut not_concluded: Vec<cc::NotConcluded> =
        let mut texts = Vec::new();
        let only = *of(fields, "only") == Part::Flag(true);
        let ranks = Vec::from_iter(all.iter().map(|it| {
        let since = |it: &&Part| match self.taken(it) {
        let st = &mut *self.t.st;
        let step = |it: &Part| {
        let taken = list(of(fields, "taken"))
        let told = Vec::from_iter(laws.iter().take(6).map(since));
        let told = Vec::from_iter(list(steps).iter().map(step));
        let typed = list(of(fields, "entries"))
        let v = cx.k.eval(self.t.st, t);
        let values = pairs_said(all.iter().map(|it| self.pair(it)).collect(), &ranks);
        let went = self.went_by_in_a_note(of(fields, "went_by"));
        let what = |bound: &str| match bound {
        let whole = Vec::from_iter(
        let whole = |it: &Taken| !matches!(it, Taken::ByALaw { sides, .. } if !are_whole(sides));
        let word = |name| {
        let written = match self.taken(part) {
        match code {
        match told.len() {
        not_concluded.retain(|it| !matches!(it, cc::NotConcluded::FieldDependsOnAnEarlierOne { field, .. } if !are_whole(field)));
        return false;
        self.at(&cx, |on, st| {
        self.at(&cx, |on, st| {
        self.at(&cx, |on, st| {
        self.printed.append(printed);
        Some(cc::ShownSides {
        Some(cc::SidesApart {
        Some(match form {
        Some(self.at(&cx, |on, st| on.begun_tm(st, t, most)))
        Some(told::FailsAt {
        Some(told::TermAt {
        true
        true => all.into_iter().flatten().take(1).collect(),
        work.extend(x.into_iter().zip(y));
        work: impl FnOnce(&mut crate::elab::shows::tactic::Here<'_, 'a>, &mut Reader<'_, '_>) -> T,
        written.unwrap_or_else(|| "(a hypothesis)".into())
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
        } else {
        })
        })
        })
        })
        })
        })
        }));
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    !rest.contains(['‹', '@'])
    ) -> T {
    /// An equation as a proof's steps name it.
    /// By which steps a proof of `cc` went, and why the equations hold that laws gave.
    /// The hover of a call of `cc`.
    /// The note of a probe of `grind`.
    /// The notes of these two. False: it is none of theirs.
    /// The one name by which the text can write the variable.
    /// What `work` gives with a handle at `cx`.
    fields
    fn begun(&mut self, part: &Part, most: u32) -> Option<ShownTerm> {
    fn steps(&mut self, steps: &Part, equations: &[Part]) -> Parts {
    fn taken(&mut self, part: &Part) -> Option<Taken> {
    fn written(&mut self, part: &Part) -> Parts {
    fn written_name(&mut self, part: &Part) -> Option<NamedItem> {
    for (it, (rank, kept)) in all.iter().zip(ranks) {
    if let Part::List(all) = part { all } else { &[] }
    if let Part::Number(_, n) = part {
    if let Part::Row(all) | Part::Form(_, all) = part {
    left > 0
    let (mut work, mut left) = (vec![(a, b)], 4_000);
    let crate::message::Part::Term(term) = it else {
    let mut said = Vec::new();
    let rest = term
    let text = |it: &ShownTerm| {
    let whole = |side: &ShownTerm| !matches!(side, ShownTerm::Clipped(term, _) if *side.print() != *ShownTerm::Term(term.clone()).print());
    m![it.left.part(), " ≡ ", it.right.part()]
    match said.is_empty() {
    pub(super) fn at<T>(
    pub(super) fn fails_at(&mut self, part: &Part) -> Option<told::FailsAt> {
    pub(super) fn note_of_grind_or_cc(&mut self, code: &str, fields: &Fields) -> bool {
    pub(super) fn pair(&mut self, it: &Part) -> Option<told::TermAt> {
    pub(super) fn searched_in_vain(&mut self, part: &Part) {
    pub(super) fn sides(&mut self, part: &Part) -> Option<cc::ShownSides> {
    pub(super) fn sides_apart(&mut self, part: &Part) -> Option<cc::SidesApart> {
    pub(super) fn used(&mut self, fields: &Fields) {
    pub(super) fn went(&mut self, fields: &Fields) -> String {
    pub(super) fn went_by(&mut self, part: &Part) -> Parts {
    pub(super) fn went_by_in_a_note(&mut self, part: &Part) -> String {
    said.sort_by_key(|it| it.0);
    said.truncate(if said.len() > 13 { 12 } else { 13 });
    Some(match code {
    Some(match code {
    use antt_text::show::Node::{Lit, Written};
    while let Some((a, b)) = work.pop().filter(|_| left > 0) {
    whole(&it.left) && whole(&it.right)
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
    } else {
    } else {
    })
    })
    };
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What `grind` and `cc` hand over, where what is said turns on how it prints.
/// The pairs that a refusal gives: by rank, a value other than 0 first, those that are short or are to be kept at any length; twelve, or one more if that is all. If there is none, the first.
/// What they add to a refusal.
/// What they were deciding, and what is told about that.
/// Whether neither side is cut.
/// Whether the print, literals and the author's own text aside, has no name that antt has made or that is out of reach.
/// Whether two terms are written alike, binders' names aside.
fn are_whole(it: &cc::ShownSides) -> bool {
fn both(it: &cc::ShownSides) -> Parts {
fn can_be_written(it: &crate::message::Part) -> bool {
fn list(part: &Part) -> &[Part] {
fn number(part: &Part) -> usize {
fn of<'f>(fields: &'f Fields, name: &str) -> &'f Part {
fn pairs_said(all: Vec<Option<told::TermAt>>, ranks: &[(u32, bool)]) -> Vec<told::TermAt> {
fn row(part: &Part) -> &Fields {
impl<'a, 'g, 'v> Maker<'_, '_, 'a, 'g, 'v> {
pub(in super::super) fn alike(ts: &antt_terms::syntax::Terms, a: TmId, b: TmId) -> bool {
pub(super) fn advice(code: &str) -> Option<&'static str> {
pub(super) fn doing(code: &str) -> Option<[&'static str; 2]> {
use antt_terms::syntax::{Ix, Tm as K, TmId};
use crate::elab::shows::Cx;
use crate::elab::shows::forms::cc::{self, Taken};
use crate::elab::shows::forms::grind::told;
use crate::elab::shows::kcx::*;
use crate::elab::shows::termmap::{map_nodes_of_a_graph, size_at_most};
use crate::m;
use crate::matter::{self, Datum, NamedItem, Part, ShownTerm};
use crate::message::{Parts, words};
use crate::report::NoteKind;
use crate::tactic::At;
use super::{Fields, Maker};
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
