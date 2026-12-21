// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `grind` and `cc` hand over, where what is said turns on how it prints.

use super::{Fields, Maker};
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
use antt_terms::syntax::{Ix, Tm as K, TmId};

fn of<'f>(fields: &'f Fields, name: &str) -> &'f Part {
    fields
        .iter()
        .find(|it| it.0 == name)
        .map_or(&Part::Absent, |it| &it.1)
}

fn list(part: &Part) -> &[Part] {
    if let Part::List(all) = part { all } else { &[] }
}

fn row(part: &Part) -> &Fields {
    if let Part::Row(all) | Part::Form(_, all) = part {
        all
    } else {
        &[]
    }
}

fn number(part: &Part) -> usize {
    if let Part::Number(_, n) = part {
        *n as usize
    } else {
        0
    }
}

/// The pairs that a refusal gives: by rank, a value other than 0 first, those that are short or are to be kept at any length; twelve, or one more if that is all. If there is none, the first.
fn pairs_said(all: Vec<Option<told::TermAt>>, ranks: &[(u32, bool)]) -> Vec<told::TermAt> {
    let text = |it: &ShownTerm| {
        crate::message::Message::from(Parts::from(it.part()))
            .finding()
            .to_string()
    };
    let mut said = Vec::new();
    for (it, (rank, kept)) in all.iter().zip(ranks) {
        if let Some(it) = it
            && let value = text(&it.value)
            && (*kept || text(&it.term).len() + value.len() <= 200)
        {
            said.push(((*rank, value == "0"), it.clone()));
        }
    }
    said.sort_by_key(|it| it.0);
    said.truncate(if said.len() > 13 { 12 } else { 13 });
    match said.is_empty() {
        true => all.into_iter().flatten().take(1).collect(),
        false => said.into_iter().map(|it| it.1).collect(),
    }
}

/// Whether neither side is cut.
fn are_whole(it: &cc::ShownSides) -> bool {
    let whole = |side: &ShownTerm| !matches!(side, ShownTerm::Clipped(term, _) if *side.print() != *ShownTerm::Term(term.clone()).print());
    whole(&it.left) && whole(&it.right)
}

fn both(it: &cc::ShownSides) -> Parts {
    m![it.left.part(), " ≡ ", it.right.part()]
}

/// Whether the print, literals and the author's own text aside, has no name that antt has made or that is out of reach.
fn can_be_written(it: &crate::message::Part) -> bool {
    use antt_text::show::Node::{Lit, Written};
    let crate::message::Part::Term(term) = it else {
        return false;
    };
    let rest = term
        .nodes()
        .fold(it.print().to_string(), |rest, node| match node {
            Lit(text) => rest.replace(&**text, ""),
            Written(text) => rest.replace(&**text, ""),
            _ => rest,
        });
    !rest.contains(['‹', '@'])
}

/// Whether two terms are written alike, binders' names aside.
pub(in super::super) fn alike(ts: &antt_terms::syntax::Terms, a: TmId, b: TmId) -> bool {
    let (mut work, mut left) = (vec![(a, b)], 4_000);
    while let Some((a, b)) = work.pop().filter(|_| left > 0) {
        let (x, y, own) = (ts.children(a), ts.children(b), |t| {
            let mut h = std::hash::DefaultHasher::new();
            antt_text::readback::hash_the_node(ts, t, &mut h);
            std::hash::Hasher::finish(&h)
        });
        let blanks_differ = matches!((ts.get(a), ts.get(b)), (K::Meta(m), K::Meta(n)) if m != n);
        if x.len() != y.len() || own(a) != own(b) || blanks_differ {
            return false;
        }
        work.extend(x.into_iter().zip(y));
        left -= 1;
    }
    left > 0
}

impl<'a, 'g, 'v> Maker<'_, '_, 'a, 'g, 'v> {
    /// What `work` gives with a handle at `cx`.
    pub(super) fn at<T>(
        &mut self,
        cx: &Cx,
        work: impl FnOnce(&mut crate::elab::shows::tactic::Here<'_, 'a>, &mut Reader<'_, '_>) -> T,
    ) -> T {
        let st = &mut *self.t.st;
        let (done, unnamed, printed) =
            crate::elab::shows::tactic::showing_at(self.t.el, cx, |on| work(on, st));
        if cx.k.lvl() == self.cx.k.lvl() {
            self.unnamed.extend(unnamed);
        }
        self.printed.append(printed);
        done
    }

    fn begun(&mut self, part: &Part, most: u32) -> Option<ShownTerm> {
        let (cx, t) = self.placed(part)?;
        Some(self.at(&cx, |on, st| on.begun_tm(st, t, most)))
    }

    pub(super) fn pair(&mut self, it: &Part) -> Option<told::TermAt> {
        let [term, value] = ["term", "value"]
            .map(|side| Some(self.begun(of(row(it), side), 400)?.in_a_list_of_values()));
        Some(told::TermAt {
            term: term?,
            value: value?,
        })
    }

    pub(super) fn fails_at(&mut self, part: &Part) -> Option<told::FailsAt> {
        let (fields, all) = (row(part), list(of(row(part), "values")));
        let ranks = Vec::from_iter(all.iter().map(|it| {
            (
                number(of(row(it), "rank")) as u32,
                *of(row(it), "kept") == Part::Flag(true),
            )
        }));
        let values = pairs_said(all.iter().map(|it| self.pair(it)).collect(), &ranks);
        Some(told::FailsAt {
            tactic: matter::field(fields, "tactic", self)?,
            part: self.begun(of(fields, "part"), 400),
            more: number(of(fields, "more")) + all.len() - values.len(),
            values,
            shut: matter::field(fields, "shut", self)?,
        })
    }

    pub(super) fn searched_in_vain(&mut self, part: &Part) {
        let (at, Some(shown), Some((cx, t))) = (
            At(self.at),
            self.term(of(row(part), "shown")),
            self.placed(of(row(part), "searched")),
        ) else {
            return;
        };
        let v = cx.k.eval(self.t.st, t);
        self.at(&cx, |on, st| {
            on.searched_in_vain(st, (&v, t), &shown.part(), at)
        });
    }

    pub(super) fn sides(&mut self, part: &Part) -> Option<cc::ShownSides> {
        let [left, right] =
            ["left", "right"].map(|side| Some(self.begun(of(row(part), side), 60)?.plain()));
        Some(cc::ShownSides {
            left: left?,
            right: right?,
        })
    }

    /// The one name by which the text can write the variable.
    fn written_name(&mut self, part: &Part) -> Option<NamedItem> {
        let (cx, t) = self.placed(part)?;
        let (K::Var(x), ts) = (self.t.el.terms().get(t), self.t.el.terms()) else {
            return None;
        };
        let level = (cx.k.lvl().0 - 1 - x.0) as usize;
        self.at(&cx, |on, st| {
            Some(on.binder_named(ts.name(on.written_names(st).get(level)?.as_ref()?)))
        })
    }

    fn taken(&mut self, part: &Part) -> Option<Taken> {
        let (form, fields) = matter::form_of(part)?;
        Some(match form {
            "Hypothesis" => match self.written_name(of(fields, "name")) {
                name @ Some(_) => Taken::Hypothesis { name },
                None => Taken::Unnamed {
                    sides: self.sides(of(fields, "sides"))?,
                },
            },
            "Field" => Taken::Field {
                field: self.begun(of(fields, "field"), 120)?.plain(),
            },
            "Instance" => Taken::Instance {
                instance: self.begun(of(fields, "instance"), 120)?.plain(),
            },
            _ => Taken::of_part(part, self)?,
        })
    }

    pub(super) fn sides_apart(&mut self, part: &Part) -> Option<cc::SidesApart> {
        let fields = row(part);
        let ((cx, a), (_, b)) = (
            self.placed(of(fields, "left"))?,
            self.placed(of(fields, "right"))?,
        );
        let (a, b) = (cx.k.eval(self.t.st, a), cx.k.eval(self.t.st, b));
        let [left, right] = self.at(&cx, |on, st| on.shown_two(st, &a, &b));
        let whole = |it: &Taken| !matches!(it, Taken::ByALaw { sides, .. } if !are_whole(sides));
        let taken = list(of(fields, "taken"))
            .iter()
            .filter_map(|it| self.taken(it))
            .filter(whole)
            .take(24)
            .collect();
        let mut not_concluded: Vec<cc::NotConcluded> =
            matter::field(fields, "not_concluded", self)?;
        not_concluded.retain(|it| !matches!(it, cc::NotConcluded::FieldDependsOnAnEarlierOne { field, .. } if !are_whole(field)));
        Some(cc::SidesApart {
            left,
            right,
            bounds_met: matter::field(fields, "bounds_met", self)?,
            literals: matter::field(fields, "literals", self)?,
            taken,
            taken_in_all: number(of(fields, "taken_in_all")),
            more_instances_fitted: matter::field(fields, "more_instances_fitted", self)?,
            instances_at_most: number(of(fields, "instances_at_most")),
            fields: matter::field(fields, "fields", self)?,
            not_concluded,
            not_concluded_in_all: number(of(fields, "not_concluded_in_all")),
        })
    }

    /// An equation as a proof's steps name it.
    fn written(&mut self, part: &Part) -> Parts {
        let written = match self.taken(part) {
            Some(Taken::Entry { entry }) => entry.text().map(|it| it.to_string().into()),
            Some(Taken::Hypothesis { name: Some(name) }) => Some(name.spelled().to_string().into()),
            Some(Taken::Field { field: term } | Taken::Instance { instance: term }) => {
                Some(term.part().into())
            }
            Some(Taken::InstanceNotCopied { entry, sides }) => Some(m![
                entry.text().unwrap_or("…").to_string(),
                " : ",
                both(&sides)
            ]),
            Some(Taken::ByALaw { sides, .. }) => Some(both(&sides)),
            _ => None,
        };
        written.unwrap_or_else(|| "(a hypothesis)".into())
    }

    fn steps(&mut self, steps: &Part, equations: &[Part]) -> Parts {
        let step = |it: &Part| {
            let mut names = Vec::<Parts>::new();
            for e in list(of(row(it), "by")) {
                let (name, reads) = (self.written(&equations[number(e)]), |it: &Parts| {
                    crate::message::antt_syntax::parts(it.as_slice())
                });
                if !names.iter().any(|had| reads(had) == reads(&name)) {
                    names.push(name);
                }
            }
            let names = Parts::joined(names, " with ");
            if *of(row(it), "forward") == Part::Flag(true) {
                names
            } else {
