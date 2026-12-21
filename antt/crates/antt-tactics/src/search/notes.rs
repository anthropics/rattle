// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The notes of a call that has found a proof: what was idle, and the term where others read it.

use super::course::{Call, Found};
use super::proof::{By, Head, Making, Proof};
use super::seeker::ONE_LOOK;
use crate::no::Part;
use antt_values::{Binder, Cx, Map, Node, Tm, Val};

/// What has served at the goals that are proved.
#[derive(Default)]
pub(super) struct Served {
    pub entries: Vec<usize>,
    /// `omega` or `grind` gave a proof, and does not tell what it used
    all: bool,
}

/// A proof as its reader could write it: under the call's context, a variable for each of these givens, and the binders that were entered.
struct Shown<'s> {
    over: &'s [usize],
    known: Map<usize, Tm>,
}

impl Call<'_, '_, '_> {
    /// What has fitted so far does not count for the part that is searched next.
    pub fn begins_a_part(&mut self) {
        (self.rules.has.facts.iter()).for_each(|it| it.fitted.set(false));
    }

    /// Notes what has served for a goal that is proved otherwise than by its parts.
    pub fn has_served(&mut self, (proof, by): Found) {
        let used = self.rules.search.used_by(proof.by);
        let (has, served) = (&self.rules.has, &mut self.rules.search.served);
        served.all |= matches!(by, "Omega" | "Grind");
        let fitted = has.facts.iter().filter(|it| it.fitted.get());
        served.entries.extend(fitted.map(|it| it.of.entry));
        (served.entries).extend(used.iter().filter_map(|&k| has.givens[k].entry));
    }

    pub fn notes(&mut self, found: Found, whole: Tm) {
        if found.1 != "ItsParts" {
            self.has_served(found);
        }
        let (list, served, mut idle) = (self.list, &self.rules.search.served, Vec::new());
        let facts = list.facts.iter().map(|it| it.of.entry);
        for k in facts.chain(list.givens.iter().filter_map(|it| it.entry)) {
            if list.listed[k].by.is_none() && !served.entries.contains(&k) && !idle.contains(&k) {
                idle.push(k);
            }
        }
        let at = self.tc.at;
        if !idle.is_empty() && !served.all {
            let entries = idle.iter().map(|&k| list.listed[k].written()).collect();
            (self.tc).note(at, "idle-entry", vec![("entries", Part::List(entries))]);
        }
        if self.tc.read_by_others() {
            self.shows(found, whole);
        } else if self.tc.stands.unfoldable {
            (self.tc).note(at, "stands-where-others-may-unfold", Vec::new());
        }
    }

    fn shows(&mut self, (proof, by): Found, whole: Tm) {
        let (cx, goal, rules) = (self.tc.cx, self.tc.goal, &self.rules);
        let over = rules.search.used_by(proof.by);
        let written = self.tc.for_a_note(ONE_LOOK, |tc| {
            let (mut under, mut listed) = (cx, Vec::new());
            for it in over.iter().map(|&k| &rules.has.givens[k]) {
                let term = match it.variable {
                    Some(level) => tc.var(cx, level),
                    None => tc.m.quote_at(cx, it.val, it.ty),
                };
                let text = self.list.unmarked(it.entry?);
                listed.push(Part::List(vec![Part::Tm(cx, term), Part::Text(text)]));
                under = tc.m.assume(under, it.ty).0;
            }
            let (over, known) = (&over[..], Map::default());
            let shown = Shown { over, known }.of(tc, rules, cx, (proof, goal));
            Some((Part::Tm(under, shown), listed))
        });
        let (over, listed) = (written.flatten()).unwrap_or((Part::Tm(cx, whole), Vec::new()));
