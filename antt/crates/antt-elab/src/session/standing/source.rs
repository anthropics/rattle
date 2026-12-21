// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One of the records by which a run lets roots stand ([`Front::sources`]).

use super::*;

/// A record that the run goes by, and what it has found there.
pub(super) struct Source {
    pub(super) record: std::sync::Arc<Record>,
    /// the key under which its lines count
    pub(super) key: Digest,
    /// [`Line::under`], as this run would state it under that key
    pub(super) with_tables: Digest,
    /// `None`: the run's own record. `Some(dir)`: the record in `dir` of the other kind of run. A line of such a record counts only if nothing that its module reaches has a hole or
    /// was left unadmitted, and only over a file in `dir`: [`Source::lets_stand`].
    pub(super) lent: Option<std::path::PathBuf>,
    pub(super) found: Found,
    /// by its numbers: whether the name is a root's
    pub(super) is_root: Vec<bool>,
    /// the number that it has for the root in hand, if it knows the name
    pub(super) in_hand: Option<u32>,
    /// the roots are to be printed, so they are filled anew
    pub(super) roots_are_made: bool,
    /// the modules that stand by it, by its numbers: roots, and the lower modules that [`Front::stands_below`] has found to stand or hold
    pub(super) standing: Vec<u32>,
    /// those of them that stand as parts, or over hashed files of the lower steps
    pub(super) of_the_steps: Vec<u32>,
    /// what their lines say, for those whose lines say anything
    pub(super) says: crate::hash::Map<u32, Said>,
    /// by its numbers: whether [`Source::leads_to`] has met the name
    led_to: Vec<bool>,
    /// by its numbers: the name, once a report has it among those walked
    shared: Vec<Option<std::sync::Arc<str>>>,
    /// where their checked files lie; a part lies nowhere by itself
    pub(super) at: crate::hash::Map<u32, Option<below::ReadFrom>>,
}

/// Where the checked file lies of which `line` speaks, the line of the module `name`. `lent`, `is_root`: as in [`Source`]; `also_below`: as in [`Source::lets_stand`]. `found`: [`Found::lies`].
pub(super) fn lies_at(
    line: &crate::judged::Rest<'_>,
    name: &str,
    (lent, is_root, also_below): (Option<&std::path::Path>, bool, bool),
    (now, found): (&Now, Option<below::ReadFrom>),
) -> Option<below::ReadFrom> {
    let cache = &now.places.0;
    let look = || (now.met_first(name, also_below)).filter(|(_, bytes)| *bytes == line.bytes);
    (found.filter(|_| also_below).or_else(|| Some(look()?.0)))
        // (A line says whether its file lay beside its record or below. One beside it must lie there still, with the seal that was judged: a file of another text and of the very length may
        // lie elsewhere. A module that is no root stands only over a file below this run's directory. A file below is another run's or build step's, which may have made it anew: it must have that
        // seal too. Of a line that goes by its head the walk has asked.)
        .filter(|at| {
            let beside = lent.map_or(!at.lies_below(), |dir| at.lies_in(dir, name));
            let has_the_sum = || line.sum.is_some_and(|sum| at.is_marked(sum));
            match line.below {
                None => beside && (is_root || at.lies_below()) && has_the_sum(),
                Some(_) if beside || !at.lies_below() => false,
                Some(_) if is_root => lent.is_none() && has_the_sum(),
                Some(mark) => line.by_its_head || at.is_marked(mark),
            }
        })
        // (A file in part, or one over such a file, may lie at the module's second place.)
        .or_else(|| {
            let in_part = (line.says).is_some_and(|says| !matches!(says[6], "" | "[]"));
            let may = now.second_places && (in_part || line.over_in_part);
            let at = may.then(|| below::ReadFrom::second_place(cache, name))?;
            (at.length().ok()? == Some(line.bytes) && at.is_marked(line.sum?)).then_some(at)
        })
}

impl Source {
    /// `tables`: the marks of [`CheckOptions::passes`].
    pub(super) fn over(
        record: Record,
        (key, tables): (Digest, &[String]),
        lent: Option<std::path::PathBuf>,
    ) -> Source {
        let (n, mut h) = (record.names(), antt_text::hash::Sha256::new());
        h.bytes(&key.0);
        tables.iter().for_each(|mark| h.str(mark));
        Source {
            record: record.into(),
            key,
            with_tables: h.finish(),
            lent,
            found: Found {
                met: vec![0; n],
                holds: vec![None; n],
                deep: vec![None; n],
                over_a_hole: vec![false; n],
                lies: Default::default(),
                fixed: vec![None; n],
                open: Vec::new(),
            },
            is_root: vec![false; n],
            in_hand: None,
            roots_are_made: false,
            standing: Vec::new(),
            of_the_steps: Vec::new(),
            says: Default::default(),
            led_to: vec![false; n],
            shared: vec![None; n],
            at: Default::default(),
        }
    }

    /// [`Found::walk`], and [`Source::bind`] of each line of the own record whose deep mark comes out. (A lent line is bound when something goes by it.)
    pub(super) fn walk(&mut self, k: u32, now: &mut Now, resolve: &mut Resolve<'_>) {
        self.found.walk(k, &self.key, &self.record, now, resolve);
        for at in 0..self.found.open.len() {
            let k = self.found.open[at];
            // (The lower come first. So a line that cannot be bound shows by its edges, and no later call walks down to find that out.)
            let cannot = |it: (u32, Edge)| {
                it.1 != Edge::Child && self.found.fixed[it.0 as usize] == Some(false)
            };
            if self.lent.is_none() && self.unmoved(k) {
                self.bind(k, now);
            } else if !self.may_have_its_id(k, now) || self.record.edges(k).any(cannot) {
                self.found.fixed[k as usize] = Some(false);
            }
        }
        self.found.open.clear();
    }

    /// False: `k` has no line, has another id than its line states, or is yet to be filled for a print.
    fn may_have_its_id(&self, k: u32, now: &Now) -> bool {
        let is = now.ids.of(self.record.name(k));
        let is_made = self.roots_are_made && self.is_root[k as usize];
        (self.record.content(k)).is_some_and(|was| is.map_or(!is_made, |it| it.id() == was))
    }

    /// A LINE IS BELIEVED WITH ALL THAT IT LEADS TO: `k` and each module beneath it get the ids that their lines state. False, and none gets one: not all of them may ([`Source::may_have_its_id`]).
    /// Ask it only of a line whose deep mark has come out: then the lines beneath state what its judge held.
    pub(super) fn bind(&mut self, k: u32, now: &mut Now) -> bool {
        if let Some(known) = self.found.fixed[k as usize] {
            return known;
        }
        let (mut new, mut todo, mut all) = (Vec::new(), vec![k], true);
        while let Some(k) = todo.pop().filter(|_| all) {
            if let Some(known) = self.found.fixed[k as usize] {
                all = known;
                continue;
            }
            self.found.fixed[k as usize] = Some(true);
            new.push(k);
            all = self.may_have_its_id(k, now);
            let edges = self.record.edges(k).filter(|it| it.1 != Edge::Child);
            todo.extend(edges.map(|it| it.0));
        }
        for to in new {
            self.found.fixed[to as usize] = (all || to == k).then_some(all);
            let stated = self.record.content(to).filter(|_| all);
            _ = stated.map(|it| now.ids.fix(self.record.name(to), it));
        }
        all
    }

    /// Whether the root in hand, `name`, stands by this record; if so, it is noted. `also_below`: it may stand over a file in a directory below. A root may under `--allow-holes` alone, since a host may keep
    /// what such runs check in a directory of its own, over that of the runs without the flag.
    pub(super) fn lets_stand(
        &mut self,
        name: &str,
        now: &mut Now,
        also_below: bool,
        resolve: &mut Resolve<'_>,
    ) -> bool {
        let Some(k) = self.in_hand else {
            return false;
        };
