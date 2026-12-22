











                        stack.extend(self.at.contains_key(&to).then_some((to, 0)));
                        stack.push((k, next + 1));
                    && !std::mem::replace(&mut self.led_to[to as usize], true)
                    all.push(name.to_string());
                    continue;
                    let name = self.record.name(to);
                    None => all.push(k),
                    Some((to, _)) => {
                    todo.extend((!graph.contains_key(name)).then_some(to));
                    }
                && !(self.lent.is_some() && (line.over_in_part || self.found.over_a_hole[k as usize]))
                && !line.visited
                && deep == record.deep(k)
                && line.under.is_none_or(|it| it == self.with_tables)
                (report.path, report.plugin) = (text.path, text.plugin);
                // (On the road without the flag a declaration with a hole is not admitted. So all that reaches one is there in part, over a file in part, or without a line; and a line
                // that is none of these says that nothing which its module reaches has a hole or a refusal. Under the flag a hole stands on its module's line. Of a module that reaches neither, a run says the same with the flag and without it.)
                all = known;
                continue;
                deep: vec![None; n],
                fixed: vec![None; n],
                holds: vec![None; n],
                if !self.is_root[to as usize]
                if next == 0 && std::mem::replace(&mut met[k as usize], true) {
                it.1 != Edge::Child && self.found.fixed[it.0 as usize] == Some(false)
                lies: Default::default(),
                match self.record.edge(k, next) {
                met: vec![0; n],
                None => beside && (is_root || at.lies_below()) && has_the_sum(),
                open: Vec::new(),
                over_a_hole: vec![false; n],
                report.src = text.src.clone();
                return false;
                return Some(None);
                self.bind(k, now);
                self.found.fixed[k as usize] = Some(false);
                Some(_) if beside || !at.lies_below() => false,
                Some(_) if is_root => lent.is_none() && has_the_sum(),
                Some(mark) => line.by_its_head || at.is_marked(mark),
                {
                }
                }
                }
            (at.length().ok()? == Some(line.bytes) && at.is_marked(line.sum?)).then_some(at)
            ..
            .as_ref()
            .is_some_and(|line| KeptStop::read(line.says).is_some())
            // (a lent line of a module that was not admitted whole)
            // (The lower come first. So a line that cannot be bound shows by its edges, and no later call walks down to find that out.)
            // (the sums of the parts are in the key)
            _ = stated.map(|it| now.ids.fix(self.record.name(to), it));
            a_text.then(|| resolve.read(name).ok())?
            all = self.may_have_its_id(k, now);
            at: Default::default(),
            crate::incr::reuse::with_their_refusals(&mut said.holes, &mut said.skipped);
            crate::incr::reuse::with_what_they_rest_on(&mut report.decls, said.resting);
            crate::scope::Walked { module, at, by }
            declarations,
            deep.is_some()
            false => (now.texts.get(name).cloned(), self.says.get(&k).cloned()),
            false => deep,
            for (to, _) in self.record.edges(k).filter(|(_, edge)| edge.fetches()) {
            found: Found {
            if !self.is_root[k as usize] && is_absent(name, resolve) {
            if let Some(known) = self.found.fixed[k as usize] {
            if self.lent.is_none() && self.unmoved(k) {
            in_hand: None,
            in_part = !said.skipped.is_empty();
            is_root: vec![false; n],
            items,
            key,
            led_to: vec![false; n],
            lent,
            let a_text = resolve.plugins().leave_to_a_file(name);
            let at = may.then(|| below::ReadFrom::second_place(cache, name))?;
            let beside = lent.map_or(!at.lies_below(), |dir| at.lies_in(dir, name));
            let cannot = |it: (u32, Edge)| {
            let counts = self.lent.is_none() && self.is_root[k as usize];
            let edges = self.record.edges(k).filter(|it| it.1 != Edge::Child);
            let has_the_sum = || line.sum.is_some_and(|sum| at.is_marked(sum));
            let in_part = (line.says).is_some_and(|says| !matches!(says[6], "" | "[]"));
            let k = self.found.open[at];
            let may = now.second_places && (in_part || line.over_in_part);
            let module = module.clone();
            let module = self.shared[to as usize].get_or_insert_with(|| record.name(to).into());
            let mut stack = vec![(root, 0)];
            let said = counts.then(|| Found::said((k, true), record, now, resolve));
            let Some(said) = said.flatten().flatten().filter(|_| self.is_as_stated(k)) else {
            let stated = self.record.content(to).filter(|_| all);
            let whose = (self.lent.as_deref(), self.is_root[k as usize], also_below);
            library,
            lies_at(&line, name, whose, (now, self.found.lies.remove(&k))).map(Some)
            match line.below {
            new.push(k);
            None => report.plugin = resolve.plugins().unread(name),
            None => return false,
            notes = said.notes;
            of_the_steps: Vec::new(),
            over_in_part,
            record: record.into(),
            report.decls = said.axioms;
            report.decls.extend(said.holes);
            report.decls.extend(said.skipped);
            report.handles = said.handles;
            report.header_warnings = said.warnings;
            report.rests_on = said.rests_on;
            report.stopped = said.stopped;
            report.tactic_calls = said.tactic_calls;
            report.unused = said.unused;
            report.walked = said.walked;
            return false;
            return false;
            return known;
            return Some(report);
            return true;
            roots_are_made: false,
            says: Default::default(),
            self.found.fixed[k as usize] = Some(true);
            self.found.fixed[to as usize] = (all || to == k).then_some(all);
            self.says.insert(k, said);
            self.standing.push(k);
            shared: vec![None; n],
            Some(_) => return false,
            Some(said) if self.bind(k, now) => self.says.extend(said.map(|said| (k, said))),
            Some(Some(said)) if self.lent.is_some() && !said.skipped.is_empty() => return false,
            Some(text) => {
            standing: Vec::new(),
            todo.extend(edges.map(|it| it.0));
            true => (now.texts.remove(name), self.says.remove(&k)),
            true => record.deep(k),
            while let Some((k, next)) = stack.pop() {
            with_tables: h.finish(),
            }
            }
            }
            }
            }
            }
            }
            } else if !self.may_have_its_id(k, now) || self.record.edges(k).any(cannot) {
            },
            };
            };
        #[cfg(test)]
        &mut self,
        &mut self,
        (key, tables): (Digest, &[String]),
        (self.of_the_steps).extend((!by_its_head && at.as_ref().is_none_or(a_steps)).then_some(k));
        (self.record.content(k)).is_some_and(|was| is.map_or(!is_made, |it| it.id() == was))
        .filter(|at| {
        .or_else(|| {
        // (A file in part, or one over such a file, may lie at the module's second place.)
        // (A line says whether its file lay beside its record or below. One beside it must lie there still, with the seal that was judged: a file of another text and of the very length may
        // (a root that was stopped has no file, and a line that is lent says nothing of it)
        // (And a file of the length of its checked file is to lie where this run would take that from: a caller may gather the files by the modules' names, or by where a report says
        // (What its line says is read here, before the loop: a root whose line cannot be read is asked for.)
        // lie elsewhere. A module that is no root stands only over a file below this run's directory. A file below is another run's or build step's, which may have made it anew: it must have that
        // module only this is said: which plug-in made it ([`crate::plugin::behind`]).
        // seal too. Of a line that goes by its head the walk has asked.)
        // that they lie. Another run may have written there since the line was made.)
        // What was handed over, if anything was: where the mark had to be summed; and where the run has something to say of the module, whose places are places of its text. Of any other
        all
        all
        all
        also_below: bool,
        for &root in &self.standing {
        for at in 0..self.found.open.len() {
        for to in new {
        h.bytes(&key.0);
        if let Some(known) = self.found.fixed[k as usize] {
        if let Some(mut said) = said {
        if line
        if report.stopped.is_some() {
        k: u32,
        last: bool,
        lent: Option<std::path::PathBuf>,
        let (mut met, mut all) = (vec![false; self.record.names()], Vec::new());
        let (mut new, mut todo, mut all) = (Vec::new(), vec![k], true);
        let (mut notes, mut in_part) = (Vec::new(), false);
        let (n, mut h) = (record.names(), antt_text::hash::Sha256::new());
        let (text, said) = match last {
        let a_steps = |at: &below::ReadFrom| at.is_a_steps(&now.plain, name);
        let by_its_head = line.as_ref().is_some_and(|line| line.by_its_head);
        let crate::judged::Rest {
        let deep = match EVERY_LINE_HOLDS.get() && self.found.holds[k as usize] == Some(true) {
        let deep = self.found.deep[k as usize];
        let is = now.ids.of(self.record.name(k));
        let is_made = self.roots_are_made && self.is_root[k as usize];
        let line = record.rest(k).filter(|line| {
        let mut all = Vec::new();
        let mut report = ModuleReport::new(name.to_string());
        let name = record.name(k);
        let record = &self.record;
        let record = &self.record;
        let Some(at) = line.and_then(|line| {
        let Some(k) = self.in_hand else {
        let text = text.or_else(|| {
        let walked = record.walked(k).map(|(to, at, by)| {
        match Found::said((k, self.is_root[k as usize]), record, now, resolve) {
        match text {
        name: &str,
        now: &mut Now,
        now: &mut Now,
        record: Record,
        report.asked_for = self.is_root[k as usize];
        report.checked_file = CheckedFile::Held(crate::artifact::Validity::StandsAsJudged);
        report.checked_file_at = self.at.get(&k).and_then(|at| Some(at.as_ref()?.told()));
        report.library = library.map(str::to_string);
        report.origin = taken_from(in_part, items, declarations, notes);
        report.over_a_file_in_part = over_in_part;
        report.walked = walked.collect();
        resolve: &mut Resolve<'_>,
        resolve: &mut Resolve<'_>,
        self.at.insert(k, at);
        self.found.open.clear();
        self.found.walk(k, &self.key, &self.record, now, resolve);
        self.standing.push(k);
        self.walk(k, now, resolve);
        Some(report)
        Source {
        tables.iter().for_each(|mark| h.str(mark));
        true
        while let Some(k) = todo.pop() {
        while let Some(k) = todo.pop().filter(|_| all) {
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
        } = record.rest(k)?;
        })
        })
        }) else {
        });
        });
        });
        };
        };
        };
        };
    (found.filter(|_| also_below).or_else(|| Some(look()?.0)))
    (lent, is_root, also_below): (Option<&std::path::Path>, bool, bool),
    (now, found): (&Now, Option<below::ReadFrom>),
    ) -> bool {
    ) -> Option<ModuleReport> {
    ) -> Source {
    /// [`Found::walk`], and [`Source::bind`] of each line of the own record whose deep mark comes out. (A lent line is bound when something goes by it.)
    /// [`Line::under`], as this run would state it under that key
    /// `None`: the run's own record. `Some(dir)`: the record in `dir` of the other kind of run. A line of such a record counts only if nothing that its module reaches has a hole or
    /// `standing`, each after those on its line.
    /// `tables`: the marks of [`CheckOptions::passes`].
    /// A LINE IS BELIEVED WITH ALL THAT IT LEADS TO: `k` and each module beneath it get the ids that their lines state. False, and none gets one: not all of them may ([`Source::may_have_its_id`]).
    /// Ask it only of a line whose deep mark has come out: then the lines beneath state what its judge held.
    /// by its numbers: the name, once a report has it among those walked
    /// by its numbers: whether [`Source::leads_to`] has met the name
    /// by its numbers: whether the name is a root's
    /// False: `k` has no line, has another id than its line states, or is yet to be filled for a print.
    /// so the text and what the line says are moved out. Else they are copied, since the visit that asked can still fail.
    /// the key under which its lines count
    /// The modules that are no roots and to which the lines of `todo` lead, but for those that an earlier call gave. (A root leads on by itself, and so does a module of the graph.)
    /// the modules that stand by it, by its numbers: roots, and the lower modules that [`Front::stands_below`] has found to stand or hold
    /// the number that it has for the root in hand, if it knows the name
    /// The report of the module `k`, which stands, but for its file's number and what goes by the call. `last`: nobody asks for it again,
    /// the roots are to be printed, so they are filled anew
    /// those of them that stand as parts, or over hashed files of the lower steps
    /// was left unadmitted, and only over a file in `dir`: [`Source::lets_stand`].
    /// what such runs check in a directory of its own, over that of the runs without the flag.
    /// what their lines say, for those whose lines say anything
    /// where their checked files lie; a part lies nowhere by itself
    /// Whether the root in hand, `name`, stands by this record; if so, it is noted. `also_below`: it may stand over a file in a directory below. A root may under `--allow-holes` alone, since a host may keep
    fn may_have_its_id(&self, k: u32, now: &Now) -> bool {
    led_to: Vec<bool>,
    let cache = &now.places.0;
    let look = || (now.met_first(name, also_below)).filter(|(_, bytes)| *bytes == line.bytes);
    line: &crate::judged::Rest<'_>,
    name: &str,
    pub(super) at: crate::hash::Map<u32, Option<below::ReadFrom>>,
    pub(super) fn bind(&mut self, k: u32, now: &mut Now) -> bool {
    pub(super) fn leads_to(&mut self, mut todo: Vec<u32>, graph: &ByName) -> Vec<String> {
    pub(super) fn lets_stand(
    pub(super) fn over(
    pub(super) fn report(
    pub(super) fn standing_from_below(&self) -> Vec<u32> {
    pub(super) fn walk(&mut self, k: u32, now: &mut Now, resolve: &mut Resolve<'_>) {
    pub(super) found: Found,
    pub(super) in_hand: Option<u32>,
    pub(super) is_root: Vec<bool>,
    pub(super) key: Digest,
    pub(super) lent: Option<std::path::PathBuf>,
    pub(super) of_the_steps: Vec<u32>,
    pub(super) record: std::sync::Arc<Record>,
    pub(super) roots_are_made: bool,
    pub(super) says: crate::hash::Map<u32, Said>,
    pub(super) standing: Vec<u32>,
    pub(super) with_tables: Digest,
    shared: Vec<Option<std::sync::Arc<str>>>,
    }
    }
    }
    }
    }
    }
    }
    }
) -> Option<below::ReadFrom> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! One of the records by which a run lets roots stand ([`Front::sources`]).
/// A record that the run goes by, and what it has found there.
/// Where the checked file lies of which `line` speaks, the line of the module `name`. `lent`, `is_root`: as in [`Source`]; `also_below`: as in [`Source::lets_stand`]. `found`: [`Found::lies`].
impl Source {
pub(super) fn lies_at(
pub(super) struct Source {
use super::*;
}
}
}
