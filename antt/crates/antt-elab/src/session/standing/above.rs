// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The roots that have a line and do not stand. Each WAITS outside the graph until all on its line is settled. Then it HOLDS, if a visit would take its file and leave
//! it unopened, and is told as a root that stands. Else it enters the graph, over what holds.
//!
//! A lower module on such a line whose deep mark fails waits too. One that cannot hold is FETCHED, if a visit of a module that waits for it would load it.

use super::*;
use crate::judged::graph_mark;

/// What the check of a module above can see of a module in this run.
#[derive(Clone)]
pub(super) struct Seen {
    /// `None`: it has no checked file
    pub face: Option<Face<Fixed>>,
    /// its file is in part, or rests on one that is
    pub in_part: bool,
    /// of a root that holds: it rests on a file in part
    pub over_in_part: bool,
    /// it has a refusal at the step limit, or is known to reach one
    pub at_a_limit: bool,
    /// Something that it reached may be reached no more.
    pub lost: bool,
    /// the libraries that it reaches, if its file's head was read
    pub reaches: Option<std::rc::Rc<[String]>>,
}

/// What the checking loop knows when it has come to the end of the order.
pub(in crate::session) struct AtTheEnd<'a> {
    pub so_far: SoFar<'a>,
    pub ranks: &'a UnfoldRanks,
    pub may_rest: &'a std::collections::BTreeMap<usize, MayRest>,
    /// by module: [`Seen::in_part`] and [`Seen::at_a_limit`]
    pub amiss: &'a [[bool; 2]],
}

/// Where a waiting module's file lies, and what its line says.
type MayHold = (ReadFrom, Option<Said>);

/// Those modules, by the numbers of the run's own record.
#[derive(Default)]
pub(super) struct Above {
    /// the roots, but for those that entered before the loop
    pub roots: Vec<u32>,
    /// those that wait, and the lower modules that do, each after those on its line ([`Front::may_hold`])
    waiting: Vec<(u32, Option<MayHold>)>,
    pub waits: Set<u32>,
    /// the nearest modules beneath them, by their lines, that are parts or hashed files of the lower steps. (A guess: if one is missed, the check starts over.)
    pub lower: Vec<u32>,
    /// those that hold, in the order in which they were found to
    pub hold: Vec<u32>,
    pub held: crate::hash::Map<u32, Seen>,
    /// by place in the graph, of the modules that have had their turns
    pub in_the_graph: Vec<Option<Seen>>,
    /// once asked: what is seen of a module that neither waits nor holds, while it is outside the graph
    by_their_lines: std::cell::RefCell<crate::hash::Map<u32, Seen>>,
    /// once asked: [`crate::judged::seen`] of a module, by the face that its line states
    as_stated: crate::hash::Map<u32, Digest>,
    /// of a module that still waits: over how many moved modules its file has held
    asked: std::cell::RefCell<crate::hash::Map<u32, usize>>,
    /// how far into the order `in_the_graph` goes
    upto: usize,
}

impl Found {
    /// The way down to `name` as it is now, and its own shape.
    fn shapes(
        &mut self,
        name: &str,
        record: &Record,
        now: &mut Now,
        resolve: &mut Resolve<'_>,
    ) -> Option<Vec<Digest>> {
        let mut shapes = now.way_down_to(name, resolve)?;
        shapes.push(self.shape(name, record, now, resolve)?);
        Some(shapes)
    }
}

impl Front {
    /// Of the module `k` of the own record, which does not stand. `None`: it cannot hold, whatever becomes of the modules on its line. Its near mark is to come out over the faces that the record's lines state: so those are what
    /// its judge held. A lower module is to be one that may stand below, and that goes by its reads: the hashes of a part or a hashed file cover more than what is on its line.
    fn may_hold(&mut self, k: u32, resolve: &mut Resolve<'_>) -> Option<MayHold> {
        let (own, now) = (&mut self.sources[0], &mut self.now);
        let (record, found) = (&own.record, &mut own.found);
        let name = record.name(k);
        {
            let line = record.rest(k)?;
            // (refusals that a line keeps go by its deep mark, and not by faces)
            (!line.visited && !line.keeps_refusals()).then_some(())?;
            (line.under.is_none_or(|it| it == own.with_tables)).then_some(())?;
            found.holds(k, record, now, resolve).then_some(())?;
            let is_root = own.is_root[k as usize];
            let at = source::lies_at(&line, name, (None, is_root, !is_root), (now, None))?;
            if !is_root {
                let by_reads = match line.by_its_head {
                    true => at.is_a_steps(&now.plain, name) && at.is_marked(line.below?),
                    false => at.lies_below() && !at.is_a_steps(&now.plain, name),
                };
                (by_reads && lets_stand_below(name, resolve)).then_some(())?;
            }
            // (a run with other roots may have made a part's line anew since this one was made)
            let mut parts = record.edges(k).filter(|it| it.1 != Edge::Child);
            if parts.any(|it| is_absent(record.name(it.0), resolve)) {
                let deep = found.deep_of((k, true), &own.key, record, now, resolve);
                (deep == record.deep(k)).then_some(())?;
            }
            let mut edges = Vec::new();
            for (to, edge) in record.edges(k) {
                edges.push(match edge {
                    Edge::Child => Err(found.child(k, to, record, resolve)?),
                    _ => {
                        let seen = match self.above.as_stated.get(&to) {
                            Some(known) => *known,
                            None => {
                                let shapes = found.shapes(record.name(to), record, now, resolve)?;
                                let face = record.face(to)?;
                                let seen = crate::judged::seen(record.name(to), &shapes, &face);
                                *self.above.as_stated.entry(to).or_insert(seen)
                            }
                        };
                        Ok(seen)
                    }
                });
            }
            let shapes = found.shapes(name, record, now, resolve)?;
            let of = (&own.key, name, &record.mark(k)?);
            let near = crate::judged::near(of, &shapes, edges.into_iter());
            (record.near(k) == Some(near)).then_some(())?;
            Some((at, Found::said((k, is_root), record, now, resolve)?))
        }
    }

    /// The roots `roots` wait.
    pub(super) fn wait(&mut self, roots: Vec<u32>, resolve: &mut Resolve<'_>) {
        self.above.waits = roots.iter().copied().collect();
        let mut todo = roots.clone();
        while let Some(k) = todo.pop() {
            let may_hold = self.may_hold(k, resolve);
            let own = &self.sources[0];
            let edges =
                (own.record.edges(k)).filter(|it| may_hold.is_some() && it.1 != Edge::Child);
            let moved = edges.filter(|it| !own.is_root[it.0 as usize] && !own.is_as_stated(it.0));
            todo.extend(
                moved
                    .map(|it| it.0)
                    .filter(|&to| self.above.waits.insert(to)),
            );
            self.above.waiting.push((k, may_hold));
        }
        self.above.roots = roots;
        let (record, above) = (&self.sources[0].record, &mut self.above);
        let is_root = &self.sources[0].is_root;
        let mut place: crate::hash::Map<u32, usize> = Default::default();
        let mut met: Set<u32> = Set::default();
        for &root in &above.roots {
            let mut stack: Vec<(u32, u32)> =
                met.insert(root).then_some((root, 0)).into_iter().collect();
            while let Some(&(k, next)) = stack.last() {
                match record.edge(k, next) {
                    Some((to, edge)) => {
                        stack.last_mut().expect("not empty").1 += 1;
                        if edge != Edge::Child && above.waits.contains(&to) && met.insert(to) {
                            stack.push((to, 0));
                        }
                    }
                    None => {
                        place.insert(k, place.len());
                        stack.pop();
                    }
                }
            }
        }
        above.waiting.sort_by_key(|it| place[&it.0]);
        let (below, deep) = (&self.now.places.1, &self.sources[0].found.deep);
        let (mut met, mut todo) = (vec![false; record.names()], above.roots.clone());
        while let Some(k) = todo.pop() {
            for (to, _) in record.edges(k).filter(|it| it.1.fetches()) {
                if std::mem::replace(&mut met[to as usize], true) {
                    continue;
                }
                let name = record.name(to);
                let hashed = || {
                    let line = record.rest(to).filter(|line| line.below.is_some());
                    line.is_some_and(|line| match deep[to as usize] == record.deep(to) {
                        true => !line.by_its_head,
                        false => below::Stated::is_there(below, name),
                    }) && (self.now.met_first(name, true))
                        .is_none_or(|(at, _)| at.is_a_steps(&self.now.plain, name))
                };
                match !is_root[to as usize] && (is_absent(name, resolve) || hashed()) {
                    true => above.lower.push(to),
                    false => todo.push(to),
                }
            }
        }
    }

    pub(in crate::session) fn how_many_wait(&self) -> usize {
        self.above.waits.len()
    }

    /// [`Above::in_the_graph`], brought up to the end of the order.
    fn look_at_the_graph(&mut self, end: &AtTheEnd<'_>) {
        let (graph, record) = (end.so_far.graph, &self.sources[0].record);
        let seen = &mut self.above.in_the_graph;
        seen.resize(graph.mods.len(), None);
        for &k in &graph.order[self.above.upto..] {
            let m = &graph.mods[k];
            let name = &*m.text.name;
            let line = record.number(name).and_then(|r| Some((r, record.rest(r)?)));
            // (one that stands is seen as its line has it)
            let stands = |it: &Unread| (it.line.0, it.held) == (0, false);
            if let Some((_, line)) = line
                .as_ref()
                .filter(|_| m.unread.as_deref().is_some_and(stands))
            {
                seen[k] = Some(Seen {
                    face: self.now.ids.as_stated(name, line.face),
                    in_part: end.amiss[k][0],
                    over_in_part: false,
                    at_a_limit: end.amiss[k][1],
                    lost: false,
                    reaches: None,
                });
                continue;
            }
            let mark = |j: usize| (seen[j].as_ref()).and_then(|it| Some(it.face?.graph));
            let counts: Set<usize> = graph.imports_used(k).collect();
            let imports = (graph.imports(k)).map(|j| Some((mark(j)?, counts.contains(&j))));
            let imports: Option<Vec<_>> = imports.collect();
            let content = (end.so_far.content[k].as_ref()).and(self.now.ids.of(name));
            let face = content.zip(imports).map(|(content, imports)| {
                let shown = (graph.nodes.of(name)).map_or(NO_MARK, |node| node.hash(m.is_part()));
                Face {
                    content,
                    graph: graph_mark((name, m.brought_items, shown), imports),
                    holes: end.may_rest.get(&k).map_or(0, MayRest::sum),
                    stands: end.ranks.rank[k] >> HEIGHT_AT,
                    shown,
                }
            });
            // (Where the graph has moved, nothing is lost if the line's mark is that of the record's lines, and the module has all of the line's imports still, none of which has lost anything.)
            let lost = face.is_none_or(|face| {
                line.is_none_or(|(r, line)| {
                    let fetched = || record.edges(r).filter(|it| it.1.fetches());
                    let mark = |(to, edge)| Some((record.face(to)?.graph, edge != Edge::Idle));
                    let stated = || fetched().map(mark);
                    let imports: Set<usize> = graph.imports(k).collect();
                    let still = |to: u32| {
                        (graph.index.get(record.name(to))).is_some_and(|j| {
                            imports.contains(j) && seen[*j].as_ref().is_some_and(|it| !it.lost)
                        })
                    };
                    face.graph != line.face.graph
                        && (stated().collect::<Option<Vec<_>>>().is_none_or(|stated| {
                            graph_mark((name, line.items > 0, line.face.shown), stated)
                                != line.face.graph
                        }) || (line.items > 0 && !m.brought_items)
                            || !fetched().all(|it| still(it.0)))
                })
            });
            seen[k] = Some(Seen {
                face,
                in_part: end.amiss[k][0],
                over_in_part: false,
                at_a_limit: end.amiss[k][1],
                lost,
                reaches: None,
            });
        }
        self.above.upto = graph.order.len();
    }

    pub(super) fn line_it_stands_by(&self, name: &str) -> Option<crate::judged::Rest<'_>> {
        let stands = |s: &'_ Source| s.record.number(name).filter(|k| s.at.contains_key(k));
        (self.sources.iter()).find_map(|s| s.record.rest(stands(s)?))
    }

    /// What is seen now of the module `to` of the own record. `None`: it still waits.
    pub(super) fn seen_now(&self, to: u32, index: &ByName) -> Option<Seen> {
        let own = &self.sources[0];
        let name = own.record.name(to);
        if let Some(&j) = index.get(name) {
            return self.above.in_the_graph[j].clone();
        }
        if self.above.waits.contains(&to) {
            return None;
        }
        if let Some(held) = self.above.held.get(&to) {
