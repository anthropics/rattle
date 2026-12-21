
















                        let (more, named) = self.parts_of(t);
                        let t = self.bare(id).text();
                        size += more;
                        work.extend(named);
                    .filter(|it| self.terms.mentions(it.1, x, x + 1));
                    .terms()
                    _ => {}
                    _ => {}
                    continue;
                    if seen.insert(id) {
                    let solution = self.bare(id).text();
                    new.insert((0, self.is_a_link(id)));
                    Node::Blank(id) => all.push((t, id, under)),
                    Node::Blank(id) if self.solution(id).is_some() => solved.push((id, head != t)),
                    Node::Moved(inner, [_, ..]) => work.push((inner, None)),
                    Node::Moved(inner, _) if head == t => work.push(inner),
                    order.push(id);
                    self.count_places(solution, seen, places, order);
                    work.push((inner, u32::MAX));
                    }
                .filter(open)
                .filter(|_| !self.row(id).guard && !self.is_an_alias(id));
                .filter(|v| self.reading.solutions.get([v.0]) == 0)
                .solution(id)
                continue;
                cost > 8 * size + (1 << 12)
                if let std::collections::hash_map::Entry::Vacant(new) = places.entry(id) {
                it.0 += u32::from(head != t || !self.place(head).is_home() || it.1);
                let (cost, mut seen) = (self.cost_with(size, &work), Set::default());
                let (mut size, mut work) = self.parts_of(t);
                let given = place
                let head = self.terms.app(t).map_or(t, |it| it.0);
                let it = places.get_mut(&id).expect("met");
                let place = self.place(node);
                let Some(x) = under.filter(|_| l < home).map(|under| home + under - 1 - l) else {
                let t = self.bare(id).text();
                match self.node(head) {
                match self.node(t) {
                nodes.insert(id, self.nodes_in(t));
                self.meter.walk(1);
                self.meter.walk(1);
                self.reading.solutions.put([v.0], u64::from(id.0) + 1);
                size += 1;
                size += u64::from(self.terms.weight(t));
                while let Some((id, _)) = work.pop().filter(|_| cost > 8 * size + (1 << 12)) {
                work.extend((l < place.shared).then_some((inner, l)));
                work.extend((self.terms.kids(t)).map(|(c, more)| (c, under.map(|it| it + more))));
                work.extend(given.map(|it| (inner, it.0)));
                work.extend(self.terms.children(t));
                }
                }
                }
                }
                };
            && !matches!(self.node(t), Node::Blank(_))
            && !self.support(id, false).is_empty()
            && (ALWAYS || {
            && self.force(ty).as_universe().is_some()
            .checked_sub(1)
            .is_closure(v)
            .map(BlankId);
            .then(|| self.terms.weight(self.text_in(v)));
            // (a closed term is written once, wherever it stands)
            _ => {}
            all.saturating_add(if once { 1 + cost / 8 } else { cost })
            data.info().plain && data.params.is_empty() && data.levels == 0
            for &(node, inner, under) in &nodes[&id] {
            if !nodes.contains_key(&id) {
            if !self.terms.hole(t) {
            if let Some(v) = v
            if self.solution(id).is_none() || (home..u32::MAX).contains(&l) || !all.insert((id, l))
            if self.terms.hole(t) && seen.insert((t, under)) {
            let (cost, t) = (self.cost_of_solution(id), self.bare(id).text());
            let data = self.data(self.con_ref(ConId(self.aux(v))).data);
            let home = self.row(id).cx.depth;
            let once = !applied && self.terms.loose(t) == 0;
            let open = |v: &Val| v.tag() > Tag::Lit && v.flags() & !SYM != 0;
            let t = self.folded_reading(&Ren::own(cx), v, ty);
            let v = self
            Node::Blank(id) if self.solution(id).is_some() => {
            Node::Moved(inner, _) if head == t => self.count_places(inner, seen, places, order),
            return known.0;
            return self.as_computed(t);
            return self.folded_reading(&Ren::own(cx), v, ty);
            return self.quote_at(cx, v, ty);
            return true;
            return Vec::new();
            return;
            self.reading.listed += 1;
            ty => ty,
            Val::NONE if let Sort::Kan(l) = self.sort_of(cx.depth, v) => self.universe_at(l),
            Val::NONE if v.neutral() => self.type_of(v),
            {
            {
            }
            }
            }
            }
            }
            }
            }
            } else if seen.insert(t) {
            })
        &mut self,
        (self.terms.children(t).iter()).for_each(|&c| self.count_places(c, seen, places, order));
        (size, solved)
        *left = left.saturating_sub(text.map_or(1, u32::from));
        *left > 0 && self.parts(v).iter().all(|x| self.is_small(x, left))
        all
        all.sorted()
        cost
        id.filter(|&id| !self.row(id).void)
        if !later && (self.reading.readings() < MUCH || self.is_small(v, &mut { LARGE })) {
        if !self.terms.hole(t) || !seen.insert(t) {
        if !self.terms.hole(t) || !self.outgrows(t) {
        if cx.lets != cx.all_lets() {
        if known.1 == now || known.1 == u32::MAX {
        if ty == Val::NONE {
        if v.flags() & !SYM == 0 || v.tag() <= Tag::Lit || leaf(self.kind(v)) || self.is_a_let(v) {
        let (id, _) = self.new_blank(self.outer(cx, cx.bound), ty, u32::MAX);
        let (known, now) = (self.row(id).cost, self.moves() + 1);
        let (mut all, mut work) = (Set::default(), self.blanks.short.sorted());
        let (mut all, mut work, mut seen) = (Vec::new(), vec![(t, Some(0))], Set::default());
        let (mut order, mut places) = (Vec::new(), Map::default());
        let (mut seen, mut work) = (std::mem::take(&mut self.reading.seen), vec![t]);
        let (mut size, mut solved) = (0, Vec::new());
        let (size, solved) = self.parts_of(t);
        let (t, ty) = (self.bare(id).text(), self.row(id).ty);
        let cost = self.through_solution((4, id), 0, |m| m.cost_with(size, &solved));
        let head = self.terms.app(t).map_or(t, |it| it.0);
        let id = (self.reading.solutions.get([v.0]) as u32)
        let lasts = self.open_in_term(t) == Open::Nothing;
        let leaf = |kind| matches!(kind, Kind::Var | Kind::Blank | Kind::Link);
        let mut nodes = Map::default();
        let t = self.bare(id).text();
        let text = self
        let ty = match ty {
        let v = self.kept_for(cx, v, ty, None);
        let v = self.peek(v);
        match self.node(head) {
        order
        order.retain(|id| places[id].0 > 1 && self.cost_of_solution(*id) >= LARGE.into());
        order: &mut Vec<BlankId>,
        places: &mut Map<BlankId, (u32, bool)>,
        seen.clear();
        seen: &mut Set<Tm>,
        self.blank_node(id, cx)
        self.blanks.short.extend(levels.iter().map(|&l| (id, l)));
        self.blanks.solved.len() >= MANY
        self.count_places(t, &mut Set::default(), &mut places, &mut order);
        self.deeper();
        self.deeper();
        self.meter.probe();
        self.names(id, v);
        self.reading.seen = seen;
        self.row_mut(id).cost = (cost, if lasts { u32::MAX } else { now });
        self.terms.hole(t)
        solved.iter().fold(size, |all, &(id, applied)| {
        t: Tm,
        v.tag() == Tag::Con && {
        while let Some(&id) = self.blanks.solved.get(self.reading.listed) {
        while let Some((id, l)) = work.pop() {
        while let Some((t, under)) = work.pop() {
        while let Some(t) = work.pop() {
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
        };
    ) {
    /// `later`: so it does for any value.
    /// `u32::MAX`: any level.
    /// A type that names variables and another solution is another text at each depth.
    /// applied there.
    /// is not read at each depth: a blank stands for it until the term is finished.
    /// links of a chain of types, at two places or more; each after those that it names.
    /// Notes that the blank has lost these levels, though the term that will solve it was written with them.
    /// Of a constructor's value: its type has no parameter, index or level.
    /// Of a term that would outgrow its parts: the large solutions that are applied, stand away from their contexts, or are
    /// Solved blanks, each with a level of its context for which some place gives no term: directly, or since the solution that holds
    /// the blank is put at such a place.
    /// The first blank that was solved by this value.
    /// The nodes of blanks, each under so many binders of the text; none, if it has variables of its own.
    /// The reading of a value of this type, or of one that it tells. Once much has been read, a large value that names variables
    /// The size of a text, and the solved blanks in it, once for each place at which they are another text, and whether they are
    /// Would the term with all solutions put in be many times as large as they are?
    fn cost_of_solution(&mut self, id: BlankId) -> u64 {
    fn cost_with(&mut self, size: u64, solved: &[(BlankId, bool)]) -> u64 {
    fn count_places(
    fn is_small(&mut self, v: Val, left: &mut u32) -> bool {
    fn nodes_in(&mut self, t: Tm) -> Vec<(Tm, BlankId, Option<u32>)> {
    fn outgrows(&mut self, t: Tm) -> bool {
    fn parts_of(&mut self, t: Tm) -> (u64, Vec<(BlankId, bool)>) {
    pub fn applied_twice(&mut self, t: Tm) -> Vec<BlankId> {
    pub fn is_a_link(&mut self, id: BlankId) -> bool {
    pub fn is_short_of(&mut self, id: BlankId, levels: &[u32]) {
    pub fn quote_or_name(&mut self, cx: Cx, v: Val, ty: Val, later: bool) -> Tm {
    pub fn short_somewhere(&mut self) -> Vec<(BlankId, u32)> {
    pub fn solved_by(&mut self, v: Val) -> Option<BlankId> {
    pub(crate) fn shows_its_type(&mut self, v: Val) -> bool {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! left to a blank until a term is finished.
//! What large solutions cost where they are written many times: which are to be functions of their own, and which values are
/// In the build that tries them, all ways of sharing are taken at once.
/// So many blanks make a chain; from this weight on a solution is large.
/// So many values are read where they are met.
const LARGE: u32 = if ALWAYS { 4 } else { 64 };
const MANY: usize = if ALWAYS { 1 } else { 8 };
impl<'h> Machine<'h> {
pub const ALWAYS: bool = cfg!(antt_all_shared);
pub(crate) const MUCH: usize = if ALWAYS { 8 } else { 1 << 14 };
use crate::blank::Open;
use crate::globals::ConId;
use crate::hash::{Map, Set};
use crate::machine::Machine;
use crate::read::Ren;
use crate::scope::Cx;
use crate::term::{BlankId, Node, Tm};
use crate::value::*;
use crate::view::Sort;
}
