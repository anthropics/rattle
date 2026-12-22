










                        (std::slice::from_ref(a), std::slice::from_ref(b))
                        .map_or(Val::INTERVAL, |ty| self.moved(ty.val, &theta));
                        .was_ty
                        None => (*x == to).then_some(())?,
                        on.push((Some(self.refl_at(part.into(), part.into()).val), None));
                        self.scope(|j| j.its_calls(nodes, node, callee, hypothesis, (part, short)));
                        Some(x) => (self.m.terms.var(to) == Some(x - more + under)).then_some(())?,
                        Some(x) if x < more => args[x as usize] = to,
                    (Step::Arg(a), Step::Arg(b)) => {
                    (Step::Dims(a), Step::Dims(b)) => (*a, *b),
                    (Step::Field(a), Step::Field(b)) if a == b => continue,
                    .kids(t)
                    .m
                    .m
                    .map(|(kid, k)| self.with_calls(kid, under + k, pairs, these, done));
                    .map(|it| ([it, call], more)),
                    .moved_by(call, [depth + all - short, depth + under, depth], &put);
                    .terms
                    [fields[k].value.val, fields[k].ty.val],
                    _ => return None,
                    columns: &it.columns,
                    columns: &node.columns,
                    component: it.component,
                    component: None,
                    el.outside_of(rest, [from + more + 1, from + more])
                    equations: it.indices.len(),
                    equations: it.indices.len(),
                    for _ in 0..callee.equations {
                    if !args.is_empty() && el.m.terms.var(*last) == Some(0) =>
                    let found =
                    let ours = node.telescope.iter().find(|it| it.was == row.was);
                    let rest = el.mk(Node::App(f, args));
                    let ty = row
                    level,
                    level: of.0,
                    match self.m.terms.var(*x) {
                    names.push(self.bound(row.was).name);
                    now(self, of)?,
                    ours.unwrap_or(row).held.read(self, &nodes.label.trail)?.0
                    pairs.extend(found.unwrap_or_default());
                    part.into()
                    self.binder(ty, Hint::Nothing).1
                    self.el.component(memo, 2 * r),
                    self.el.mk(Node::Var(self.cx.index(self.el.m.aux(h)))),
                    sort: it.sort.1,
                    sort: it.sort.1,
                    telescope: &it.telescope,
                    telescope: &node.telescope,
                    todo.push((self.el.component(memo, 2 * r + 1), part));
                    }
                    }
                    }
                &self.el.m.con_of(c).3.recs,
                (_, None) => el.m.out().app(whole, &values),
                (None, _) => el.component(whole, callee.component.expect("one")),
                ));
                );
                .chain(beyond),
                .columns
                .expect("the node's own");
                .find(|row| row.part == part)
                .iter()
                .iter()
                .map(|it| self.moved(it.value.val, &theta))
                .smaller(nodes, node, hypotheses, most)
                .telescope
                .then_some(())?;
                .unwrap_or_default()
                _ => continue,
                _ => continue,
                _ => el.mk(Node::ExtApp(whole, &values)),
                _ => None,
                _ => None,
                _ if past || taken && row.place.is_some() => {
                all.extend((all.len() < most).then_some((here, part)));
                continue;
                continue;
                el.outside_of(whole, [cx.depth(), from + more])
                for (x, &to) in these.iter().zip(given) {
                for callee in &callees {
                if all.len() < most && recs[k].as_ref().is_some_and(|it| it.doms == 0) {
                let (depth, all) = (these.1, args.len() as u32);
                let (part, here) = (
                let (these, given) = match both {
                let call = call.expect("a variable of the term was given no value");
                let call = self
                let call = self.m.out().lams(short, call);
                let kids = self
                let kids = Vec::from_iter(kids);
                let labels = self.positions(parts.len());
                let parts = Vec::from_iter((0..parts).map(|k| self.component(t, k)));
                let put = |_: &mut Machine, l: u32| Some(args[(depth + all - 1 - l) as usize]);
                let whole = self.mk(Node::Rec(labels, &parts));
                let whole = self.stepped(call, &steps[taken..]);
                list.push((
                Node::App(f, [args @ .., last])
                None => vec![Callee {
                Part::Below => (Part::InHand, &mut todo),
                Part::Hypothesis(k) => (Part::Field(k), &mut all),
                Part::InHand => {
                Part::Reach | Part::After | Part::Before | Part::Stays => {
                self.fields_at(c, ty, &fields.to_vec()),
                self.m.out().remake(t, &kids)
                self.spine((0..more).fold(served, |t, _| self.m.terms.children(t)[0]));
                self.with_calls(whole, under, pairs, these, done)
                self.with_calls(whole, under, pairs, these, done)
                Some(&Step::Field(f)) if self.m.terms.var(its) == Some(head? + more) => Some(f),
                Some(block) => Vec::from_iter(block.iter().zip(of.1).map(|(it, &level)| Callee {
                {
                }
                }
                }
                }
                }
                }
                }
                })),
                };
                }],
            && el.m.terms.var(*last) == Some(all - more)
            && more > 0
            && short
            (part, sort) = (self.el.m.app(part, x), self.el.m.pi_cod(sort, x));
            (self.cx.depth(), Vec::<(Option<Val>, _)>::new(), Vec::new());
            (self.m.terms.var(its) == Some(head + more) && wanted.iter().rev().zip(0..).take(short).all(last))
            );
            );
            *both = both.map(|t| el.m.out().lams(*more, t));
            .unwrap_or_else(|| el.m.out().lam(names[more as usize], Binder::Term, call));
            // (the last variables may be left out)
            // (what a block's functions give together is the tuple of their calls)
            beyond.extend(past.then_some(value.val));
            call = match el.m.node(call) {
            callee
            else {
            for (hypothesis, part) in self
            for (r, k) in (0..recs.len()).filter(|&k| recs[k].is_some()).enumerate() {
            for both in wanted.iter().zip(&steps) {
            if h.tag() == Tag::Var && wanted.contains(&self.el.m.aux(h)) {
            let (fields, recs) = (
            let (head, beneath) = (head?, |t| (0..more).fold(t, |t, _| self.m.terms.children(t)[0]));
            let (its, steps) =
            let (its, wanted) = self.spine(beneath(served));
            let (NodeKind::Ind(it) | NodeKind::Rec(it)) = &node.kind else {
            let (of, list) = match row.part {
            let (value, ty) = row.held.read(j, &nodes.label.trail)?;
            let (whole, ty) = (self.head(whole)?, self.head(ty)?);
            let callees = match &it.block {
            let dom = self.el.m.pi_dom(sort);
            let h = now(self, row.part)?[0];
            let last = |(step, x): (&Step, u32)| matches!(*step, Step::Arg(a) if self.m.terms.var(a) == Some(x));
            let mut args = vec![t; more as usize];
            let outer = std::mem::replace(&mut self.cx, cx);
            let past = lines && brought(row);
            let row = node
            let short = wanted.len().saturating_sub(steps.len());
            let Some((c, fields)) = self.el.m.as_con(whole).filter(|_| whole.tag() == Tag::Con)
            let taken = past || matches!(row.part, Part::Reach | Part::After);
            let value: V = match row.part {
            let values = Vec::from_iter(step.iter().filter_map(|it| Some(el.quote(cx, it.0?))));
            let x = self.binder(dom, Hint::Nothing).1.val;
            match steps.get(after) {
            more -= 1;
            names.push(self.el.m.name("x"));
            None => {
            None if let parts @ 1.. = self.components_wanted(head, steps.len(), pairs) => {
            None if self.m.terms.var(t).is_some() => t,
            Ok([value.val, ty.expect("a type").val])
            on.extend(taken.then_some((Some(value.val), row.cube)));
            on.push((Some(x), None));
            pairs.extend(
            return known;
            return Ok(Vec::new());
            return t;
            self.cx = outer;
            self.el.m.type_at(cx.k, callee.level),
            self.el.mk(Node::Var(cx.index(callee.level))),
            served.push(whole);
            Some((beneath(call), args, wanted.len() - short, short as u32))
            Some((call, args, taken, short)) => {
            sort = self.head(sort)?;
            theta = theta.and(row.was, value);
            whole = match step[0] {
            whole = shorter;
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
            };
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        ([mut part, ty], short): ([Val; 2], bool),
        (most, short): (usize, bool),
        (self.m.moved_by(t, [from, to, to], &|_, _| None)).filter(|_| !names)
        );
        );
        // (the hypothesis takes a dimension of a goal that is no type as a path does, and the call as a function does)
        // What stands on the hypothesis: values, a cube's by its first dimension; none: a component.
        callee: &Callee,
        cx: Cx,
        done.insert((t, under), new);
        done: &mut Map<(Tm, u32), Tm>,
        for (both, more) in &mut pairs {
        for node in &nodes.list {
        for row in &node.telescope {
        for row in callee.telescope {
        for step in on.chunk_by(|a, b| a.1.is_some() && a.1 == b.1) {
        hypotheses: &[u32],
        hypothesis: Tm,
        if let Some(&known) = done.get(&(t, under)) {
        if self.el.m.part(sort, 1) != Val::nat(callee.sort.into()) {
        if self.m.terms.mask(t) & bits(these.0, these.1 + under) == 0 {
        let (cx, mut more) = (self.cx, self.cx.depth() - from);
        let (el, mut served) = (&mut *self.el, Vec::new());
        let (f, ty) = (
        let (from, mut on, mut names) =
        let (head, steps) = self.spine(t);
        let (mut all, mut todo) = (Vec::new(), Vec::new());
        let (mut pairs, all) = (vec![([whole, call], more)], more);
        let (mut theta, mut beyond) = (self.numbered(Vec::new()), Vec::new());
        let brought = |row: &Present<K>| row.part == Part::BroughtIn;
        let columns = Vec::from_iter(
        let fits = pairs.iter().find_map(|&([served, call], more)| {
        let head = head.filter(|x| these.0.contains(&(these.1 - 1 - x)));
        let head = self.m.terms.var(head).and_then(|x| x.checked_sub(under));
        let label: Name = self.m.out().position(nth);
        let lines = (callee.telescope.iter()).any(|row| brought(row) && row.cube.is_some());
        let mut call = el.applied(cx, f, ty, &columns).0;
        let mut pairs = Vec::new();
        let mut sort = self.head(ty)?;
        let mut whole = el.m.shift(hypothesis, more);
        let names = self.m.terms.mentions(t, 0, from - to);
        let new = match fits {
        let now = |j: &mut Self, part| {
        let wants = |&([served, _], more): &Pair| {
        most: usize,
        new
        node: &NodeRecord<K>,
        node: &NodeRecord<K>,
        nodes: &Nodes<K>,
        nodes: &Nodes<K>,
        nodes: &Nodes<K>,
        of: (u32, &[u32]),
        Ok(all)
        Ok(pairs)
        on.extend(callee.component.map(|_| (None, None)));
        pairs
        pairs: &[Pair],
        self.m.deeper();
        self.mk(Node::Proj(of, label))
        Set::from_iter(pairs.iter().filter_map(wants)).len()
        t: Tm,
        these: (&[u32], u32),
        under: u32,
        wanted: &[u32],
        while let (Node::App(_, [.., last]), Some(shorter)) = (el.m.node(whole), served.pop())
        while let Some((memo, [whole, ty])) = todo.pop() {
        while self.kind(sort) == Some(Kind::Pi) {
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
        });
        };
        };
        };
    ) -> Ask<Vec<(Tm, [Val; 2])>> {
    ) -> Ask<Vec<Pair>> {
    ) -> Tm {
    ) -> Vec<Pair> {
    /// field, its hypothesis at `2r` and the memo beneath it at `2r + 1`.
    /// function and its block stand in `cx`.
    /// How many components of this hypothesis the pairs take after so many steps.
    /// Of each of these hypotheses, at `most` parts of an argument; the longest application comes first. `of`: the levels at which the
    /// that fits no pair stays.
    /// The recursive parts of the node's argument, each with its type and after the hypothesis at it. A memo holds, for the r-th recursive
    /// The term of the first depth at the second, if it names no variable between.
    /// The term, which stands under `under` more variables than the pairs, with calls for these hypotheses (levels, at that depth). One
    /// With a variable for each argument that a call may choose; if `short`, then with the last of them left off, one by one.
    columns: &'a [ColumnThen<K>],
    component: Option<usize>,
    equations: usize,
    fn component(&mut self, of: Tm, nth: usize) -> Tm {
    fn components_wanted(&self, head: Option<u32>, after: usize, pairs: &[Pair]) -> usize {
    fn its_calls(
    fn outside_of(&mut self, t: Tm, [from, to]: [u32; 2]) -> Option<Tm> {
    fn smaller(
    level: u32,
    pub fn as_calls(
    pub fn with_calls(
    sort: u32,
    telescope: &'a [Present<K>],
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A hypothesis at its arguments, as the call whose value it is: matches 11.8 read backward.
/// The function that is called, as the node keeps it.
/// The hypothesis at arguments and the call, both under so many λs.
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
pub type Pair = ([Tm; 2], u32);
struct Callee<'a> {
use antt_matches::sem::{Ask, Hint, Sem};
use antt_matches::state::{ColumnThen, NodeKind, NodeRecord, Nodes, Part, Present};
use antt_values::hash::{Map, Set};
use antt_values::{Binder, Kind, Machine, Name, Node, Tag, Tm, Val};
use crate::{Cx, El};
use super::calls::Step;
use super::clauses::bits;
use super::{Judge, K, V};
}
}
}
