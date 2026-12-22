








                            *it = Role::Motive(eliminator(head, k, own.clone()).1);
                        cases = Some((sort.data, first..1 + data.elim_shared()));
                        con: (k - cases.start) as u32,
                        data: *data,
                        for (it, k) in motives.zip(0..data.nsorts() as u32) {
                        let first = 1 + data.nparams() + data.nsorts();
                        let motives = roles.iter_mut().skip(1 + data.nparams());
                        let own = kids.iter().skip(1).take(data.elim_shared()).map(|it| it.0);
                        roles.fill(Role::Step);
                        ways.len() - 1
                        ways.push([&ways[way][..], &[con]].concat());
                        }
                    *next.entry((way, con)).or_insert_with(|| {
                    _ => {}
                    head = f;
                    kids.push((x, 0));
                    let con = ConRef {
                    Tm::Def(d, _) if g.def(d).is_some_and(|d| d.name.ends_with("rec_below")) => {
                    Tm::Elim(sort, _) if let Some(data) = g.data(sort.data) => {
                    }
                    }
                    })
                    };
                (0, 0)
                (own, depth)
                _ => way,
                _ if known.len() >= MOST_APART || way == LOST => LOST,
                continue;
                done.push(it);
                each.map(|(k, ((kid, under), role))| (kid, (depth + under, way(k)), role, None)),
                kids.clear();
                kids.push((head, 0));
                kids.reverse();
                let mut head = t;
                match ts.get(head) {
                roles = vec![Role::Other; kids.len()];
                roles[2] = role;
                Some((data, cases)) if cases.contains(&k) => {
                while let Tm::App(f, x) = ts.get(head) {
                }
                }
                }
            && (depth <= MOST_AROUND && way != LOST || role == Role::Step)
            );
            _ => ts.rebuild(t, &new),
            _ if new == kids => t,
            continue;
            if let Some(&it) = known.get(&(t, at, role)) {
            if let Tm::App(..) = ts.get(t) {
            let (mut roles, mut cases) = (vec![Role::Other; kids.len()], None);
            let (own, around) = if let Role::Motive(own) = role {
            let around = (1..=around).map(|i| (digits[0], ts.add(Tm::Var(Ix(i)))));
            let cases = ways.get(way).map_or(&[][..], |it| it);
            let each = kids.into_iter().zip(roles).enumerate().rev();
            let mark = Vec::from_iter(number.chain(around));
            let mut kids = ts.children_under(t);
            let mut way = |k: usize| match &cases {
            let n = all.numbered(((b, own), cases.into()));
            let number = (0..PLACES).map(|k| (digits[n >> (3 * k) & 7], itself));
            new[0] = ts.add(Tm::The(ts.add(Tm::Rec(ts.fields(&mark))), new[0]));
            Tm::App(..) => (new[1..].iter()).fold(new[0], |f, &x| ts.add(Tm::App(f, x))),
            work.extend(
            work.push((t, at, role, Some(kids.iter().map(|it| it.0).collect())));
            }
            }
            } else if let (Tm::Let(..), Role::Step) = (ts.get(t), role) {
            } else {
            };
            };
        _ => None,
        done.push(it);
        if let (Tm::Lam(_, b), Role::Motive(_) | Role::Step) = (ts.get(t), role)
        known.insert((t, at, role), it);
        let it = match ts.get(t) {
        let mut new = done.split_off(done.len() - kids.len());
        let Some(kids): Option<Vec<TmId>> = kids else {
        Node::Rec(labels, _) => Some((m.terms.labels(labels), body)),
        return None;
        return None;
        {
        }
        };
        };
    /// what is handed to a data type's `rec_below`
    /// with the eliminator's digest
    all: &'a Marked,
    clippy::disallowed_methods,
    done[0]
    f: Val,
    let (labels, _) = under(m, body)?;
    let (marked, cases) = all.get(n)?;
    let (mut ways, mut next) = (vec![Vec::new()], Map::<_, usize>::default());
    let (mut work, mut done) = (vec![(body, (0, 0), Role::Other, None)], Vec::new());
    let antt_values::View::Lam(_, body) = m.view(f) else {
    let digit = |x| DIGITS.iter().position(|it| *it == m.text_of(x));
    let digits = DIGITS.map(|it| ts.name(it));
    let itself = ts.add(Tm::Def(d, ts.level_args(&levels)));
    let levels = 0..g.def(d).expect("it is held").level_params;
    let levels = Vec::from_iter(levels.map(|k| ts.level(Level::param(LevelParam(k), 0))));
    let mut known: Map<_, TmId> = Map::default();
    let n = (labels[..PLACES].iter().rev()).try_fold(0, |n, &x| Some(n << 3 | digit(x)?))?;
    let Node::The(mark, body) = m.node(t) else {
    let ts = g.terms();
    m: &Machine<'_>,
    m: &Machine<'h>,
    match m.node(mark) {
    Motive(u64),
    Other,
    reason = "it reads what the body in hand names; whoever unfolds the body has read that"
    Some((*marked, (labels.len() - PLACES) as u32, cases))
    Step,
    t: antt_values::Tm,
    while let Some((t, at @ (depth, way), role, kids)) = work.pop() {
    }
    }
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[expect(
) -> Option<(&'h [antt_values::Name], antt_values::Tm)> {
) -> Option<(Eliminator, u32, &'a [ConRef])> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`elab/shown_calls.rs`). The machine has one node for equal texts, and a closure holds only what its text names. So the bodies
//! A stuck eliminator is known by the node of its motive in a definition's body, and by all that was in scope there
//! its first labels spell a number, which stands for the node `b` and the eliminator, over the definition itself, so that the closure keeps its
//! levels and symbols; its other fields are the variables around the λ.
//! that it gets for what is shown have a mark under such a λ, `λ x. the MARK b`, which evaluation drops. The mark is a record:
/// Of a text: its mark's fields and what stands under the mark.
/// Of the closure of a marked λ: what it marks, how many variables are around it, and in which cases it stands.
/// One node in several cases gets a mark in each, until so many nodes have been met; from then on an eliminator gets none.
/// The marked nodes, by their numbers, each with the constructors of the cases in which it stands.
/// Under more binders than these an eliminator gets no mark, and is shown as it is.
const DIGITS: [&str; 8] = ["_", "*", "0", "j", "w", "x", "y", "z"];
const LOST: usize = usize::MAX;
const MOST_APART: usize = 1 << 16;
const MOST_AROUND: u32 = 256;
const PLACES: usize = 10;
enum Role {
pub(crate) type Marked = Appended<(Eliminator, Box<[ConRef]>)>;
pub(super) fn marked(g: &Globals, (d, body): (DefId, TmId), all: &Marked) -> TmId {
pub(super) fn of<'a>(
pub(super) fn under<'h>(
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, DefId, Ix, Tm, TmId};
use antt_values::{Machine, Node, Val};
use crate::appended::Appended;
use crate::elab::shown_calls::{Eliminator, eliminator};
use crate::hash::Map;
}
}
}
}
