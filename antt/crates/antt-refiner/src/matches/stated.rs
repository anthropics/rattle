// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A clause's left side, from its text and the declared type alone (s6 §6.8, 1).

use super::K;
use super::abbrev::{Shape, Spelled};
use super::witness::{Barred, Walk};
use crate::{Called, Cx, El};
use antt_matches::sem::Covers;
use antt_matches::text::PatStep;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{ArgPat, BinderKind, DeclId, DeclKind, List, Pat, PatHead, PatId, Var};
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::Map;
use antt_values::{ConId, Kind, Lenv, Name, Puts, Scope, Tag, Val, View};
use std::cell::OnceCell;
use std::rc::Rc;

/// What stands at a place of the left side.
#[derive(Clone, Copy)]
pub enum Wanted {
    Pat(PatId),
    /// a part of what a `pattern abbrev` stands for, by its number in `Numbered`
    Spelled(PatId, u32),
    /// such a part of the definition whose mark is held, at blanks for its arguments
    Marked(u32),
    Name(Var),
    Nothing,
}

/// The outermost form of what is wanted.
enum Form {
    /// a name or a blank, and the name of its hypothesis
    Whole(Option<Var>, Option<Var>),
    /// each constructor that it may be
    Con(Vec<ConId>),
    /// the labels, or none of a tuple, and the parts
    Record(Vec<(Option<Name>, Wanted)>),
}

pub fn size(shape: &Shape) -> u32 {
    let (mut todo, mut n) = (vec![shape], 0);
    while let Some(it) = todo.pop() {
        n += 1;
        match it {
            Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
            Shape::Tuple(parts) => todo.extend(parts),
            Shape::Arg(..) => {}
        }
    }
    n
}

/// A node of a shape: a constructor, a tuple, or an argument and whether it has stood before.
#[derive(Clone, Copy)]
enum Node {
    Con(ConId),
    Tuple,
    Arg(usize, bool),
}

/// The nodes of a shape, each with its parts: their places among the fields, and their numbers here.
#[derive(Default)]
pub struct Numbered(OnceCell<Vec<(Node, Vec<(usize, u32)>)>>);

fn parts_of(whole: &Spelled, at: u32) -> (Node, &[(usize, u32)]) {
    let all = whole.numbered.0.get_or_init(|| {
        let (mut todo, mut all) = (vec![&whole.shape], Vec::new());
        while let Some(&it) = todo.get(all.len()) {
            let (node, kids) = match it {
                Shape::Con(c, parts) => (
                    Node::Con(*c),
                    Vec::from_iter(parts.iter().map(|it| (it.0, &it.1))),
                ),
                Shape::Tuple(parts) => (Node::Tuple, parts.iter().enumerate().collect()),
                Shape::Arg(k, again) => (Node::Arg(*k, *again), Vec::new()),
            };
            all.push((
                node,
                kids.iter()
                    .map(|it| it.0)
                    .zip(todo.len() as u32..)
                    .collect(),
            ));
            todo.extend(kids.iter().map(|it| it.1));
        }
        all
    });
    (all[at as usize].0, &all[at as usize].1)
}

impl Wanted {
    fn spelled(el: &mut El, p: PatId) -> Option<(Rc<Spelled>, List<ArgPat>)> {
        let Pat::Con(PatHead::Def(g), args) = el.tree[p] else {
            return None;
        };
        Some((el.spelled_out(g, el.tree.pat_at(p)).ok()?, args))
    }

    fn form(self, el: &mut El) -> Option<Form> {
        el.m.meter.probe();
        let tree = el.tree;
        let p = match self {
            Wanted::Name(x) => return Some(Form::Whole(Some(x), None)),
            Wanted::Nothing => return Some(Form::Whole(None, None)),
            Wanted::Pat(p) => p,
            Wanted::Marked(at) => {
                return Some(match parts_of(el.matches.marked.as_ref()?, at) {
                    (Node::Con(c), _) => Form::Con(vec![c]),
                    (Node::Tuple, parts) => Form::Record(
                        parts
                            .iter()
                            .map(|it| (None, Wanted::Marked(it.1)))
                            .collect(),
                    ),
                    _ => Form::Whole(None, None),
                });
            }
            Wanted::Spelled(p, at) => {
                let (whole, args) = Wanted::spelled(el, p)?;
                return match parts_of(&whole, at) {
                    (Node::Con(c), _) => Some(Form::Con(vec![c])),
                    (Node::Tuple, parts) => {
                        let parts = parts.iter().map(|it| (None, Wanted::Spelled(p, it.1)));
                        Some(Form::Record(parts.collect()))
                    }
                    (Node::Arg(k, false), _)
                        if let Some(&ArgPat::Explicit(p)) = tree[args].get(k) =>
                    {
                        Wanted::Pat(p).form(el)
                    }
                    _ => Some(Form::Whole(None, None)),
                };
            }
        };
        Some(match tree[p] {
            Pat::Blank => Form::Whole(None, None),
            Pat::Var(x) => Form::Whole(Some(x), None),
            Pat::Hyp(x, h) => Form::Whole(Some(x), Some(h)),
            Pat::Tuple(parts) => Form::Record(
                tree[parts]
                    .iter()
                    .map(|&p| (None, Wanted::Pat(p)))
                    .collect(),
            ),
            Pat::Record { parts, .. } => Form::Record(
                tree[parts]
                    .iter()
                    .map(|it| (Some(el.name(it.0.name)), Wanted::Pat(it.1)))
                    .collect(),
            ),
            Pat::Con(PatHead::Con(items), _) => {
                let each = |&item| match el.looks.row(item).kernel {
                    Kernel::Con(c) => Some(el.m.con_id(c.data, c.con)),
                    _ => None,
                };
                Form::Con(tree[items].iter().filter_map(each).collect())
            }
            Pat::Con(PatHead::Def(_), _) => return Wanted::Spelled(p, 0).form(el),
            Pat::Con(PatHead::Own(..), _) => return None,
        })
    }

    /// What it writes for the fields and dimensions of this constructor.
    fn fields(self, el: &mut El, c: ConId) -> Vec<Wanted> {
        el.m.meter.probe();
        let (con, looks, tree) = (el.m.con_of(c).2, el.looks, el.tree);
        let mut all = vec![Wanted::Nothing; con.fields.len() + con.dims as usize];
        let (p, at) = match self {
            Wanted::Pat(p) => (p, 0),
            Wanted::Spelled(p, at) => (p, at),
            Wanted::Marked(at) if let Some(whole) = &el.matches.marked => {
                (parts_of(whole, at).1.iter()).for_each(|&(k, at)| all[k] = Wanted::Marked(at));
                return all;
            }
            _ => return all,
        };
        if let Some((whole, args)) = Wanted::spelled(el, p) {
            let (node, parts) = parts_of(&whole, at);
            if let Node::Arg(k, _) = node
                && let Some(&ArgPat::Explicit(p)) = tree[args].get(k)
            {
                return Wanted::Pat(p).fields(el, c);
            }
            parts
                .iter()
                .for_each(|&(k, at)| all[k] = Wanted::Spelled(p, at));
            return all;
        }
        let Pat::Con(_, args) = tree[p] else {
            return all;
        };
        let row = looks.row(looks.row_of(Kernel::Con(el.wire_con(c))).expect("a row"));
        let names = row.telescope.iter().take(con.fields.len());
        let mut names =
            Vec::from_iter(names.map(|it| it.as_ref().map(|it| (&*it.name, it.instance))));
        names.resize(all.len(), None);
        Left::laid_out(el, &names, args, Some(c))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Step {
    Con(ConId, usize),
    Field(Name),
}

#[derive(Clone)]
struct Place(usize, Vec<Step>);

enum Waits {
    /// a variable stands for the pattern, whose type has no head form yet
    Pattern(Wanted, Place, Val),
    Equation([Val; 3]),
}

/// Variables for names, blanks and what is left out, and what the indices make of them.
pub struct Left<'c> {
    cx: Cx,
    covers: &'c Covers<K>,
    /// not solved, each at its type as it now stands
    open: Vec<Val>,
    solved: Vec<(Val, Val)>,
    now: Puts,
    waits: Vec<Waits>,
    names: Vec<(Var, Val, Val)>,
    /// a field and the name of its hypothesis
    hypotheses: Vec<(Val, Var)>,
    spelled: Vec<Met>,
    /// the patterns that a definition heads, each with the type at which it was met
    heads: Vec<(PatId, Val)>,
}

/// The variables for the arguments that clauses do not match are the same, so that a clause does not pay for the signature.
#[derive(Default)]
pub struct Shared {
    bound: Map<(([u32; 2], Val), Val), (Cx, Val)>,
    parts: Map<[Val; 2], Val>,
}

impl El<'_, '_> {
    /// The codomain at `x`; with none, the domain.
    pub fn part_of_a_pi(&mut self, pi: Val, x: Val) -> Val {
        if let Some(&known) = self.matches.shared_by_clauses.parts.get(&[pi, x]) {
            return known;
        }
        let part = if x == Val::NONE {
            self.m.pi_dom(pi)
        } else {
            self.m.pi_cod(pi, x)
        };
        self.matches.shared_by_clauses.parts.insert([pi, x], part);
        part
    }
}

/// What a part of a `pattern abbrev` matches, and its type: the whole (None), or an argument.
pub type Met = (PatId, Option<usize>, [Val; 2]);

/// The clause cannot be stated.
pub struct Stuck;

/// A left side over Γ and Δ.
pub struct Stated {
    pub cx: Cx,
    /// values and types
    pub columns: Vec<(Val, Val)>,
    /// each with its value and type
    pub names: Vec<(Var, Val, Val)>,
    pub hypotheses: Vec<(Val, Var)>,
    pub spelled: Vec<Met>,
}

/// Of a pattern that may be this constructor's and writes names and blanks alone: for each field its name, and its hypothesis's.
pub fn flat_names(el: &mut El, p: PatId, c: ConId) -> Option<Vec<(Option<Var>, Option<Var>)>> {
    matches!(Wanted::Pat(p).form(el)?, Form::Con(cons) if cons.contains(&c)).then_some(())?;
    let fields = Wanted::Pat(p).fields(el, c);
    let each = |it: Wanted| match it.form(el)? {
        Form::Whole(x, h) => Some((x, h)),
        _ => None,
    };
    fields.into_iter().map(each).collect()
}

/// The constructors that each row writes, from the outside in, at places that the rows share.
#[derive(Default)]
pub struct Writes {
    /// the place around, and the step from it; none for a column
    places: Vec<Option<(usize, Step)>>,
    numbers: Map<(usize, Step), usize>,
    rows: Vec<Vec<(usize, Vec<ConId>)>>,
}

impl Writes {
    pub fn of(el: &mut El, rows: &[Vec<Wanted>]) -> Writes {
        let (mut it, columns) = (Writes::default(), rows.iter().map(Vec::len).max());
        it.places = vec![None; columns.unwrap_or(0)];
        for row in rows {
            let (mut todo, mut all) = (Vec::from_iter(row.iter().copied().zip(0..)), Vec::new());
            todo.reverse();
            while let Some((wanted, at)) = todo.pop() {
                let parts = match wanted.form(el) {
                    Some(Form::Con(cons)) => {
                        let fields = |&c| {
                            wanted
                                .fields(el, c)
                                .into_iter()
                                .zip((0..).map(move |k| Step::Con(c, k)))
                        };
                        let parts = Vec::from_iter(
                            cons.iter().filter(|_| cons.len() == 1).flat_map(fields),
                        );
                        all.push((at, cons));
                        parts
                    }
                    Some(Form::Record(parts)) => {
                        let each = |(k, (label, part)): (usize, (Option<Name>, _))| {
                            (
                                part,
                                Step::Field(label.unwrap_or_else(|| el.m.out().position(k))),
                            )
                        };
                        parts.into_iter().enumerate().map(each).collect()
                    }
                    _ => Vec::new(),
                };
                for (part, step) in parts.into_iter().rev() {
                    let new = it.places.len();
                    let there = *it.numbers.entry((at, step)).or_insert(new);
                    it.places.extend((there == new).then_some(Some((at, step))));
                    todo.push((part, there));
                }
            }
            it.rows.push(all);
        }
        it
    }

    /// The rows before the k-th whose constructors these columns have.
    pub fn before(&self, el: &mut El, k: usize, columns: &[(Val, Val)]) -> Vec<usize> {
        let mut met = Map::default();
        el.m.meter.charge(k as u64 / 16);
        let has = |(_, row): &(_, &Vec<(_, Vec<_>)>)| {
            (row.iter()).all(|(at, cons)| {
                let found = self.at(el, *at, columns, &mut met);
                found.is_some_and(|it| it.1.is_some_and(|c| cons.contains(&c)))
            })
        };
        Vec::from_iter(self.rows[..k].iter().enumerate().filter(has).map(|it| it.0))
    }

    /// The value at a place, with its type and its constructor. What stands around it has the constructor of the step.
    fn at(
        &self,
        el: &mut El,
        at: usize,
        columns: &[(Val, Val)],
        met: &mut Map<usize, Found>,
    ) -> Found {
        if let Some(&known) = met.get(&at) {
            return known;
        }
        el.m.deeper();
        let mut part = |(around, step)| {
            let [v, ty] = self.at(el, around, columns, met)?.0;
            match step {
                Step::Con(c, k) => {
                    let fields = begins_with(el, v, ty)?.1;
                    Some(match k < el.m.con_of(c).2.fields.len() {
                        true => (
                            fields[k],
                            el.m.entry_type(ty, el.m.con_ref(c).at, k, |_, j| fields[j]),
                        ),
                        false => (fields[k], Val::INTERVAL),
                    })
                }
                Step::Field(label) => {
                    let all = el.m.record_fields(ty)?.2;
                    let k = el.m.terms.labels(all).iter().position(|&it| it == label)?;
                    Some((el.m.proj(v, label), el.m.field_type(ty, v, k)))
                }
            }
        };
        let it = match self.places[at] {
            None => columns.get(at).copied(),
            Some(step) => part(step),
        };
        let found = it.map(|(v, ty)| {
            let (v, ty) = (el.m.force(v), el.m.force(ty));
            ([v, ty], begins_with(el, v, ty).map(|it| it.0))
        });
        met.insert(at, found);
        found
    }
}

type Found = Option<([Val; 2], Option<ConId>)>;

/// The constructor and the fields of a head form at a type's.
fn begins_with(el: &mut El, v: Val, ty: Val) -> Option<(ConId, Vec<Val>)> {
    let (c, fields) = match (el.m.view(v), el.m.view(ty)) {
        (View::PathCon(c, _, all), _) => (c, all.from(el.m.con_of(c).1.params.len())),
        (_, View::Data(..)) if !v.neutral() && v.tag() != Tag::Obj => {
            el.m.as_con(v).expect("a constructor")
        }
        _ => return None,
    };
    Some((c, fields.to_vec()))
}

/// Whether the value, of this type, has the pattern's constructors, and these names their values.
pub fn fits(el: &mut El, wanted: Wanted, (v, ty): (Val, Val), names: &[(Var, Val)]) -> bool {
    el.m.deeper();
    match wanted.form(el) {
        None => false,
        Some(Form::Whole(x, _)) => names
            .iter()
            .all(|it| Some(it.0) != x || el.m.force(it.1) == el.m.force(v)),
        Some(Form::Record(parts)) => {
            let ty = el.m.force(ty);
            let Some((.., labels)) = el.m.record_fields(ty) else {
                return false;
            };
            parts.into_iter().enumerate().all(|(k, (label, part))| {
                let label = label.unwrap_or_else(|| el.m.out().position(k));
                let all = el.m.terms.labels(labels);
                all.iter().position(|&it| it == label).is_some_and(|k| {
                    let field = (el.m.proj(v, label), el.m.field_type(ty, v, k));
                    fits(el, part, field, names)
                })
            })
        }
        Some(Form::Con(cons)) => {
            let (v, ty) = (el.m.force(v), el.m.force(ty));
            let Some((c, fields)) = begins_with(el, v, ty) else {
                return false;
            };
            let own = el.m.con_ref(c).at;
            let count = el.m.con_of(c).2.fields.len();
            cons.contains(&c)
                && (wanted.fields(el, c).into_iter().enumerate()).all(|(k, p)| {
                    let of = match k < count {
                        true => el.m.entry_type(ty, own, k, |_, j| fields[j]),
                        false => Val::INTERVAL,
                    };
                    fits(el, p, (fields[k], of), names)
                })
        }
    }
}

impl<'c> Left<'c> {
    pub fn new(cx: Cx, covers: &'c Covers<K>) -> Self {
        Left {
            cx,
            covers,
            open: Vec::new(),
            solved: Vec::new(),
            now: Puts::default(),
            waits: Vec::new(),
            names: Vec::new(),
            hypotheses: Vec::new(),
            spelled: Vec::new(),
            heads: Vec::new(),
        }
    }

    /// The patterns that a definition heads and that were met so far, also where the side cannot be stated.
    pub fn heads(&mut self, el: &mut El) -> Vec<(PatId, Cx, Val)> {
