// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns that a definition heads: written out as what its call computes to, and held to be that call (s4 §4.10).

use super::drive::{Left as Left_, Text};
use super::stated::{Left, Wanted};
use super::{Judge, K, V};
use crate::wait::{Ends, Late, Mark, Role, Site};
use crate::{Called, Cx, El, Out, Res};
use antt_matches::sem::*;
use antt_matches::text::{ClauseId, Labels, Named, Pat};
use antt_matches::why::Why;
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{BlankOrigin, DependsOnUnadmitted, LevelOrigin, Matter, Scope, Thing};
use antt_tree::rows::{Block, Kernel};
use antt_tree::syntax::{self, ArgPat, List, PatHead, PatId};
use antt_tree::{Finding, Item, Place as At};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, DefId, Lenv, Name, Node, Ren, Tm, Val, View};
use std::cmp::Reverse;
use std::rc::Rc;

/// A goal of more parts stays as it is.
const GOAL_PARTS: usize = 4096;

/// What the call comes to.
pub enum Shape {
    /// with its explicit fields, each by its position
    Con(ConId, Vec<(usize, Shape)>),
    Tuple(Vec<Shape>),
    /// the explicit argument of this number, and whether it has stood before
    Arg(usize, bool),
}

/// Frees by a loop, since a call may come to a value of any depth.
impl Drop for Shape {
    fn drop(&mut self) {
        let parts = |it: &mut Shape, todo: &mut Vec<Shape>| match it {
            Shape::Con(_, parts) => todo.extend(parts.drain(..).map(|it| it.1)),
            Shape::Tuple(parts) => todo.append(parts),
            Shape::Arg(..) => {}
        };
        let mut todo = Vec::new();
        parts(self, &mut todo);
        while let Some(mut it) = todo.pop() {
            parts(&mut it, &mut todo);
        }
    }
}

pub struct Spelled {
    pub shape: Shape,
    pub takes: usize,
    /// the places of these arguments among all
    places: Vec<usize>,
    pub numbered: super::stated::Numbered,
    ends_in: Val,
}

fn no(item: Item, why: NoPattern, at: At) -> Finding {
    none(Thing::Item(item), why, at)
}

fn none(definition: Thing, why: NoPattern, at: At) -> Finding {
    Scope::DefinitionIsNoPattern { definition, why }.at(at)
}

/// A definition at its levels, with the parameters of the blocks that it shares with the place.
struct Head {
    it: (Thing, At),
    d: (DefId, Lenv),
    shared: Vec<Val>,
    /// at these
    ty: Val,
    /// which places of its telescope a pattern writes
    written: Vec<bool>,
    /// the places that only the types may tell: a `use` line may give them
    of_the_line: usize,
}

impl Shape {
    /// An argument stands in it a second time.
    fn repeats(&self) -> bool {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Tuple(parts) => todo.extend(parts),
                Shape::Arg(_, true) => return true,
                Shape::Arg(..) => {}
            }
        }
        false
    }

    /// The first place of argument `k` is a component.
    fn has_in_a_tuple(&self, k: usize) -> bool {
        let mut todo = vec![self];
        while let Some(it) = todo.pop() {
            match it {
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Tuple(parts)
                    if parts
                        .iter()
                        .any(|it| matches!(*it, Shape::Arg(j, false) if j == k)) =>
                {
                    return true;
                }
                Shape::Tuple(parts) => todo.extend(parts),
                Shape::Arg(..) => {}
            }
        }
        false
    }

    pub fn pattern(&self, el: &mut El, args: &[Pat<K>], at: At) -> Pat<K> {
        el.m.deeper();
        el.m.holds_beside(2 * size_of::<Pat<K>>());
        match self {
            Shape::Con(c, parts) => {
                let names = &el.m.con_of(*c).2.names;
                let instances = Vec::from_iter(
                    (0..names.len()).filter(|&k| el.hidden_field(*c, k) == Some(true)),
                );
                let each = |k: usize| Named {
                    positions: vec![Some(k)],
                    name_at: at,
                    pat: Pat::Variable {
                        name: el.unwritten(names[k]),
                        at,
                    },
                    after: 0,
                    passed_over: true,
                };
                Pat::Con {
                    cons: vec![*c],
                    named: instances.into_iter().map(each).collect(),
                    explicit: parts.iter().map(|it| it.1.pattern(el, args, at)).collect(),
                    at,
                }
            }
            Shape::Tuple(parts) => {
                let parts = parts.iter().map(|it| it.pattern(el, args, at)).collect();
                Pat::Tuple {
                    parts,
                    labels: Labels::places(),
                    at,
                }
            }
            Shape::Arg(k, false) => args[*k].clone(),
            Shape::Arg(_, true) => Pat::Blank {
                at,
                determined: true,
            },
        }
    }
}

impl El<'_, '_> {
    fn defined(&mut self, item: Item, at: At) -> Res<DefId> {
        match self.looks.row(item).kernel {
            Kernel::Def(d) | Kernel::Sealed(d) if !self.looks.stands_by_its_signature(d) => {
                Ok(self.m.def_id(d))
            }
            _ => Err(DependsOnUnadmitted::NotAdmitted {
                item: Thing::Item(item),
            }
            .at(at)),
        }
    }

    /// What the definition's call at variables computes to under the group's line.
    pub fn spelled_out(&mut self, item: Item, at: At) -> Res<Rc<Spelled>> {
        if let Some(known) = self.matches.spelled.get(&item) {
            return Ok(known.clone());
        }
        let (cx, line) = (self.empty_cx(), self.decls.line.clone());
        let cx = self.unfolding(cx, &line);
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let written =
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
        let places = Vec::from_iter(row.telescope.iter().enumerate().map(written));
        let made = self
            .spelling(cx, d, &places)
            .map_err(|why| no(item, why, at))?;
        let made = Rc::new(made);
        self.matches.spelled.insert(item, made.clone());
        Ok(made)
    }

    /// `places`: which of them a pattern writes.
    pub fn spelling(&mut self, cx: Cx, d: DefId, places: &[bool]) -> Result<Spelled, NoPattern> {
        let (zero, levels) = (self.m.level_nat(0), self.m.levels_of(d));
        let lv = Lenv::new(self.m.levels(&vec![zero; levels as usize]), cx.k.held());
        let (mut ty, mut inner) = (self.m.def_type(d, lv), cx);
        let (mut args, mut explicit) = (Vec::new(), Vec::new());
        let mut body = self.m.body_text(d, cx.k.held());
        for &written in places {
            ty = self.m.former(ty);
            let dom = self.m.pi_dom(ty);
            if matches!(self.m.view(dom), View::ProofSort(_)) {
                break;
            }
            // (by the name that the clause gives it)
            let mut name = self.m.terms.binder(self.m.text_in(ty));
            if let Some((t, Node::Lam(_, rest))) = body.take().map(|t| (t, self.m.node(t))) {
                (name, body) = (self.m.terms.binder(t), Some(rest));
            }
            let x;
            (inner, x) = self.bind(inner, Called::Hint(name), dom);
            explicit.extend(written.then_some((x, false)));
            args.push(x);
            ty = self.m.pi_cod(ty, x);
        }
        let call = self.m.call_value(d, lv, &args);
        let shape = self.shape_of(inner, call, &mut explicit, true)?;
        if let Some(k) = explicit.iter().position(|it| !it.1) {
            return Err(NoPattern::Leaves {
                argument: k as u32 + 1,
            });
        }
        Ok(Spelled {
            shape,
            takes: explicit.len(),
            places: (0..args.len()).filter(|&k| places[k]).collect(),
            numbered: Default::default(),
            ends_in: ty,
        })
    }

    /// Where an argument stands again, what the pattern matches at the definition's own type is its call. Where an index equation is
    /// stuck here, that is left to each use.
    pub fn repeats_are_forced(
        &mut self,
        mut cx: Cx,
        it: (Thing, At),
        (d, spelled): (DefId, Spelled),
        (written, shared): (Vec<bool>, usize),
    ) -> Res {
        if !spelled.shape.repeats() {
            return Ok(());
        }
        let levels = (0..self.m.levels_of(d)).map(|k| self.m.level_param(k));
        let levels = Vec::from_iter(levels);
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let (mut ty, mut args, mark) = (self.m.def_type(d, lv), Vec::new(), self.mark());
        for _ in 0..shared {
            let (pi, x);
            pi = self.m.former(ty);
            let dom = self.m.pi_dom(pi);
            (cx, x) = self.bind(
                cx,
                Called::Hint(self.m.terms.binder(self.m.text_in(pi))),
                dom,
            );
            args.push(x);
            ty = self.m.pi_cod(pi, x);
        }
        let mut wanted = vec![Wanted::Nothing; written.len() - shared];
        wanted.push(Wanted::Marked(0));
        let spelled = Rc::new(spelled);
        self.matches.marked = Some(spelled.clone());
        let left = Left::new(cx, &Vec::new()).state(self, ty, &wanted, false);
        self.matches.marked = None;
        let Ok(left) = left else {
            return Ok(());
        };
        let (v, of) = *left.columns.last().expect("what is matched");
        let mut given = vec![[Val::NONE; 2]; spelled.takes];
        if !self.shows(&spelled.shape, v, of, &mut given) {
            return Ok(());
        }
        let head = Head {
            it,
            d: (d, lv),
            shared: args,
            ty,
            written,
            of_the_line: 0,
        };
        let held = self.call_is(left.cx, head, [v, of], &given, mark);
        held.map(drop).map_err(|no| match no.matter {
            Matter::Scope(Scope::DefinitionIsNoPattern {
                why: NoPattern::MatchesMore { matched },
                ..
            }) => none(it.0, NoPattern::Twice { matched }, it.1),
            _ => no,
        })
    }

    fn shape_of(
        &mut self,
        cx: Cx,
        v: Val,
        args: &mut [(Val, bool)],
        head: bool,
    ) -> Result<Shape, NoPattern> {
        self.m.deeper();
        // (a value that is shared is written out)
        self.m.meter.walk(4);
        self.m.holds_beside(size_of::<(usize, Shape)>());
        let v = self.m.force(v);
        match self.m.view(v) {
            _ if self.m.is_native(v) => Err(NoPattern::StopsAtALiteral {
                at: self.show(cx, v),
            }),
            View::Con(c, fields) => {
                let explicit = Vec::from_iter(
                    (0..fields.len()).filter(|&k| self.hidden_field(c, k).is_none()),
                );
                let mut parts = Vec::with_capacity(explicit.len());
                for k in explicit {
                    parts.push((k, self.shape_of(cx, fields.get(k), args, false)?));
                }
                Ok(Shape::Con(c, parts))
            }
            View::Rec(labels, fields)
                if fields.len() != 1 && labels == self.positions(fields.len()) =>
            {
                let each = |part| self.shape_of(cx, part, args, false);
                Ok(Shape::Tuple(
                    fields.iter().map(each).collect::<Result<_, _>>()?,
                ))
            }
            _ if let Some(k) = args.iter().position(|it| it.0 == v).filter(|_| !head) => {
                Ok(Shape::Arg(k, std::mem::replace(&mut args[k].1, true)))
            }
            _ => Err(NoPattern::Stops {
                at: self.show(cx, v),
            }),
        }
    }

    /// `spelled_out` of the definition that heads this pattern, which is to give it its explicit arguments.
    pub fn spelled_for(&mut self, p: PatId, item: Item, args: List<ArgPat>) -> Res<Rc<Spelled>> {
        let at = self.tree.pat_at(p);
        let (it, explicit) = (self.spelled_out(item, at)?, |it| {
            matches!(it, &ArgPat::Explicit(_))
        });
        let (arguments, tree) = (it.takes as u32, self.tree);
        let hypothesis = |(k, arg): (usize, &ArgPat)| matches!(*arg, ArgPat::Explicit(p) if matches!(tree[p], syntax::Pat::Hyp(..)) && it.shape.has_in_a_tuple(k));
        match args.len() == it.takes
            && tree[args].iter().all(explicit)
            && !tree[args].iter().enumerate().any(hypothesis)
        {
            true => Ok(it),
            false => Err(no(item, NoPattern::Takes { arguments }, at)),
        }
    }

    /// Before the group is read.
    pub fn write_out_the_patterns(&mut self) -> Res {
        let (tree, mut all) = (self.tree, Vec::new());
        for p in (0..tree.pats()).rev().map(PatId::new) {
            if let syntax::Pat::Con(PatHead::Def(g), args) = tree[p] {
                let it = self.spelled_for(p, g, args)?;
                let row = self.looks.row(g);
                let plain = row.level_names.is_empty()
                    && matches!(row.kernel, Kernel::Def(_))
                    && !row.telescope.iter().flatten().any(|it| it.instance)
                    && self.shows_its_parameters(g, tree.pat_at(p))?;
                all.extend(plain.then_some((g, tree.pat_at(p), it)));
            }
        }
        let size = |it: &Spelled| Reverse(super::stated::size(&it.shape));
        all.sort_by_key(|it| (size(&it.2), &self.looks.row(it.0).name));
        all.dedup_by_key(|it| it.0);
        self.matches.named = all.into();
        Ok(())
    }

    /// The type in which the definition ends, as it is written, names each parameter of its blocks.
    fn shows_its_parameters(&mut self, g: Item, at: At) -> Res<bool> {
        let (d, row, mut under) = (self.defined(g, at)?, self.looks.row(g), 0);
        let mut ty = self.m.type_text(d);
        while let (true, Node::Pi(_, rest)) = (under < row.telescope.len() as u32, self.m.node(ty))
        {
            (ty, under) = (rest, under + 1);
        }
        let named = |k| k < under && self.m.terms.mentions(ty, under - 1 - k, under - k);
        Ok((0..row.block_params()).all(named))
    }

    pub fn heads_no_case(&self, item: Item, at: At) -> Finding {
        no(item, NoPattern::NoConstructorForACase, at)
    }

    /// What was matched, with the arguments that were read off it, is the definition's call.
    fn is_the_call(
        &mut self,
        cx: Cx,
        it: (Item, At),
        matched: [Val; 2],
        given: &[[Val; 2]],
    ) -> Res<Val> {
        let mark = self.mark();
        let head = self.head_of_a_pattern(cx, it)?;
        self.call_is(cx, head, matched, given, mark)
    }

    fn head_of_a_pattern(&mut self, cx: Cx, (item, at): (Item, At)) -> Res<Head> {
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let head = Thing::Item(item);
        let origin = LevelOrigin::Argument {
            head,
            param: Thing::None,
        };
        let shared = row
            .shared_with(&self.looks.around().blocks)
            .unwrap_or_default();
        let mut levels = Vec::new();
        for k in 0..row.level_names.len() as u32 {
            let l = match k < shared.0 {
                true => self.m.level_param(k),
                false => self.level_blank(at, origin),
            };
            levels.push(self.joined(item, &levels, l, k >= shared.0));
        }
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let (mut ty, mut args) = (self.m.def_type(d, lv), Vec::new());
        for k in 0..shared.1 as usize {
            let pi = self.m.former(ty);
            let dom = self.m.pi_dom(pi);
            args.push(self.block_parameter_at(cx, k, dom, at)?);
            ty = self.m.pi_cod(pi, args[k]);
        }
        let written =
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
        Ok(Head {
            it: (head, at),
            d: (d, lv),
            shared: args,
            ty,
            written: row.telescope.iter().enumerate().map(written).collect(),
            of_the_line: Block::to_the_last_named(&row.blocks).1 as usize,
        })
