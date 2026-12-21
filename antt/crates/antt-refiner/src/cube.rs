// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Dimensions, cofibrations and cubical terms (s4 §4.8).

use crate::face::{Carried, Meeting};
use crate::hover::Noted;
use crate::wait::{Speaks, Until};
use crate::{Called, Cx, El, Goal, Named, Out, Res, told};
use antt_tree::Place;
use antt_tree::finding::parts::{ForTheKernel, Former, NoDimension, Sortless};
use antt_tree::finding::{
    Blank, CannotInfer, ExpectedDataType, ExpectedType, KernelRejected, Shown, Thing, TypeMismatch,
};
use antt_tree::made::{Dead, Hovered, Shows};
use antt_tree::syntax::{Coercion, Cof, CofId, Dim, List, Marks, Tm as Text, TmId, Tube, Var};
use antt_values::{At, Held, Kind, Node, Subst, Tm, Val, View};

/// The variables that the `∀`s around bind.
struct Foralls<'a>(Var, Option<&'a Foralls<'a>>);

impl<'h> El<'_, 'h> {
    /// A variable that may be a dimension or a cofibration, and its type.
    fn sorted(&mut self, cx: Cx, x: Var) -> Option<(Out, Val)> {
        let known = matches!(self.named(cx, x)?, Named::Level(_) | Named::Term { .. });
        known.then(|| self.variable(cx, x, self.tree[x].at).ok())?
    }

    fn end(&mut self, one: bool) -> Out {
        let (node, val) = if one {
            (Node::One, Val::ONE)
        } else {
            (Node::Zero, Val::ZERO)
        };
        Out {
            tm: self.mk(node),
            val,
        }
    }

    /// Of a variable that a host has given as a dimension: it is read as nothing else.
    pub fn built_as_a_dimension(&self, e: TmId) -> bool {
        self.tree.marks(e).has(Marks::DIMENSION)
    }

    /// A dimension (s4 §4.1).
    pub fn dim(&mut self, cx: Cx, e: TmId) -> Res<Out> {
        let at = self.tree.at(e);
        self.hover(cx, || Noted::Plain(Hovered::Node(e), Shows::Dimension));
        self.mark_read_as_a_dimension(e);
        let found = match self.tree[e] {
            Text::End(one) => return Ok(self.end(one)),
            Text::Blank => return Err(CannotInfer::BlankForADimension.at(at)),
            Text::Var(x) => match self.sorted(cx, x) {
                Some((out, Val::INTERVAL)) => {
                    self.hover_name(cx, Hovered::Head(e), Val::INTERVAL);
                    return Ok(out);
                }
                Some((_, ty)) => match self.open_or_shown(cx, ty) {
                    Ok(waits_on) => NoDimension::VariableOfAnOpenType { waits_on },
                    Err(actual) => NoDimension::VariableOfAnotherType { actual },
                },
                None => NoDimension::NoVariableHere,
            },
            Text::Numeral(_) => NoDimension::Number,
            Text::Cof(_) => NoDimension::Connection,
            _ => NoDimension::AnotherForm,
        };
        Err(TypeMismatch::DimensionExpected { found }.at(at))
    }

    /// The blank on which the type's head form is stuck.
    pub fn stuck_on(&mut self, ty: Val) -> Option<Blank> {
        let head = self.m.former(ty);
        self.m.blocker(head).map(told::blank)
    }

    /// The blank on which the type is stuck, or else the type to show.
    pub fn open_or_shown(&mut self, cx: Cx, ty: Val) -> Result<Blank, Shown> {
        self.stuck_on(ty).ok_or_else(|| self.show(cx, ty))
    }

    /// The head form is a blank under arguments, projections and eliminators alone.
    pub fn headed_by_a_blank(&mut self, head: Val) -> bool {
        let on = self.m.principal_of(head);
        self.m.kind_of(on) == Some(Kind::Blank)
    }

    /// A cofibration (s4 §4.1).
    pub fn cof(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
        self.hover(cx, || {
            Noted::Plain(Hovered::Formula(at), Shows::Cofibration)
        });
        self.formula(cx, phi, at)
    }

    fn connected(&mut self, and: bool, a: Out, b: Out) -> Out {
        let (tm, val) = match and {
            true => (Node::And(a.tm, b.tm), self.m.cof_and(a.val, b.val)),
            false => (Node::Or(a.tm, b.tm), self.m.cof_or(a.val, b.val)),
        };
        let tm = self.mk(tm);
        Out { tm, val }
    }

    /// The formula without the clauses that name one of these variables. No clause absorbs another.
    fn without(&mut self, cx: Cx, phi: CofId, at: Place, all: &Foralls) -> Res<Out> {
        self.m.deeper();
        let bound = |d| std::iter::successors(Some(all), |it| it.1).any(|it| d == Dim::Var(it.0));
        if let (Cof::Forall(i, _), true) = (self.tree[phi], self.mode.hovers) {
            self.uncounted(|el| el.bind(cx, Called::Var(i), Val::INTERVAL));
        }
        let holds = match self.tree[phi] {
            Cof::Forall(i, body) => return self.without(cx, body, at, &Foralls(i, Some(all))),
            Cof::Eq(Dim::Zero, Dim::One) | Cof::Eq(Dim::One, Dim::Zero) => false,
            Cof::Eq(r, s) if r == s || bound(r) || bound(s) => {
                for d in [r, s].into_iter().filter(|&d| !bound(d)) {
                    self.written_dim(cx, d, at)?;
                }
                r == s
            }
            Cof::And(a, b) | Cof::Or(a, b) => {
                let and = matches!(self.tree[phi], Cof::And(..));
                let (a, b) = (self.without(cx, a, at, all)?, self.without(cx, b, at, all)?);
                return Ok(match (and, self.m.node(a.tm), self.m.node(b.tm)) {
                    (true, Node::Bot, _) | (true, _, Node::Top) | (false, _, Node::Bot) => a,
                    (true, _, Node::Bot) | (true, Node::Top, _) | (false, Node::Bot, _) => b,
                    _ => self.connected(and, a, b),
                });
            }
            _ => return self.formula(cx, phi, at),
        };
        let (node, val) = match holds {
            true => (Node::Top, Val::TOP),
            false => (Node::Bot, Val::BOT),
        };
        let tm = self.mk(node);
        Ok(Out { tm, val })
    }

    fn formula(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
        self.m.deeper();
        match self.tree[phi] {
            Cof::Forall(i, _) => self.without(cx, phi, at, &Foralls(i, None)),
            Cof::Eq(r, s) => {
                let (r, s) = (self.written_dim(cx, r, at)?, self.written_dim(cx, s, at)?);
                let (tm, val) = (self.mk(Node::Eq(r.tm, s.tm)), self.m.cof_eq(r.val, s.val));
                Ok(Out { tm, val })
            }
            Cof::And(a, b) | Cof::Or(a, b) => {
                let (a, b) = (self.formula(cx, a, at)?, self.formula(cx, b, at)?);
                Ok(self.connected(matches!(self.tree[phi], Cof::And(..)), a, b))
            }
            Cof::Var(x) => {
                use TypeMismatch::*;
                let ty = match self.sorted(cx, x) {
                    Some((out, Val::COF_SORT)) => return Ok(out),
                    other => other.ok_or_else(|| NotACofibrationVariable.at(at))?.1,
                };
                Err(match self.open_or_shown(cx, ty) {
                    Ok(waits_on) => CofibrationVariableOfAnOpenType { waits_on }.at(at),
                    Err(actual) => CofibrationVariableExpected { actual }.at(at),
                })
            }
        }
    }

    fn written_dim(&mut self, cx: Cx, d: Dim, at: Place) -> Res<Out> {
        let Dim::Var(x) = d else {
            return Ok(self.end(d == Dim::One));
        };
        let ty = match self.sorted(cx, x) {
            Some((out, Val::INTERVAL)) => return Ok(out),
            other => {
                other
                    .ok_or_else(|| TypeMismatch::NotAnIntervalVariable.at(at))?
                    .1
            }
        };
        Err(match self.open_or_shown(cx, ty) {
            Ok(waits_on) => TypeMismatch::IntervalVariableOfAnOpenType { waits_on }.at(at),
            Err(actual) => TypeMismatch::IntervalVariableExpected { actual }.at(at),
        })
    }

    /// An argument at 𝔽.
    pub fn cof_argument(&mut self, cx: Cx, e: TmId) -> Res<Out> {
        let at = self.tree.at(e);
        self.mark_read(e);
        match self.tree[e] {
            Text::Cof(phi) => self.cof(cx, phi, at),
            Text::Var(x) if !self.built_as_a_dimension(e) => match self.sorted(cx, x) {
                Some((out, Val::COF_SORT)) => {
                    self.hover_name(cx, Hovered::Head(e), Val::COF_SORT);
                    Ok(out)
                }
                _ => Err(TypeMismatch::CofibrationExpected { a_variable: true }.at(at)),
            },
            _ => Err(TypeMismatch::CofibrationExpected { a_variable: false }.at(at)),
        }
    }

    /// A system, `hcom`, `com` or `vin` against a type.
    pub fn check_cube(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        match self.tree[e] {
            Text::Sys(faces) => self.check_system(cx, e, faces, goal),
            Text::Hcom { .. } => self.hcom(cx, e, goal),
            Text::Com { .. } => Ok(self.com(cx, e, Some(goal))?.0),
            _ => self.at_its_head(cx, e, goal.ty, move |el| el.vin(cx, e, goal.ty)),
        }
    }

    /// A coercion, `com`, `V` or `vproj`, and its type.
    pub fn synth_cube(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        match self.tree[e] {
            Text::Coe {
                kind: Coercion::Total,
                ..
            } => self.tcoe(cx, e),
            Text::Coe { .. } => self.coe(cx, e),
            Text::Com { .. } => self.com(cx, e, None),
            Text::V(parts) => self.v_type(cx, parts),
            _ => self.vproj(cx, e),
        }
    }

    /// Reads each tube at the type that `line` has at its dimension, and compares it with the cap at `r` and with earlier tubes.
    fn tubes(
        &mut self,
        cx: Cx,
        (former, tubes): (Former, List<Tube>),
        line: Val,
        (r, cap): (Val, Val),
        mut goal: Goal,
    ) -> Res<Vec<[Tm; 2]>> {
        let mut pieces = Vec::new();
        let (repeated, j) = (former == Former::Hcom, Val::dim(cx.depth()));
        goal.faces = 0;
        if self.carries() {
            let (start, cap) = (self.m.cof_eq(j, r), self.m.mk(Kind::Delay, 0, [cap]));
            goal.faces = self.carry(0, Carried::Face(start, cap));
        }
        for tube in &self.tree[tubes] {
            let (phi, at) = (self.cof(cx, tube.cof, tube.at)?, self.tree.at(tube.body));
            let (inner, _) = self.bind(cx, Called::Var(tube.dim), Val::INTERVAL);
            let ty = move |el: &mut El, s| el.on_at(line, j, s);
            let u = self.check_under(inner, phi.val, tube.body, Dead::Term, &ty, goal)?;
            let this = self.m.line_in(cx.k.env, u);
            let start = Meeting::Cap(former, r);
            self.agree((cx, at), phi.val, start, repeated, &mut |el, s| {
                let [ty, got] = [line, this].map(|it| el.on_at(it, r, s));
                [ty, got, el.m.subst(cap, s)]
            })?;
            let (what, row) = (|it| Meeting::Parts(former, it), [phi, Out::term(u)]);
            self.meets_earlier(
                (inner, at, Val::TOP),
                &mut pieces,
                row,
                (&what, repeated),
                &ty,
            )?;
            goal.faces = self.carry_last(goal.faces, Val::TOP, &pieces);
        }
        Ok(pieces.iter().map(|it| it.row).collect())
    }

    fn composition(&mut self, front: [Tm; 4], tubes: List<Tube>, rows: &[[Tm; 2]]) -> Tm {
        let tree = self.tree;
        let names = Vec::from_iter(tree[tubes].iter().map(|it| self.name(tree[it.dim].name)));
        self.m.out().named(Node::HCom(front, rows), &names)
    }

    /// A coercion whose line binds `dim`.
    fn along(&mut self, dim: Var, node: Node) -> Tm {
        let name = self.name(self.tree[dim].name);
        self.m.out().named(node, &[name])
    }

    /// `hcom` against a type (s4 §4.8).
    fn hcom(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let Text::Hcom { r, s, cap, tubes } = self.tree[e] else {
            unreachable!()
        };
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        if self.m.is_pretype(cx.depth(), goal.ty) {
            let expected = self.show(cx, goal.ty);
            return Err(KernelRejected::HcomInAPretype { expected }.at(self.tree.at(e)));
        }
        let want = !tubes.is_empty();
        let goal = Goal {
            want,
            faces: 0,
            ..goal
        };
        let cap = self.check(cx, cap, goal)?;
        let line = self.m.mk(Kind::Delay, 0, [goal.ty]);
        let rows = self.tubes(cx, (Former::Hcom, tubes), line, (r.val, cap.val), goal)?;
        let a = self.quote(cx, goal.ty);
        Ok(Out::term(self.composition(
            [r.tm, s.tm, a, cap.tm],
            tubes,
            &rows,
        )))
    }

    /// The ends, and the line of types between them: its context, its term and its value.
    fn line_of(
        &mut self,
        cx: Cx,
        [r, s, text]: [TmId; 3],
        dim: Var,
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
    ) -> Res<([Out; 3], Cx)> {
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        let (inner, _) = self.bind(cx, Called::Var(dim), Val::INTERVAL);
        let tm = self.kan_type(inner, text, false, refuse)?.0.tm;
        let val = self.m.line_in(cx.k.env, tm);
        Ok(([r, s, Out { tm, val }], inner))
    }

    /// `com` (s4 §4.8).
    fn com(&mut self, cx: Cx, e: TmId, goal: Option<Goal>) -> Res<(Out, Val)> {
        let Text::Com {
            r,
            s,
            dim,
            line,
            cap,
            tubes,
        } = self.tree[e]
        else {
            unreachable!()
        };
        let ([r, s, a], _) = self.line_of(cx, [r, s, line], dim, |line_is, ty| {
            ExpectedType::LineOfAComInNoUniverse { line_is, ty }
        })?;
        let (line, [start, end]) = (a.val, [r, s].map(|it| self.m.app(a.val, it.val)));
        if let Some(goal) = goal {
            let lands = |expected, actual, reason| TypeMismatch::ComLandsElsewhere {
                actual,
                expected,
                reason,
            };
            self.same_types(cx, self.tree.at(e), [end, goal.ty], true, lands)?;
        }
        let goal = Goal {
            want: !tubes.is_empty(),
            ..Goal::part(start)
        };
        let cap = self.check(cx, cap, goal)?;
        let mut rows = self.tubes(cx, (Former::Com, tubes), line, (r.val, cap.val), goal)?;
        let (here, tube) = (cx.k, self.m.assume(cx.k, Val::INTERVAL).0);
        let to = self.m.weaken(At { tm: s.tm, cx: here }, tube);
        let moved = self.m.weaken_under(At { tm: a.tm, cx: here }, 1, tube);
        let j = self.m.out().var(0);
        for [_, u] in &mut rows {
            *u = self.along(dim, Node::Coe([j, to, moved, *u]));
        }
        let (cap, ty) = (
            self.along(dim, Node::Coe([r.tm, s.tm, a.tm, cap.tm])),
            self.quote(cx, end),
        );
        Ok((
            Out::term(self.composition([r.tm, s.tm, ty, cap], tubes, &rows)),
            end,
        ))
    }

    /// `coe` and `fcoe` (s4 §4.8).
    fn coe(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
        let Text::Coe {
            kind,
            r,
            s,
            dim,
            line: text,
            body,
        } = self.tree[e]
        else {
            unreachable!()
        };
        let ([r, s, a], inner) = self.line_of(cx, [r, s, text], dim, |line_is, ty| {
