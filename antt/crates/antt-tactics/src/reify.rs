// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `reify` (s4 §4.13): expressions that an evaluator takes to given terms. The goal is a record of data and of paths `run … e ≡ t`.
//! An evaluator is computed at each constructor, and `t` is read against those clauses.
//! The goal's fields and the constructors' are variables of one context over the call's.

use crate::added::*;
use crate::list::Is;
use crate::matcher::Frame;
use crate::no::{Class, Part};
use crate::simp::rounds::may_name;
use crate::walk::Ty;
use crate::written::{How, Written};
use crate::{Given, Made, No, Res, Tc};
use antt_tree::Place;
use antt_tree::finding::Kind as Refusal;
use antt_tree::syntax::TmId;
use antt_values::BitSet;
use antt_values::globals::Extension;
use antt_values::{ConId, Cx, Entry, FIELDS, Kind, Map, Node, Puts, Tag, Tm, Val, View};
use std::ops::Range;

/// A constructor of the data type `of`, and of each field whether it is an element of that type.
#[derive(Clone)]
struct Former {
    con: ConId,
    of: Val,
    recursive: Vec<bool>,
}

impl Former {
    fn field(&self, tc: &mut Tc, earlier: &[Val]) -> Val {
        tc.m.entry_type(self.of, tc.m.con_ref(self.con).at, earlier.len(), |_, j| {
            earlier[j]
        })
    }
}

/// Of a data type with no index and no path constructor.
fn formers(tc: &mut Tc, ty: Val) -> Option<Vec<Former>> {
    let of = tc.m.force(ty);
    let View::Data(d, sort, ..) = tc.m.view(of) else {
        return None;
    };
    let data = Some(tc.m.data(d)).filter(|it| it.info().plain)?;
    let own = (data
        .cons
        .iter()
        .zip(&data.info().cons)
        .zip(data.first_con.0..))
    .filter(|it| it.0.0.sort == sort);
    let again = |it: &Option<antt_values::data::RecInfo>| {
        it.as_ref()
            .is_some_and(|it| it.sort == sort && it.doms == 0)
    };
    Some(
        own.map(|((_, info), con)| Former {
            con: ConId(con),
            of,
            recursive: info.recs.iter().map(again).collect(),
        })
        .collect(),
    )
}

/// A type of lists: its two constructors, the type of the elements, and whether the rest comes first.
type Lists = ([ConId; 2], Val, bool);

fn nil_and_cons(tc: &mut Tc, ty: Val) -> Option<Lists> {
    let all = formers(tc, ty).filter(|it| it.len() == 2)?;
    let with = |fields: &[bool]| all.iter().find(|it| it.recursive == fields);
    let (nil, cons) = (with(&[])?, with(&[false, true]).or(with(&[true, false]))?);
    let empty = tc.m.con_value(nil.con, &[]);
    Some((
        [nil.con, cons.con],
        cons.field(tc, &[empty][..usize::from(cons.recursive[0])]),
        cons.recursive[0],
    ))
}

fn list_of(tc: &mut Tc, ([nil, cons], _, rest_first): Lists, items: &[Val]) -> Val {
    let empty = tc.m.con_value(nil, &[]);
    items.iter().rev().fold(empty, |rest, &x| {
        tc.m.con_value(cons, &if rest_first { [rest, x] } else { [x, rest] })
    })
}

/// The level of the variable on which `v` is stuck, or which it is, and the frames.
fn stuck_on(tc: &mut Tc, v: Val) -> Option<(u32, Vec<Frame>)> {
    let v = tc.m.force(v);
    let it = tc.spine(v).filter(|it| it.head.tag() == Tag::Var)?;
    Some((tc.m.aux(it.head), it.frames))
}

fn bound(tc: &mut Tc, cx: &mut Cx, ty: Val) -> Val {
    let x;
    (*cx, x) = tc.m.assume(*cx, ty);
    x
}

fn is_an_introduction(tc: &Tc, v: Val) -> bool {
    matches!(
        tc.m.view(v),
        View::Lam(..) | View::Rec(..) | View::ExtLam(_)
    ) || tc.m.kind_of(v) == Some(Kind::Line)
}

fn has_one_element(tc: &mut Tc, cx: Cx, ty: Val) -> bool {
    let [x, y] = [0, 1].map(|k| tc.m.variable(cx.depth + k, ty).1);
    tc.m.conv(cx.depth as usize + 2, ty, x, y)
}

/// The ends of a path type and their type; `Err`: the line varies.
fn ends_in_one_type(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Result<(Val, Val, Val), ()>> {
    let (path, ty, i) = (
        tc.ends(ty)?,
        tc.m.force(ty),
        tc.m.run_of(&[Val::dim(cx.depth)]),
    );
    let there = tc.m.family(ty, i);
    Some(if tc.m.conv_ty(cx.depth as usize + 1, there, path.2) {
        Ok(path)
    } else {
        Err(())
    })
}

/// A goal with more fields is not taken apart to its end.
const MOST_FIELDS: u32 = 1_000_000;

const TO_LOOK_AT_THE_ATOMS: u64 = 100_000;

/// How often the term, as a tree, names the variable, up to two.
fn times(tc: &mut Tc, at: (Tm, u32), known: &mut Map<(Tm, u32), u32>) -> u32 {
    if !may_name(tc.m, at.0, at.1) || tc.m.terms.var(at.0).is_some() {
        return u32::from(tc.m.terms.var(at.0) == Some(at.1));
    }
    if let Some(&known) = known.get(&at) {
        return known;
    }
    tc.m.deeper();
    let all =
        tc.m.terms
            .kids(at.0)
            .map(|(part, more)| times(tc, (part, at.1 + more), known))
            .sum::<u32>()
            .min(2);
    known.insert(at, all);
    all
}

/// An evaluator at work: the type of its expressions, its call, which is stuck on a variable, and the type of its values.
#[derive(Clone, Copy)]
struct Call {
    on: Val,
    call: Val,
    of: Val,
}

impl Call {
    fn of(tc: &mut Tc, on: Val, call: Val) -> Option<Call> {
        stuck_on(tc, call)?;
        let call = tc.m.force(call);
        Some(Call {
            on,
            call,
            of: tc.m.type_of(call).some()?,
        })
    }
}

fn replayed(tc: &mut Tc, frame: Val, e: Val) -> Val {
    tc.m.meter.probe();
    if !tc.m.is_frame(frame) {
        return e;
    }
    let below = tc.m.open(tc.m.part(frame, 0));
    let on = replayed(tc, below, e);
    tc.m.replay(frame, on)
}

/// For a field of a clause: the part of the term at its place, that part's type, and the clause's call on the field.
type Shown = (Val, Ty, Option<Val>);

/// What an evaluator makes of a constructor at variables, from level `from` on, for its fields.
struct Clause {
    former: Former,
    from: u32,
    value: Val,
    /// the evaluator to which it hands each field, and the number of its fold once that is known
    by: Vec<Option<(Call, Option<usize>)>>,
}

enum Values {
    /// by their numbers; the last is usually the look-up's default
    Given(Vec<Val>),
    /// to be found, for this field of the goal
    For(usize),
}

/// `Err`: nothing reads this part, which this fold was to read; or it is no term of the call's context.
type Read = Result<Val, Option<(Val, usize)>>;

struct Fold {
    call: Call,
    clauses: Vec<Clause>,
    /// for each two clauses, whether the first reads whatever the second does
    reads: Vec<Vec<bool>>,
    /// those whose clause is their one field
    constants: Vec<ConId>,
    /// the listed constructor, the type of its field, and the values
    atoms: Option<(ConId, Val, Values)>,
    listed_in_vain: Option<Box<No>>,
    read: Map<Val, Res<Read>>,
}

struct Reader {
    base: Cx,
    cx: Cx,
    at: Place,
    written: Written,
    /// the variable for a binder of a term, by the term, the binder's number and the type
    opened: Map<(Val, u32, Ty), Val>,
    listed: Vec<(ConId, TmId, Place)>,
    /// the fields of the goal that are data, by level and type; of those that hold values, the atoms so far
    data: Vec<(u32, Val)>,
    lists: Vec<Option<Vec<Val>>>,
    folds: Vec<Fold>,
    not_used: Vec<ConId>,
    not_evaluated: Option<ConId>,
    look_up_is_shut: bool,
    canonical: Map<Val, bool>,
}

/// A clause held against a term.
#[derive(Clone)]
struct Match {
    from: u32,
    shown: Vec<Option<Shown>>,
    goes_into_all: bool,
    under_a_binder: bool,
    /// the fields shown beneath the pair in hand, and those shown more than once
    seen: BitSet,
    twice: BitSet,
    fitted: Map<(Val, Val, Ty), BitSet>,
}

fn typed(ty: Val) -> Ty {
    ty.some().map_or(Ty::Unknown, Ty::Of)
}

impl Reader {
    fn names(&self, tc: &Tc, t: Tm, levels: &Range<u32>) -> bool {
        tc.m.terms
            .mentions(t, self.cx.depth - levels.end, self.cx.depth - levels.start)
    }

    /// The value, or one that converts with it, that names no variable at these levels.
    fn freed(&mut self, tc: &mut Tc, v: Val, levels: Range<u32>) -> Option<Val> {
        if levels.is_empty() || !self.written.may_name(tc, v, levels.start) {
            return Some(v);
        }
        let mut without = |how| {
            Some(self.written.of(tc, self.cx, (v, Val::NONE), how))
                .filter(|&t| !self.names(tc, t, &levels))
        };
        let t = without(How::Folded)
            .or_else(|| without(How::From(levels.start)).and_then(|_| without(How::From(0))))?;
        Some(tc.m.eval_in(self.cx.env, t))
    }

    fn lowered(&mut self, tc: &mut Tc, v: Val) -> Option<Val> {
        self.freed(tc, v, self.base.depth..self.cx.depth)
    }

    /// The stuck value of which `v` is the η-expansion; else `v`.
    fn contracted(&mut self, tc: &mut Tc, v: Val, ty: Val) -> Val {
        let (outer, mut part, mut layers) = (self.cx, (v, ty), 0);
        let it = loop {
            let (w, at) = (tc.m.force(part.0), tc.m.force(part.1));
            part = match (tc.m.view(w), tc.m.view(at)) {
                (View::Lam(..) | View::Function, View::Pi(..)) if is_an_introduction(tc, w) => {
                    let dom = tc.m.pi_dom(at);
                    let x = bound(tc, &mut self.cx, dom);
                    (tc.m.app(w, x), tc.m.pi_cod(at, x))
                }
                (View::ExtLam(_), View::Ext(n, ..)) => {
                    let dims =
                        Vec::from_iter((0..n).map(|_| bound(tc, &mut self.cx, Val::INTERVAL)));
                    let dims = tc.m.run_of(&dims);
                    (tc.m.ext_app(w, dims, at), tc.m.family(at, dims))
                }
                (View::Rec(_, fields), View::RecTy(..) | View::Record(..)) => {
                    let typed = |(k, field)| (field, tc.m.field_type(at, w, k));
                    let all = Vec::from_iter(fields.iter().enumerate().map(typed));
                    let Some(it) = all
                        .into_iter()
                        .find(|it| !has_one_element(tc, self.cx, it.1))
                    else {
                        break None;
                    };
                    it
                }
                _ => {
                    let it = tc.spine(w).filter(|it| {
                        (1..=it.frames.len()).contains(&layers) && it.head.tag() != Tag::Call
                    });
                    break it.map(|it| tc.cut(&it, it.frames.len() - layers));
                }
            };
            layers += 1;
        };
        let it = it.and_then(|it| self.freed(tc, it, outer.depth..self.cx.depth));
        self.cx = outer;
        let is =
            |&it: &Val| {
                let (head, depth) = (tc.m.force(it), outer.depth as usize);
                head.neutral()
                    && tc.m.type_of(head).some().is_some_and(|its| {
                        tc.m.conv_ty(depth, its, ty) && tc.m.conv(depth, ty, it, v)
                    })
            };
        it.filter(is).unwrap_or(v)
    }

    fn at(&mut self, tc: &mut Tc, call: Call, e: Val) -> Val {
        let value = replayed(tc, call.call, e);
        self.contracted(tc, value, call.of)
    }

    /// What `work` gives of the call at a new variable.
    fn at_a_variable<T>(
        &mut self,
        tc: &mut Tc,
        on: Val,
        work: impl FnOnce(&mut Self, &mut Tc, Val) -> T,
    ) -> T {
        let outer = self.cx;
        let x = bound(tc, &mut self.cx, on);
        let it = work(self, tc, x);
        self.cx = outer;
        it
    }

    /// Whether it is a function of its expression by its frames alone.
    fn is_a_fold(&mut self, tc: &mut Tc, call: Call, levels: Range<u32>) -> bool {
        self.at_a_variable(tc, call.on, |r, tc, x| {
            let at = r.at(tc, call, x);
            [How::Folded, How::From(levels.start)]
                .into_iter()
                .any(|how| {
                    let t = r.written.of(tc, r.cx, (at, call.of), how);
                    times(tc, (t, 0), &mut Map::default()) == 1 && !r.names(tc, t, &levels)
                })
        })
    }

    fn one_function(&mut self, tc: &mut Tc, a: Call, b: Call) -> bool {
        let depth = self.cx.depth as usize;
        tc.m.conv_ty(depth, a.on, b.on)
            && tc.m.conv_ty(depth, a.of, b.of)
            && self.at_a_variable(tc, a.on, |r, tc, x| {
                let (p, q) = (r.at(tc, a, x), r.at(tc, b, x));
                tc.m.conv(depth + 1, a.of, p, q)
            })
    }

    fn binder(&mut self, tc: &mut Tc, key: (Val, u32, Ty), ty: Val) -> Val {
        *self
            .opened
            .entry(key)
            .or_insert_with(|| bound(tc, &mut self.cx, ty))
    }

    /// `None`: they are not known to have one type.
    fn convert(&self, tc: &mut Tc, [a, b]: [Val; 2], at: [Ty; 2]) -> Option<bool> {
        let depth = self.cx.depth as usize;
        match at {
            [Ty::Of(ours), Ty::Of(its)] => {
                tc.m.conv_ty(depth, ours, its)
                    .then(|| tc.m.conv(depth, its, a, b))
            }
            [Ty::Type, Ty::Type] => Some(tc.m.conv_ty(depth, a, b)),
            _ => None,
        }
    }

    fn stuck_alike(&self, tc: &mut Tc, both: [Val; 2]) -> bool {
        let at = both.map(|it| typed(tc.m.type_of(it)));
        self.convert(tc, both, at) == Some(true)
    }

    /// Whether `t` is an instance of `p`, by normal forms and η, or by conversion where `p` names no field.
    fn fits(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
        tc.m.deeper();
        if !m.goes_into_all
            && self.names_no_field(tc, m, p)
            && let Some(fits) = self.shows_nothing(tc, m, (p, t), at)
        {
            return fits;
        }
        let (mut p, mut tw) = (tc.m.force(p), tc.m.force(t));
        if let (true, Ty::Of(ty)) = (is_an_introduction(tc, p), at[0]) {
            p = self.contracted(tc, p, ty);
            p = tc.m.force(p);
        }
        let on_a_field = stuck_on(tc, p).and_then(|(level, frames)| {
            let field = level.checked_sub(m.from)? as usize;
            Some((field, frames, *m.shown.get(field)?))
        });
        // (at a type with one element a call shows nothing of its parts)
        if p.neutral()
            && on_a_field.as_ref().is_none_or(|it| !it.1.is_empty())
            && matches!(at[1], Ty::Of(ty) if has_one_element(tc, self.cx, ty))
        {
            return true;
        }
        if let Some((field, frames, met)) = on_a_field {
            m.seen.add(field);
            let call = (!frames.is_empty()).then_some(p);
            let Some((there, was, called)) = met else {
                m.shown[field] = Some((t, at[1], call));
                return at[1] != Ty::Unknown
                    && matches!(frames.first(), None | Some(Frame::Elim(_)));
            };
            m.twice.add(field);
            let calls = called
                .zip(call)
                .map_or(called == call, |(a, b)| self.stuck_alike(tc, [a, b]));
            return self.convert(tc, [there, t], [was, at[1]]) == Some(true) && calls;
        }
        if let (true, Ty::Of(ty)) = (p.neutral() && is_an_introduction(tc, tw), at[1]) {
            tw = self.contracted(tc, tw, ty);
            tw = tc.m.force(tw);
        }
        let key = (p, tw, at[1]);
        if let Some(seen) = m.fitted.get(&key) {
            (m.seen, m.twice) = (m.seen.or(seen), m.twice.or(seen));
            return true;
        }
        let around = std::mem::take(&mut m.seen);
        let fits = self.by_forms(tc, m, (p, tw), at);
        if fits {
            m.fitted.insert(key, m.seen.clone());
        }
        m.seen = m.seen.or(&around);
        fits
    }

    fn by_forms(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
        const TYPES: [Ty; 2] = [Ty::Type; 2];
        let (opens, function) = ([p, t].map(|it| is_an_introduction(tc, it)), |it: Val| {
            it.tag() == Tag::Lam
        });
        match (tc.m.view(p), tc.m.view(t)) {
            _ if p.neutral() && t.neutral() => {
                self.by_frames(tc, m, p, t) || self.convert(tc, [p, t], at) == Some(true)
            }
            _ if opens[0] && (t.neutral() || p.tag() == t.tag())
                || opens[1] && (p.neutral() || function(p) && function(t)) =>
            {
                self.by_eta(tc, m, (p, t), at)
            }
            (
                View::Con(c, ours),
                View::Con(..) | View::Nat(_) | View::Big | View::Char(_) | View::Str,
            ) => {
                let Some((_, its)) = tc.m.as_con(t).filter(|it| it.0 == c) else {
                    return false;
                };
                let k = tc.m.con_ref(c).at;
                (0..ours.len()).all(|j| {
                    let at = [(at[0], ours), (at[1], its)].map(|(ty, all)| match ty {
                        Ty::Of(ty)
                            if let ty = tc.m.force(ty)
                                && tc.builds(c, ty) =>
                        {
                            Ty::Of(tc.m.entry_type(ty, k, j, |_, i| all.get(i)))
                        }
                        _ => Ty::Unknown,
                    });
                    self.fits(tc, m, (ours.get(j), its.get(j)), at)
                })
            }
            _ if let (Some(c), Some(d)) = (tc.constant(p), tc.constant(t)) => {
                c.2 == d.2 && self.constants(tc, m, c.0, d.0)
            }
            _ if let (Some(a), Some(b)) = (tc.term_pi(p), tc.term_pi(t)) => {
                self.fits(tc, m, (a.0, b.0), TYPES) && {
                    m.under_a_binder = true;
                    let x = self.binder(tc, (t, 0, Ty::Type), b.0);
                    let both = (tc.m.pi_cod(p, x), tc.m.pi_cod(t, x));
                    self.fits(tc, m, both, TYPES)
                }
            }
            (View::RecTy(f, fields), View::RecTy(g, _)) => {
                m.under_a_binder = true;
                let mut earlier = Vec::new();
                f == g
                    && (0..fields.len()).all(|k| {
                        let [ours, its] =
                            [p, t].map(|ty| tc.m.entry_type(ty, FIELDS, k, |_, j| earlier[j]));
                        earlier.push(self.binder(tc, (t, k as u32, Ty::Type), its));
                        self.fits(tc, m, (ours, its), TYPES)
                    })
            }
            (View::Ext(..), View::Ext(..))
                if let (Some(Ok(a)), Some(Ok(b))) = (
                    ends_in_one_type(tc, self.cx, p),
                    ends_in_one_type(tc, self.cx, t),
                ) =>
            {
                let at = [Ty::Of(a.2), Ty::Of(b.2)];
                self.fits(tc, m, (a.2, b.2), TYPES)
                    && self.fits(tc, m, (a.0, b.0), at)
                    && self.fits(tc, m, (a.1, b.1), at)
            }
            _ => self.convert(tc, [p, t], at) == Some(true),
        }
    }

    fn by_frames(&mut self, tc: &mut Tc, m: &mut Match, p: Val, t: Val) -> bool {
        let (Some(ours), Some(its)) = (tc.spine(p), tc.spine(t)) else {
            return false;
        };
        let heads = [&ours, &its].map(|it| tc.cut(it, 0));
        ours.frames.len() == its.frames.len()
            && self.stuck_alike(tc, heads)
            && (ours.frames.iter().zip(&its.frames).enumerate()).all(|(k, pair)| match pair {
                (&Frame::App(x), &Frame::App(y)) => {
                    let at = [&ours, &its].map(|it| {
                        let before = tc.cut(it, k);
                        let ty = tc.m.type_of(before);
                        typed(tc.m.along(ty, antt_values::Run::EMPTY, true))
                    });
                    self.fits(tc, m, (x, y), at)
                }
                (&Frame::Elim(x), &Frame::Elim(y)) => {
                    let [c, d] = [x, y].map(|it| {
                        let part = tc.m.elim_part(tc.m.part(it, 1), Some(tc.m.aux(it)));
                        tc.m.apps(part, tc.m.parts(it).from(2).iter())
                    });
                    tc.eliminator(x) == tc.eliminator(y) && self.constants(tc, m, c, d)
                }
                (&Frame::ExtApp(x), &Frame::ExtApp(y)) => {
                    tc.m.parts(x).from(1).same(tc.m.parts(y).from(1))
                }
                (x, y) => x == y,
            })
    }

    /// Two type formers or eliminators of one name, with their levels and arguments.
    fn constants(&mut self, tc: &mut Tc, m: &mut Match, c: Val, d: Val) -> bool {
        let ((ours, xs), (its, ys)) = (tc.m.function(c), tc.m.function(d));
        xs.len() == ys.len()
            && tc.m.levels_at(c) == tc.m.levels_at(d)
            && (0..xs.len()).all(|k| {
                let at =
                    [(ours, xs), (its, ys)].map(|(ty, all)| typed(tc.m.along(ty, all.to(k), true)));
                self.fits(tc, m, (xs.get(k), ys.get(k)), at)
            })
    }

    /// Of two functions, records or paths, by what they give.
    fn by_eta(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
        let [Ty::Of(ours), Ty::Of(its)] = at else {
            return false;
        };
        let (ours, its) = (tc.m.force(ours), tc.m.force(its));
        if let (Some(a), Some(b)) = (tc.m.record_fields(ours), tc.m.record_fields(its)) {
            return a.2 == b.2
                && tc
                    .m
                    .terms
                    .labels(a.2)
                    .iter()
                    .enumerate()
                    .all(|(k, &label)| {
                        let (both, at) = (
                            (tc.m.proj(p, label), tc.m.proj(t, label)),
                            [tc.m.field_type(ours, p, k), tc.m.field_type(its, t, k)],
                        );
                        self.fits(tc, m, both, at.map(Ty::Of))
                    });
        }
        m.under_a_binder = true;
        let (both, at) = match (tc.m.view(ours), tc.m.view(its)) {
            (View::Pi(..), View::Pi(..))
                if let dom = tc.m.pi_dom(its)
                    && tc.m.kind_of(dom) != Some(Kind::ProofSort)
                    && tc.term_pi(ours).is_some() == tc.term_pi(its).is_some() =>
            {
                let x = self.binder(tc, (t, 0, at[1]), dom);
                (
                    (tc.m.app(p, x), tc.m.app(t, x)),
                    [tc.m.pi_cod(ours, x), tc.m.pi_cod(its, x)],
                )
            }
            (View::Ext(n, ..), View::Ext(k, ..)) if n == k => {
                let dims =
                    Vec::from_iter((0..n).map(|j| self.binder(tc, (t, j, at[1]), Val::INTERVAL)));
                let dims = tc.m.run_of(&dims);
                (
                    (tc.m.ext_app(p, dims, ours), tc.m.ext_app(t, dims, its)),
                    [tc.m.family(ours, dims), tc.m.family(its, dims)],
                )
            }
            _ => return self.convert(tc, [p, t], at) == Some(true),
        };
        self.fits(tc, m, both, at.map(Ty::Of))
    }

    fn names_no_field(&mut self, tc: &mut Tc, m: &Match, p: Val) -> bool {
        !self.written.may_name(tc, p, m.from) || {
            let t = tc.reading(self.cx, p);
            t.is_some_and(|t| !self.names(tc, t, &(m.from..m.from + m.shown.len() as u32)))
        }
    }

    /// Of a `p` that names no field. Conversion and going into both take turns, with four times the steps in each round.
    fn shows_nothing(
        &mut self,
        tc: &mut Tc,
        m: &mut Match,
        (p, t): (Val, Val),
        at: [Ty; 2],
    ) -> Option<bool> {
        let mut steps = 1024;
        loop {
            if let Some(converts) = tc.within(steps, |tc| self.convert(tc, [p, t], at)) {
                return converts;
            }
            let (cx, mut both) = (
                self.cx,
                Match {
                    goes_into_all: true,
                    seen: BitSet::NONE,
                    fitted: Map::default(),
                    ..m.clone()
                },
            );
            let opened = std::mem::take(&mut self.opened);
            let into_both =
                |tc: &mut Tc| tc.within(steps, |tc| self.fits(tc, &mut both, (p, t), at));
            let fits = crate::tc::not_too_deep(tc, |tc| tc, into_both).flatten();
            self.opened = opened;
            // (the type of `p` may name a field, and so it may show one after all)
            match fits.is_some() && !both.seen.is_empty() {
                true => {
                    (m.shown, m.twice, m.seen, m.under_a_binder) = (
                        both.shown,
                        both.twice,
                        m.seen.or(&both.seen),
                        both.under_a_binder,
                    )
                }
                false => self.cx = cx,
            }
            if fits.is_some() {
                return fits;
            }
            steps *= 4;
        }
    }

    /// What `t` shows for each field of a clause; and the fields shown more than once, if that may name a variable that `t` binds.
    fn shows(
        &mut self,
        tc: &mut Tc,
        (from, fields, value): (u32, usize, Val),
        t: Val,
        of: Val,
    ) -> Option<(Vec<Shown>, BitSet)> {
        let mut m = Match {
            from,
            shown: vec![None; fields],
            goes_into_all: false,
            under_a_binder: false,
            seen: BitSet::NONE,
            twice: BitSet::NONE,
            fitted: Map::default(),
        };
        self.fits(tc, &mut m, (value, t), [Ty::Of(of); 2])
            .then_some(())?;
        Some((
            m.shown.into_iter().collect::<Option<_>>()?,
            if m.under_a_binder {
                m.twice
            } else {
                BitSet::NONE
            },
        ))
    }

    fn outside<T>(&self, why: &'static str, of_type: Option<Val>) -> Res<T> {
        let of_type = of_type.map(|ty| ("of_type", Part::Val(self.base, ty)));
        self.outside_for(Part::Form(why, Vec::from_iter(of_type)))
    }

    fn outside_for<T>(&self, why: Part) -> Res<T> {
        Err(No::new(
            Refusal::TacticRefused,
