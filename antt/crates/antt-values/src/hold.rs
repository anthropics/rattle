




























                                self.put_off_in(p, first[0][1]),
                                self.put_off_in(q, first[1][1]),
                            (cx, m.put_off_in(cx.env, ty))
                            ],
                            _ => [self.bound_by(t, d + j); 2],
                            let cx = m.under(cx, s);
                            let s = m.holding(held);
                            passed = None;
                            self.audit.apart = self.audit.apart.or(Some(it));
                            tag::LET => [
                            Text(_, t) => break w.closed && terms.def(t).is_some(),
                            Value(v) => break v.tag() == Tag::Var,
                        ((p, q), under) = (outer, 0);
                        (cx, it) = m.assume(cx, dom);
                        (new, old, ty) = (x, y, m.pi_cod(ty, it));
                        (p, q) = (self.push_on(p, new[0]), self.push_on(q, new[1]));
                        .all(|(x, y)| self.side_by_side(w, [x, y], d, twins, faces))
                        .find(|it| (it.0, it.1.env.list) == (new, cx.env.list));
                        .iter()
                        [m.entered(cx.env, body, &args), Text(cx.env, old)],
                        _ => ((tag::APP, 0), texts(self.terms.children(t))),
                        cx.depth,
                        Cx::empty(Lenv::NONE),
                        dom = m.pi_dom(ty);
                        let (dom, it);
                        let new = match terms.tag(t) {
                        m.eval_in(Scope::empty(Lenv::NONE), ty),
                        m.put_off_in(at, ty)
                        Node::Data(d, ..) => ((tag::DATATY, d.0), texts(args)),
                        Node::Def(d, _) => ((tag::DEF, d.0), texts(args)),
                        Node::Record(r, _) => ((tag::RECORDTY, r.0), texts(args)),
                        None => (cx, Val::NONE),
                        None => match it {
                        None => passed = passed.map(|n| n + 1),
                        Some(((of, _), _)) => break of == tag::DEF,
                        Some(((tag::APP | tag::PROJ, _), parts)) => it = parts[0],
                        Some((cx, Err((ty, held)))) => {
                        Some((cx, Ok(ty))) => (cx, ty),
                        Some(false) => {}
                        Some(true) => {
                        ty = m.force(ty);
                        ty,
                        Val::NONE
                        }
                        }
                        },
                        };
                    && (terms.tag(t) != tag::APP || self.one_head([(p, t), (q, u)])) =>
                    && (twins || terms.tag(t) != tag::LET)
                    && l == k =>
                    (
                    (cx.depth, [Text(m.revived(cx).env, t), Value(v)], ty)
                    (cx.depth, [text(new), text(old)], ty)
                    (depth, [m.entered(at, closed, args), Text(at, old)], ty)
                    (self.put_off_in(at, x), body)
                    )
                    );
                    _ => return it,
                    _ => return it,
                    _ => return None,
                    _ => true,
                    _ if self.is_closure(v) => Text(self.scope_of(v), self.text_in(v)),
                    _ if self.terms.loose(t) == 0 => return Text(Scope::empty(at.lv), t),
                    args.next();
                    for j in std::mem::replace(&mut under, more)..more {
                    forms[k],
                    if more < under {
                    it = m.behind(it);
                    Kind::Blank if let Some(v) = self.solution(BlankId(self.aux(v))) => Value(v),
                    Kind::Line => return it,
                    Kind::Put if self.aux(v) == crate::scope::TYPED => Value(self.part(v, 0)),
                    let (cx, ty) = match typed.map(|it| (it.1, it.2)) {
                    let (f, args) = crate::data::spine(m.terms, new);
                    let (mut cx, mut ty) = (
                    let apart = |m: &mut Self| m.within(left, |m| m.told_apart(depth, both, ty));
                    let args = &args[from as usize..to as usize];
                    let body = (m.terms.def(f)).and_then(|it| m.body_text(it.0, Symbols::NONE));
                    let body = body.expect("a twin is called, and has a body");
                    let left = until.saturating_sub(self.meter.spent());
                    let mut text = |t| Text(m.revived(cx).env, t);
                    let ty = if ty == Tm(0) {
                    let typed = types
                    let v = m.value_of(it);
                    m.force(v)
                    match m.form(it).filter(|_| w.closed) {
                    match self.catch(apart).ok().flatten().flatten() {
                    Node::App(f, args) => match self.node(f) {
                    Node::Blank(_) => Value(self.eval_in(at, t)),
                    Node::Con(c, fields) => ((tag::CON, c.0), texts(fields)),
                    Node::Moved(t, []) => Text(Scope::empty(at.lv), t),
                    Node::Proj(of, label) => ((tag::PROJ, label.0), texts(&[of])),
                    Node::Rec(labels, fields) => ((tag::REC, labels.0), texts(fields)),
                    Node::Var(x) => Value(self.at_index(at, x)),
                    self.meter.anew();
                    self.side_by_side(w, [Text(p, x), Text(q, y)], d + more, twins, faces)
                    Some(tag::CON | tag::DATATY | tag::RECORDTY | tag::DEF)
                    tag::APP => twins || w.moved || head(self, xs[0]) && head(self, ys[0]),
                    tag::DEF => !w.opened,
                    while let (Node::Lam(_, x), Node::Lam(_, y)) = (m.node(new), m.node(old)) {
                    || (xs.into_iter().zip(ys))
                    }
                    }
                    }
                    }
                    }
                    } else {
                    },
                    };
                    };
                !rigid
                && (f, xs.len()) == (g, ys.len()) =>
                (both.into_iter()).all(|(it, d)| self.side_by_side(w, it, d, false, faces))
                )
                .expanded([a, b], d)
                .or_else(|| self.expanded([b, a], d)) =>
                // (the next field of a record type stands under the same variables and one more)
                _ => false,
                _ => passed = passed.map(|n| n + 1),
                _ => return None,
                _ => unreachable!("a closed term binds what it is applied to"),
                continue;
                Held::Closed(..) => 3,
                Held::Closed(at, depth, [closed, old, ty], [from, to]) => {
                Held::Finished(..) | Held::Read(..) => 0,
                Held::Finished(_, new, _) => !self.terms.hole(new),
                Held::Finished(cx, new, old) => {
                Held::Read(_, t, [v, _]) => !self.terms.hole(t) && !v.meta(),
                Held::Read(cx, t, [v, ty]) => {
                Held::Solved(..) => 1,
                Held::Solved(depth, [a, b, ty]) => (depth, [Value(a), Value(b)], ty),
                Held::Unfolds([mut new, mut old, ty]) => {
                Held::Unfolds(_) => 2,
                if let (View::Var(l), View::Var(k)) = (self.view(x), self.view(y))
                if terms.same_former(t, u)
                it = self.behind(parts[0]);
                let (outer, mut p, mut q, mut under) = ((p, q), p, q, 0);
                let faces = faces || terms.flags(t) & crate::term::DIM != 0;
                let first = [t, u].map(|t| terms.children(t));
                let head = |m: &mut Self, it| {
                let head = |m: &mut Self, mut it| loop {
                let rigid = match f.0 {
                let texts = |all: &[Tm]| all.iter().map(|&t| Text(at, t)).collect();
                let values = [p, q].map(|at| Value(self.at_index(at, x)));
                let x = m.put_off_in(at, x);
                match self.node(t) {
                Node::Lam(_, body) | Node::Pi(_, body) => {
                Node::Let(_, value, body) => (self.put_off_in(inner, value), body),
                Ok(Some(false)) => {
                Ok(Some(true)) => continue,
                passed = passed.map(|n| n + 1);
                Pi(..) | RecTy(..) | Record(..) | Data(..) | Ext(..) | Sub(..) | Type(_)
                self.fail_the_audit("the hold has broken", &[]);
                self.meter.tick(A_PART);
                self.side_by_side(w, values, d, false, faces)
                self.view(v),
                self.within(A_PART, |m| head(m, both[0]) == head(m, both[1])) != Some(false)
                Some(Text(m.push_on(at, x), body))
                terms.kids(t).zip(terms.kids(u)).all(|((x, more), (y, _))| {
                Text(at, t) => match self.node(t) {
                true
                Value(self.put_off_in(at, t))
                Value(v) => match self.kind(v) {
                Value(v) if let Some((id, at)) = self.away(v) => Text(at, self.own_term(id).tm),
                Value(v) if v.tag() <= Tag::Lit => return it,
                View::App(..) => ((tag::APP, 0), values(self.parts(v))),
                View::Call(d, _, args) | View::Rigid(d, _, args) => ((tag::DEF, d.0), values(args)),
                View::Con(c, fields) => ((tag::CON, c.0), values(fields)),
                View::Data(d, _, _, args) => ((tag::DATATY, d.0), values(args)),
                View::Proj(of, label) => ((tag::PROJ, label.0), vec![Value(of)]),
                View::Rec(labels, fields) => ((tag::REC, labels.0), values(fields)),
                View::Record(r, _, args) => ((tag::RECORDTY, r.0), values(args)),
                |(&l, it): (&Name, Side)| ([Value(self.mk_frame(Kind::Proj, l.0, x, [])), it], d);
                || matches!(
                || matches!(both[k], Text(_, t) if self.terms.nat(t).is_some())
                || matches!(both[k], Value(v) if Self::is_literal(v))
                }
                }
                }
                }
                }
                }
                }
                })
                },
                },
                };
                };
                };
            && !self.terms.hole(t)
            && t == u
            (inner, t) = (self.push_on(inner, x), body);
            (Text(p, t), Text(q, u))
            (Value(x), Value(y))
            )
            .or_else(|| told.into_iter().find_map(|v| self.type_of(v).some()));
            .some()
            // (a reading keeps some lets and not others)
            [Value(self.app(x, y)), Text(self.push_on(at, y), body)],
            _ => faces && !variable(a) && !variable(b) || self.may_be_equal([a, b], faces),
            _ => it,
            _ => None,
            _ if let (Some((f, xs)), Some((g, ys))) = (self.form(a), self.form(b))
            _ if let Some(a) = lets(self, a) => self.side_by_side(w, [a, b], d, false, faces),
            _ if let Some(b) = lets(self, b) => self.side_by_side(w, [a, b], d, false, faces),
            _ if let Some(both) = self
            all || match it {
            closed: k == 3,
            d + 1,
            if cfg!(antt_audit_read_back) {
            it = match it {
            let (x, body) = match self.node(t) {
            let field =
            let labels = self.terms.labels(Labels(labels)).iter();
            let Ok((depth, both, ty)) = self.catch(sides) else {
            let share = WORK[usize::from(depth == 0)].min(until.saturating_sub(self.meter.spent()));
            let sides = |m: &mut Self| match it {
            let twins = matches!(it, Held::Finished(..));
            let w = &mut walks[match it {
            match self.catch(|m| m.within(share, |m| m.side_by_side(w, both, depth, twins, false)))
            matches!(
            matches!(forms[k], Some(tag::CON | tag::DATATY | tag::RECORDTY))
            moved: k == 2,
            opened: k == 1,
            return false;
            return false;
            return None;
            return self.free(t, false).all(|x| {
            return Some(labels.zip(fields).map(field).collect());
            return true;
            return true;
            return true;
            seen: Set::default(),
            self.audit.broke_the_hold = self.broke.drain(broke..).next();
            self.audit.spoiled = true;
            self.meter.anew();
            self.owed.push(it);
            self.owed_first.push(it);
            self.owed_types.push((t, cx, ty));
            self.tick();
            std::mem::take(&mut self.owed),
            std::mem::take(&mut self.owed_first),
            Text(at, t) => self.eval_in(at, t),
            Text(at, t) => {
            Text(at, t) if let Node::Let(_, x, body) = m.node(t) => {
            Text(at, t) if let Node::The(_, x) = m.node(t) => Some(Text(at, x)),
            Text(at, t) if w.seen.len() > MANY && self.terms.weight(t) > 8 => {
            use View::*;
            Value(v) => match self.view(v) {
            Value(v) => v,
            variable(both[k])
            variable(it)
            w.seen.clear();
            while let Some(((tag::APP | tag::PROJ, _), parts)) = self.form(it) {
            {
            {
            {
            {
            {
            || !faces && {
            || stuck == [true; 2] && forms[0] != forms[1]
            || stuck[1] && former(0)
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
            });
            },
            };
            };
            };
            };
            }];
        !(variable(both[0]) && named(1) || variable(both[1]) && named(0))
        &mut self,
        (!(self.force(ty).neutral() && built(self, a) && built(self, b))).then_some(())?;
        (self.audit.busy, self.audit.holds) = (false, false);
        (self.audit.busy, self.audit.holds, self.audit.apart) = (true, true, None);
        (x.stuck() && self.principal_of(x).tag() == Tag::Var).then_some(())?;
        );
        )])
        // (a type that does not show itself here has no rule for what was built at it)
        // (in a long walk a large text is known by the values that it names)
        both: [Side; 2],
        d: u32,
        faces: bool,
        first
        first.extend(rest.into_iter().rev());
        first.retain(|&it| {
        for it in all {
        if !(variable(a) || small || w.seen.insert(key)) {
        if !self.audit.busy {
        if a == b {
        if data(0) && data(1) || variable(both[0]) && variable(both[1]) {
        if HOLDS && !self.audit.busy {
        if HOLDS {
        if let (Text(p, t), Text(q, u)) = (a, b)
        if let Some(((tag::REC, labels), fields)) = self.form(b) {
        if matches!(both, [Text(_, t), Text(_, u)] if twins && t == u) {
        if self.broke.len() > broke {
        if stuck[0] && former(1)
        let (before, mut passed) = (self.meter.clone(), Some(self.dropped_unheld));
        let (mut first, rest) = (
        let (mut inner, mut args) = (Scope::empty(at.lv), args.iter().peekable());
        let (twins, terms) = (twins && both.into_iter().zip([a, b]).all(stays), self.terms);
        let (types, broke) = (std::mem::take(&mut self.owed_types), self.broke.len());
        let [a, b] = both.map(|it| self.behind(it));
        let [a, b] = both.map(|it| self.value_of(it)).map(|v| self.open(v));
        let args = std::mem::take(&mut self.owed_args);
        let built = |m: &mut Self, v| !m.force(v).neutral();
        let data = |k: usize| forms[k] == Some(tag::CON);
        let former = |k: usize| {
        let former = |v| {
        let forms = both.map(|it| self.form(it).map(|f| f.0.0));
        let from = self.owed_args.len() as u32;
        let heads = both.map(|(at, t)| self.behind(Text(at, self.terms.children(t)[0])));
        let key = [a, b].map(|it| match it {
        let lets = |m: &mut Self, it| match it {
        let mut walks = [0, 1, 2, 3].map(|k| Walk {
        let named = |k: usize| {
        let Node::Lam(Binder::Term | Binder::Dim, body) = self.node(t) else {
        let small = matches!(a, Text(_, t) if self.terms.weight(t) <= 4 && !self.terms.hole(t));
        let stays = |(x, y): (Side, Side)| matches!((x, y), (Text(_, t), Text(_, u)) if t == u);
        let stuck = both.map(|mut it| {
        let Text(at, t) = b else { return None };
        let to = crate::limit::narrow(self.owed_args.len());
        let told = [b, a].into_iter().filter(|v| v.neutral());
        let ty = ty
        let ty = ty.or((former(a) || former(b)).then_some(Val::NONE))?;
        let until = before.spent() + LEAST.max(before.spent() / 8);
        let Value(x) = a else { return None };
        let values = |all: Run| all.iter().map(Value).collect();
        let y = self.bound_by(t, d);
        loop {
        match (a, b) {
        match it {
        matches!(heads, [Text(_, f), Text(_, g)] if f == g)
        passed
        self.audit.apart.take()
        self.audit.broke_the_hold.take()
        self.audit.spoiled
        self.deeper();
        self.hold_always(Held::Closed(at, depth, terms, [from, to]));
        self.meter = before;
        self.owed_args.extend(args);
        self.owed_first.append(&mut self.owed);
        self.unweighed(|m| m.each_is_held(all))
        Some(!self.conv(depth as usize, ty, a, b))
        Some(match it {
        Some(vec![(
        Text(inner, t)
        twins: bool,
        w: &mut Walk,
        while let Some(&&x) = args.peek() {
        {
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
        }
        }
        }
        }
        })
        });
        });
        });
        });
        };
        };
        };
        };
        };
    ) -> bool {
    /// `closed`, at these arguments, is to be `old`.
    /// a blank away from its own place and what has solved it, or a call and what it stands for; and their type
    /// a closed function whose body is a call, what it stands for, and their type: the call is read in the item that was put
    /// A panic was caught while terms were held.
    /// a term or type that was closed, what it was here, and its type, if that is known; where its arguments are kept
    /// a term with the solutions put in, and as it was
    /// a term, and the value from which it was read, with its type if that is known
    /// By η, of a value that is stuck on a variable and a record or a λ.
    /// calls were opened, so that one may have come to another of the same name
    /// more than an eighth of the task's work. No one is charged for it.
    /// No: they seem to differ. `twins`: the environments are held entry by entry. `faces`: one may have made two dimensions one.
    /// None: a variable is misplaced. Else how many were passed over, since they took more than their share or all took
    /// Of two forms: no, if one is stuck on a variable or both are constructors, and the other is not seen to come to it.
    /// Of what binds no variable.
    /// one is the other's text, moved
    /// The first that was not held, since this was last asked.
    /// The same in every build, and before the others.
    /// the same, among variables that may have no value
    /// The type of a term that has been finished, and the context, with its symbols, in which it was read at that type.
    /// Through variables, lets, solved blanks and cells, to a text that has a form or a value that is no closure.
    /// Two applications of different forms, whose heads come to one text.
    /// Under `faces` nothing is computed, since it may need them.
    /// What has been noted so far comes before what follows.
    /// What has been noted so far, in the order in which it is asked: of the others the last come first. `all`: nothing is open.
    /// What looks misplaced is refused only if conversion tells the two apart at their type. None: that is not known.
    /// What stands beneath the binders of a closed term, with the arguments for them.
    Closed(Scope, u32, [Tm; 3], [u32; 2]),
    closed: bool,
    Finished(Cx, Tm, Tm),
    fn behind(&mut self, mut it: Side) -> Side {
    fn each_is_held(&mut self, all: Vec<Held>) -> Option<u32> {
    fn entered(&mut self, at: Scope, mut t: Tm, args: &[Tm]) -> Side {
    fn expanded(&mut self, [a, b]: [Side; 2], d: u32) -> Option<Vec<([Side; 2], u32)>> {
    fn form(&mut self, it: Side) -> Option<Form> {
    fn may_be_equal(&mut self, both: [Side; 2], faces: bool) -> bool {
    fn one_head(&mut self, both: [(Scope, Tm); 2]) -> bool {
    fn side_by_side(
    fn told_apart(&mut self, depth: u32, both: [Side; 2], ty: Val) -> Option<bool> {
    fn value_of(&mut self, it: Side) -> Val {
    matches!(it, Value(v) if v.tag() == Tag::Var || v.tag() == Tag::Dim && v.atom().is_some())
    moved: bool,
    opened: bool,
    pub fn are_held(&mut self, all: Vec<Held>) -> Option<u32> {
    pub fn hold(&mut self, it: Held) {
    pub fn hold_always(&mut self, it: Held) {
    pub fn hold_closed(&mut self, (at, depth): (Scope, u32), terms: [Tm; 3], args: &[Tm]) {
    pub fn hold_these_first(&mut self) {
    pub fn is_of_type(&mut self, t: Tm, cx: Cx, ty: Result<Val, (Tm, Symbols)>) {
    pub fn is_spoiled(&self) -> bool {
    pub fn to_be_held(&mut self, all: bool) -> Vec<Held> {
    pub fn was_not_held(&mut self) -> Option<Held> {
    pub fn what_broke_the_hold(&mut self) -> Option<String> {
    Read(Cx, Tm, [Val; 2]),
    seen: Set<[Side; 2]>,
    Solved(u32, [Val; 3]),
    Text(Scope, Tm),
    Unfolds([Tm; 3]),
    Value(Val),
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
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A panic in here says nothing of a term that the kernel has taken: it is counted as not held, the machine is not used
//! again, and the audit build stops.
//! is asked of what typing does not force, of which the kernel would take another; in test builds of all.
//! The two are gone through side by side as far as they have one form, and nothing is computed unless two forms differ.
//! What has been written is held to what it was written from: no variable stands where another was found. In every build this
/// Pairs in a long walk.
/// The least for all.
/// The work for each, and for a closed term that is finished.
/// The work to compare two parts.
/// What two sides share if they have one form, and their parts.
const A_PART: u64 = 1 << 11;
const LEAST: u64 = 1 << 18;
const MANY: usize = 1 << 9;
const WORK: [u64; 2] = [1 << 16, u64::MAX];
enum Side {
fn variable(it: Side) -> bool {
impl Machine<'_> {
pub const HOLDS: bool = cfg!(any(debug_assertions, antt_audit_read_back));
pub enum Held {
struct Walk {
type Form = ((u8, u32), Vec<Side>);
use crate::hash::Set;
use crate::Held as Symbols;
use crate::machine::Machine;
use crate::scope::{Cx, Scope};
use crate::term::{Binder, BlankId, Labels, Name, Node, Tm, tag};
use crate::value::*;
use crate::view::View;
use Side::*;
}
}
}
}
}
