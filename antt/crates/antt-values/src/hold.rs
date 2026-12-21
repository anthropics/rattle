// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What has been written is held to what it was written from: no variable stands where another was found. In every build this
//! is asked of what typing does not force, of which the kernel would take another; in test builds of all.
//! The two are gone through side by side as far as they have one form, and nothing is computed unless two forms differ.
//! A panic in here says nothing of a term that the kernel has taken: it is counted as not held, the machine is not used
//! again, and the audit build stops.

use crate::Held as Symbols;
use crate::hash::Set;
use crate::machine::Machine;
use crate::scope::{Cx, Scope};
use crate::term::{Binder, BlankId, Labels, Name, Node, Tm, tag};
use crate::value::*;
use crate::view::View;

pub const HOLDS: bool = cfg!(any(debug_assertions, antt_audit_read_back));

/// The work for each, and for a closed term that is finished.
const WORK: [u64; 2] = [1 << 16, u64::MAX];
/// The least for all.
const LEAST: u64 = 1 << 18;
/// Pairs in a long walk.
const MANY: usize = 1 << 9;
/// The work to compare two parts.
const A_PART: u64 = 1 << 11;

#[derive(Clone, Copy)]
pub enum Held {
    /// a term with the solutions put in, and as it was
    Finished(Cx, Tm, Tm),
    /// a term, and the value from which it was read, with its type if that is known
    Read(Cx, Tm, [Val; 2]),
    /// a blank away from its own place and what has solved it, or a call and what it stands for; and their type
    Solved(u32, [Val; 3]),
    /// a term or type that was closed, what it was here, and its type, if that is known; where its arguments are kept
    Closed(Scope, u32, [Tm; 3], [u32; 2]),
    /// a closed function whose body is a call, what it stands for, and their type: the call is read in the item that was put
    Unfolds([Tm; 3]),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Side {
    Text(Scope, Tm),
    Value(Val),
}
use Side::*;

/// What two sides share if they have one form, and their parts.
type Form = ((u8, u32), Vec<Side>);

struct Walk {
    seen: Set<[Side; 2]>,
    /// calls were opened, so that one may have come to another of the same name
    opened: bool,
    /// one is the other's text, moved
    moved: bool,
    /// the same, among variables that may have no value
    closed: bool,
}

impl Machine<'_> {
    pub fn hold(&mut self, it: Held) {
        if HOLDS && !self.audit.busy {
            self.owed.push(it);
        }
    }

    /// The same in every build, and before the others.
    pub fn hold_always(&mut self, it: Held) {
        if !self.audit.busy {
            self.owed_first.push(it);
        }
    }

    /// What has been noted so far comes before what follows.
    pub fn hold_these_first(&mut self) {
        self.owed_first.append(&mut self.owed);
    }

    /// What has been noted so far, in the order in which it is asked: of the others the last come first. `all`: nothing is open.
    pub fn to_be_held(&mut self, all: bool) -> Vec<Held> {
        let (mut first, rest) = (
            std::mem::take(&mut self.owed_first),
            std::mem::take(&mut self.owed),
        );
        first.extend(rest.into_iter().rev());
        first.retain(|&it| {
            all || match it {
                Held::Read(_, t, [v, _]) => !self.terms.hole(t) && !v.meta(),
                Held::Finished(_, new, _) => !self.terms.hole(new),
                _ => false,
            }
        });
        first
    }

    /// None: a variable is misplaced. Else how many were passed over, since they took more than their share or all took
    /// more than an eighth of the task's work. No one is charged for it.
    pub fn are_held(&mut self, all: Vec<Held>) -> Option<u32> {
        self.unweighed(|m| m.each_is_held(all))
    }

    fn each_is_held(&mut self, all: Vec<Held>) -> Option<u32> {
        let (before, mut passed) = (self.meter.clone(), Some(self.dropped_unheld));
        let until = before.spent() + LEAST.max(before.spent() / 8);
        let mut walks = [0, 1, 2, 3].map(|k| Walk {
            seen: Set::default(),
            opened: k == 1,
            moved: k == 2,
            closed: k == 3,
        });
        let (types, broke) = (std::mem::take(&mut self.owed_types), self.broke.len());
        let args = std::mem::take(&mut self.owed_args);
        (self.audit.busy, self.audit.holds, self.audit.apart) = (true, true, None);
        for it in all {
            self.meter.anew();
            let sides = |m: &mut Self| match it {
                Held::Finished(cx, new, old) => {
                    let typed = types
                        .iter()
                        .find(|it| (it.0, it.1.env.list) == (new, cx.env.list));
                    let (cx, ty) = match typed.map(|it| (it.1, it.2)) {
                        None => (cx, Val::NONE),
                        Some((cx, Ok(ty))) => (cx, ty),
                        Some((cx, Err((ty, held)))) => {
                            let s = m.holding(held);
                            let cx = m.under(cx, s);
                            (cx, m.put_off_in(cx.env, ty))
                        }
                    };
                    let mut text = |t| Text(m.revived(cx).env, t);
                    (cx.depth, [text(new), text(old)], ty)
                }
                Held::Read(cx, t, [v, ty]) => {
                    (cx.depth, [Text(m.revived(cx).env, t), Value(v)], ty)
                }
                Held::Solved(depth, [a, b, ty]) => (depth, [Value(a), Value(b)], ty),
                Held::Unfolds([mut new, mut old, ty]) => {
                    let (mut cx, mut ty) = (
                        Cx::empty(Lenv::NONE),
                        m.eval_in(Scope::empty(Lenv::NONE), ty),
                    );
                    while let (Node::Lam(_, x), Node::Lam(_, y)) = (m.node(new), m.node(old)) {
                        ty = m.force(ty);
                        let (dom, it);
                        dom = m.pi_dom(ty);
                        (cx, it) = m.assume(cx, dom);
                        (new, old, ty) = (x, y, m.pi_cod(ty, it));
                    }
                    let (f, args) = crate::data::spine(m.terms, new);
                    let body = (m.terms.def(f)).and_then(|it| m.body_text(it.0, Symbols::NONE));
                    let body = body.expect("a twin is called, and has a body");
                    (
                        cx.depth,
                        [m.entered(cx.env, body, &args), Text(cx.env, old)],
                        ty,
                    )
                }
                Held::Closed(at, depth, [closed, old, ty], [from, to]) => {
                    let args = &args[from as usize..to as usize];
                    let ty = if ty == Tm(0) {
                        Val::NONE
                    } else {
                        m.put_off_in(at, ty)
                    };
                    (depth, [m.entered(at, closed, args), Text(at, old)], ty)
                }
            };
            let Ok((depth, both, ty)) = self.catch(sides) else {
                passed = passed.map(|n| n + 1);
                continue;
            };
            let w = &mut walks[match it {
                Held::Finished(..) | Held::Read(..) => 0,
                Held::Solved(..) => 1,
                Held::Unfolds(_) => 2,
                Held::Closed(..) => 3,
            }];
            let twins = matches!(it, Held::Finished(..));
            let share = WORK[usize::from(depth == 0)].min(until.saturating_sub(self.meter.spent()));
            match self.catch(|m| m.within(share, |m| m.side_by_side(w, both, depth, twins, false)))
            {
                Ok(Some(true)) => continue,
                Ok(Some(false)) => {
                    self.meter.anew();
                    let left = until.saturating_sub(self.meter.spent());
                    let apart = |m: &mut Self| m.within(left, |m| m.told_apart(depth, both, ty));
                    match self.catch(apart).ok().flatten().flatten() {
                        Some(true) => {
                            passed = None;
                            self.audit.apart = self.audit.apart.or(Some(it));
                        }
                        Some(false) => {}
                        None => passed = passed.map(|n| n + 1),
                    }
                }
                _ => passed = passed.map(|n| n + 1),
            }
            w.seen.clear();
        }
        if self.broke.len() > broke {
            self.audit.broke_the_hold = self.broke.drain(broke..).next();
            self.audit.spoiled = true;
            if cfg!(antt_audit_read_back) {
                self.fail_the_audit("the hold has broken", &[]);
            }
        }
        (self.audit.busy, self.audit.holds) = (false, false);
        self.meter = before;
        passed
    }

    /// The first that was not held, since this was last asked.
    pub fn was_not_held(&mut self) -> Option<Held> {
        self.audit.apart.take()
    }

    /// A panic was caught while terms were held.
    pub fn is_spoiled(&self) -> bool {
        self.audit.spoiled
    }

    pub fn what_broke_the_hold(&mut self) -> Option<String> {
        self.audit.broke_the_hold.take()
    }

    /// What stands beneath the binders of a closed term, with the arguments for them.
    fn entered(&mut self, at: Scope, mut t: Tm, args: &[Tm]) -> Side {
        let (mut inner, mut args) = (Scope::empty(at.lv), args.iter().peekable());
        while let Some(&&x) = args.peek() {
            let (x, body) = match self.node(t) {
                Node::Let(_, value, body) => (self.put_off_in(inner, value), body),
                Node::Lam(_, body) | Node::Pi(_, body) => {
                    args.next();
                    (self.put_off_in(at, x), body)
                }
                _ => unreachable!("a closed term binds what it is applied to"),
            };
            (inner, t) = (self.push_on(inner, x), body);
        }
        Text(inner, t)
    }

    /// The type of a term that has been finished, and the context, with its symbols, in which it was read at that type.
    pub fn is_of_type(&mut self, t: Tm, cx: Cx, ty: Result<Val, (Tm, Symbols)>) {
        if HOLDS {
            self.owed_types.push((t, cx, ty));
        }
    }

    /// `closed`, at these arguments, is to be `old`.
    pub fn hold_closed(&mut self, (at, depth): (Scope, u32), terms: [Tm; 3], args: &[Tm]) {
        let from = self.owed_args.len() as u32;
        self.owed_args.extend(args);
        let to = crate::limit::narrow(self.owed_args.len());
        self.hold_always(Held::Closed(at, depth, terms, [from, to]));
    }

    /// What looks misplaced is refused only if conversion tells the two apart at their type. None: that is not known.
    fn told_apart(&mut self, depth: u32, both: [Side; 2], ty: Val) -> Option<bool> {
        let [a, b] = both.map(|it| self.value_of(it)).map(|v| self.open(v));
        let told = [b, a].into_iter().filter(|v| v.neutral());
        let ty = ty
            .some()
            .or_else(|| told.into_iter().find_map(|v| self.type_of(v).some()));
        let former = |v| {
