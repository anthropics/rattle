




















                    .apps(instance.values[near], inner.bound.iter().copied()),
                    .m
                    bound: &inner.bound,
                    far,
                    names: &inner.names,
                    of: instance,
                    premise: link.premise,
                    statement: inner.statement,
                ("back", Part::Flag(at.back)),
                ("congruence", quoted(self.call.laws[law].text)),
                ("fell_at", Part::Form(how.0, vec![(how.1, how.2)])),
                ("place", shown(at.cx, at.old)),
                back,
                break;
                cx: inner.cx,
                old: tc
                return Ok(answer);
                return self.around(tc, (at, &entered), (&part, step));
                ty: inner.ty,
                wanted: Wanted {
                },
            .fired
            .update(|now| if sound { now } else { asked });
            .wanted
            ]));
            call,
            congruences,
            converts.then(|| Notes::of(rule))
            Err(keys) => keys,
            Err(Unfit::NotShown(k)) => ("ArgumentNotShown", k),
            Err(Unfit::OfAnotherType(k)) => ("ArgumentOfAnotherType", k),
            Err(Unfit::Untold) => return None,
            found = self.inward(tc, at, law, (&mut read, &mut went));
            found.is_none() && !went && at.cx.depth == tc.cx.depth && stopped.len() <= SHOWN;
            if found.is_some() {
            if let Some(step) = self.step(tc, &part, false) {
            if wanted.is_none_or(|it| write(it) == write(at.wanted.statement)) {
            known: Map::default(),
            led_back: usize::MAX,
            let [near, far] = link.ends_from(back);
            let [statement, ty] = [link.premise, near].map(|k| instance.types[k]);
            let converts = whole && rule.is_closed() && self.call.stands_at(tc, side, at);
            let inner = under(tc, at.cx, link.under, statement, ty)?;
            let mut write = |it| self.call.write(tc, cx, it, Val::NONE);
            let part = Site {
            let premise = shown(at.cx, instance.types[left]);
            let side = rule.end.sides[usize::from(rule.back)];
            new,
            Ok(instance) => return Some(Box::new(Entered { instance, parts })),
            Ok(known) => return known,
            proof: tc.app(instance.head, &args),
            return None;
            return None;
            return None;
            return None;
            return Ok(None);
            return;
            rule,
            self.led_back = self.led_back.min(earlier);
            self.tells_unfinished(tc, at, instance.law, ("APremiseIsLeft", "premise", premise));
            self.told.leaves_open |= has_levels && sound;
            self.told.runs_the_other_way = instance.is_ok();
            self.told.runs_the_other_way |= has_levels && !sound;
            self.told.unfinished = Some(Part::Row(vec![
            states: instance.end,
            stopped.push((key.0, at.old));
            told: Told::default(),
            way: Default::default(),
            }
            }
            }
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!parts.is_empty()).then_some(())?;
        (at, (key, value)): (&Site, (SiteKey, ValueKey)),
        (at, entered): (&Site, &Entered),
        (it.cx, it.statement, it.ty) = (inner, tc.m.pi_cod(pi, x), tc.m.pi_cod(its, x));
        (read, went): (&mut bool, &mut bool),
        *went |= !matches!(instance, Err(Unfit::Untold));
        // (what was found on a way that led back to a place outside holds on that way alone)
        [whole, read, went]: [bool; 3],
        at: &Site,
        at: &Site,
        at: &Site,
        at: &Site,
        at: &Site,
        beneath: (&Site, Step),
        bound,
        cx,
        Err((key, value))
        for &(link, back) in &entered.parts {
        for &(wanted, answer) in known.into_iter().flatten() {
        for &law in self.congruences {
        found
        found: Option<Step>,
        how: (&'static str, &'static str, Part),
        if !sound && self.told.runs_the_other_way {
        if !sound {
        if at.cx.depth == tc.cx.depth && self.told.unfinished.is_none() {
        if lacks || has_levels {
        if let Some(&earlier) = self.way.0.get(&key).or(self.way.1.get(&value)) {
        if let Some(&left) = instance.open.iter().find(no_part) {
        if self.led_back < self.way.0.len() || whole {
        if stops && value.0.tag() != Tag::Var && stopped.iter().all(|it| it.0 != key.0) {
        is_of(tc, at.cx, new, at.ty).then_some(())?;
        it.bound.push(x);
        it.names.push(name);
        law: usize,
        law: usize,
        let ((name, dom, pi), (_, its)) = (binder(tc, it.statement)?, tc.term_pi(it.ty)?);
        let (cx, folded) = (at.cx, tc.fold(at.old));
        let (cx, rule) = (at.cx, &self.call.laws[self.rule]);
        let (how, k) = match instance {
        let (inner, x) = tc.m.assume(it.cx, dom);
        let (instance, parts) = (&entered.instance, &entered.parts);
        let (mut read, mut went) = (false, false);
        let (sound, asked) = (rule.back == at.back, self.call.fired.wanted.get());
        let applied = instance.applied(tc, cx);
        let applied = self.call.completed(tc, at.cx, beneath, None)?;
        let entered = self.entered(tc, at, law, marks)?;
        let has_levels = (lacks || !sound) && notes.levels(tc, cx).1;
        let instance = &entered.instance;
        let instance = (self.call).settled(tc, at.cx, (number, notes), Some((at, at.back)));
        let instance = (self.call).settled(tc, cx, (self.rule, notes), Some((at, rule.back)));
        let instance = instance.ok()?;
        let key = (written, of, cx.env.list, at.back);
        let keys = match self.met(tc, at, whole) {
        let known = self.known.get(&key).filter(|_| !whole);
        let lacks = notes.lack_more_than(&[]);
        let law = &self.call.laws[number];
        let mut found = self.by_the_rule(tc, at, whole, &mut read);
        let mut notes = self.call.fits_at(tc, law, at.back, at)?;
        let new = self.call.side(tc, &instance, !at.back)?;
        let no_part = |k: &&usize| parts.iter().all(|it| it.0.premise != **k);
        let notes = notes.and_then(seek);
        let notes = notes?;
        let notes = self.call.fits_at(tc, rule, rule.back, at).or_else(|| {
        let number = self.way.0.len();
        let of = ty.map(|ty| self.call.write(tc, cx, ty, Val::NONE));
        let outer = std::mem::replace(&mut self.led_back, usize::MAX);
        let parts = notes.parts();
        let seek = |mut it| (self.call.seek(tc, (&mut it, rule.back), at, read)).map(|()| it);
        let side = self.call.side(tc, &instance, at.back)?;
        let stopped = &mut self.told.stopped_at;
        let stops =
        let ty = (!typed_by_itself(tc, folded)).then_some(at.ty);
        let value = (folded, ty, tc.fold(at.wanted.statement), at.back);
        let wanted = read.then_some(at.wanted.statement);
        let written = self.call.write(tc, cx, folded, at.ty);
        marks: (&mut bool, &mut bool),
        names,
        None
        None
        number: usize,
        read: &mut bool,
        self.call
        self.call.seek(tc, (&mut notes, at.back), at, read)?;
        self.call.stands_at(tc, side, at).then_some(())?;
        self.known.entry(key).or_default().push((wanted, found));
        self.leave(tc, (at, keys), found, [whole, read, went]);
        self.led_back = self.led_back.min(outer);
        self.led_back = usize::MAX;
        self.made(tc, at, applied)
        self.made(tc, at, applied)
        self.tells_unfinished(tc, at, number, (how, "argument", Part::Name(law.names[k])));
        self.told.leaves_open |= matches!(instance, Err(Unfit::NotShown(_)));
        self.way.0.insert(key, number);
        self.way.0.remove(&key);
        self.way.1.insert(value, number);
        self.way.1.remove(&value);
        Some(Step {
        statement,
        tc.m.deeper();
        tc.m.meter.enters();
        tc.m.meter.leaves();
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &Tc,
        tc: &Tc,
        ty,
        Walk {
        whole: bool,
        whole: bool,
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
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Option<Box<Entered>> {
    ) -> Option<Step> {
    ) -> Option<Step> {
    ) -> Option<Step> {
    ) -> Result<Option<Step>, (SiteKey, ValueKey)> {
    ) {
    ) {
    /// `went` is raised if the congruence fits the place and leads to a part.
    /// each with its writing; at most `SHOWN + 1`
    /// in the order in which they are tried
    /// The answer, if the place has been walked or lies on the way here. Else it is put on the way.
    /// the answers at a place, each with the statement that was wanted there if it turns on that
    /// The congruence's step at the place, from that of a part.
    /// the first of them to which the walk beneath has led back
    /// The first step in the place. `whole`: it is a side of the goal.
    /// the places on the way here, each with its number
    /// The step that the entry takes, at all its arguments.
    /// Through the premises of a congruence, in their order, to the first part that is rewritten.
    bound: Vec<Val>,
    congruences: &'c [usize],
    cx: Cx,
    fn around(
    fn by_the_rule(
    fn entered(
    fn inward(
    fn leave(
    fn made(&mut self, tc: &mut Tc, at: &Site, (instance, args): Applied) -> Option<Step> {
    fn met(
    fn tells_unfinished(
    for _ in 0..n {
    instance: Instance,
    known: Map<SiteKey, Vec<(Option<Val>, Option<Step>)>>,
    led_back: usize,
    let (names, bound) = Default::default();
    let mut it = Under {
    names: Vec<Name>,
    Part::Clipped(Part::plain(Part::Val(cx, v)).into(), 60)
    parts: Vec<(Link, bool)>,
    pub call: &'c mut Call<'l>,
    pub fn new(call: &'c mut Call<'l>, rule: usize, congruences: &'c [usize]) -> Self {
    pub fn step(&mut self, tc: &mut Tc, at: &Site, whole: bool) -> Option<Step> {
    pub leaves_open: bool,
    pub runs_the_other_way: bool,
    pub stopped_at: Vec<(Tm, Val)>,
    pub told: Told,
    pub unfinished: Option<Part>,
    rule: usize,
    Some(it)
    statement: Val,
    ty: Val,
    way: (Map<SiteKey, usize>, Map<ValueKey, usize>),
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
    };
#[derive(Default)]
#[inline(never)]
// `step` and `inward` call each other as deep as a call may nest, so what they do besides stays out of their frames.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The search of one side of a goal for the first place at which a rule applies.
/// A congruence at a place, and its premises that lead to parts.
/// A place by its writing, its type if it does not tell that, its context and its direction.
/// A value in a refusal.
/// How many of the places at which the walk stopped a refusal shows.
/// The binders of a premise, and under them what it states and the type of its side.
/// The same by value, which stays one under binders that it does not name, so that a way back through a binder shows; with what is wanted.
/// What a refusal tells of the places that were walked. Those under binders are left out of the last two.
fn under(tc: &mut Tc, cx: Cx, n: u32, statement: Val, ty: Val) -> Option<Under> {
impl<'c, 'l> Walk<'c, 'l> {
pub const SHOWN: usize = 3;
pub fn shown(cx: Cx, v: Val) -> Part {
pub struct Told {
pub struct Walk<'c, 'l> {
struct Entered {
struct Under {
type SiteKey = (Tm, Option<Tm>, Val, bool);
type ValueKey = (Val, Option<Val>, Val, bool);
use antt_values::{Cx, Map, Name, Tag, Tm, Val};
use crate::no::Part;
use crate::rules::quoted;
use crate::tc::Tc;
use crate::walk::typed_by_itself;
use super::fit::{Applied, Call, Instance, Notes, Site, Step, Unfit, Wanted, is_of};
use super::laws::{Link, binder};
}
}
}
}
}
}
}
