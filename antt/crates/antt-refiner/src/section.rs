











                        actual,
                        arity,
                        bound: bound.len() as u32,
                        el.enter_places(cx, e, &bound, g)
                        expected: el.show(cx, goal.ty),
                        ExpectedFunctionType::OpenPlaceOfASectionTakesNoArgument { of, at: here };
                        left,
                        let (out, ty) = el.section_past(cx, e, &bound)?;
                        let cx = el.has_open_places(cx, n);
                        of,
                        open,
                        return el.enter_places(cx, e, &bound, goal);
                        return el.meet(cx, e, out, ty, goal);
                        return el.switch_modes(cx, e, goal);
                    &mut |el, cx, g| {
                    &names,
                    (Give::Have(out, ty), at)
                    (Meets::Section, at, bound[0]),
                    (n, Val::INTERVAL, self.m.name("i"))
                    1,
                    arity,
                    cx,
                    el.enter_places(cx, e, &[], goal)
                    el.is_a_function(cx, goal.ty, open, at)?;
                    Err(it.at(at))
                    expected,
                    false => go(self, When::Last),
                    false => Speaks::Refuses,
                    goal,
                    if one && el.stuck_on(goal.ty).is_some() {
                    if waits && one {
                    if when == When::Ready {
                    let (left, actual) = (places.len() as u32, self.show(cx, it.ty));
                    let (out, ty) = self.at_level(cx, level.next().expect("a level"));
                    let here = self.show(cx, it.ty);
                    let it =
                    let it = ExpectedFunctionType::OperandsOfASectionShortOfACube {
                    let it = ExpectedFunctionType::SectionOfMorePlacesThanAreBound {
                    open,
                    return Err(it.at(at));
                    return Err(it.at(at));
                    return self.switch_modes(cx, e, goal);
                    self.m.pi_dom(head),
                    self.m.pi_dom(head),
                    self.m.terms.binder(self.m.text_in(head)),
                    self.m.terms.binder(self.m.text_in(head)),
                    true => self.wait(cx, goal.ty, at, Until::Head(head), speaks, go),
                    true => Speaks::AsThingsStand,
                    }
                    }
                    }
                    },
                    };
                    };
                (Give::Have(out, ty), at)
                (ty, self.how_many(Some(leading)), levels.left_out)
                )
                ),
                );
                ..prefix
                // (an operand sees no later place)
                // (over a dimension it states what no blank can be, so what is owed goes first)
                _ => {
                _ if places[0].is_some() => (1, Val::NONE, Name(0)),
                binders.push((name, dom));
                continue;
                cx = self.bind(cx, Called::Hint(name), dom).0;
                cx = self.has_open_places(cx, 1);
                doms.push(self.quote(cx, dom));
                el.enter_places(cx, e, bound, g)
                Err(it.at(at))
                head: Head::Term(it.out, it.ty),
                if one && (terms || !self.a_term_waits_by_choice()) {
                let (dom, x) = (
                let (inner, v) = self.bind(cx, Called::Hint(x), dom);
                let (one, terms) = self.its_operator_takes(cx, e)?;
                let (one, terms) = self.its_operator_takes(cx, e)?;
                let (open, expected) = (left, self.show(cx, goal.ty));
                let (out, ty) = self.at_level(cx, *bound.next().expect("a binder"));
                let (waits, bound) = (terms && self.stuck_on(head).is_some(), bound.to_vec());
                let at = self.tree.at(e);
                let body = self.enter_places(inner, e, &[bound, &[depth]].concat(), goal)?;
                let bound = Vec::from_iter(bound.iter().copied().chain(depth..depth + n));
                let go = move |el: &mut El<'_, '_>, _| {
                let go = move |el: &mut El<'_, '_>, when| {
                let goal = Goal { ty: head, ..goal };
                let goal = self.past_binder(head, v, goal);
                let inner = self.has_open_places(inner, 1);
                let it = ExpectedFunctionType::SectionAtACubeOfMoreDimensions {
                let name = |k| Called::Hint(own.get(k).copied().unwrap_or(Name(0)));
                let names = Vec::from_iter((0..n as usize).map(name));
                let one = one && self.section(e).1[..bound.len()].iter().all(Option::is_none);
                let open = if terms { open } else { 0 };
                let own = self.m.terms.dimensions(self.m.text_in(head));
                let speaks = match one {
                let ty = self.m.closed(Lenv::new(levels.all, cx.k.held()), ty);
                match waits {
                more: &more,
                None => {
                Ok(Out::term(self.m.out().lam(x, binder_at(dom), body.tm)))
                return (one, false);
                self.check_con_section(cx, e, h, goal)
                self.enter_places(cx, e, bound, goal)
                self.is_a_function(cx, goal.ty, open, at)?;
                self.of_cube(
                self.serve_again(cx, e, it.out.tm, it.ty, checked)
                self.wait(cx, goal.ty, at, Until::Head(goal.ty), Speaks::Refuses, go)
                silent = less;
                skeleton: it.skeleton,
                Some(text) => (Give::Text(text), at),
                text: List::EMPTY,
                View::Ext(arity, ..) => {
                View::Ext(n, ..) if n as usize <= places.len() => {
                View::Pi(..) => (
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
            && !matches!(self.m.node(dom), Node::PrfSort(_))
            && let pi = self.m.former(ty)
            && let View::Pi(dom, _) = self.m.view(pi)
            (implicit, skeleton) = self.place(skeleton);
            _ => e,
            _ => Ok(it.out),
            _ => self.enter_places(cx, e, &[], goal),
            _ => self.head(cx, h, &mut none, false),
            _ => {
            _ if self.a_hole_binds_the_rest(cx, goal.ty, open) => self.switch_modes(cx, e, goal),
            _ if self.its_operator_takes(cx, e)?.1 && self.is_a_function(cx, head, left, at)? => {
            _ if self.stuck_on(goal.ty).is_some() => {
            el.enter_places(cx, e, bound, g)
            for _ in given.len()..open {
            Head::Const(_, ty, levels, leading) => {
            Head::Term(_, ty) => (ty, 0, 0),
            if implicit.is_none() && place.is_none() && !self.is_plain(dom) {
            if let Some(less) = silent.checked_sub(1) {
            it.out.tm = self.weaken(it.out.tm, before, cx);
            let (n, dom, name) = match self.m.view(head) {
            let (now, before) = (places.split_off(..n as usize), cx);
            let given = Vec::from_iter(bound.by_ref().take(open));
            let gives = Gives {
            let head = self.m.former(it.ty);
            let implicit;
            let mut it = self.apply(cx, e, prefix, gives, End::More, false)?;
            let mut level = given.into_iter().chain(before.depth()..);
            let now = now.expect("so many places");
            let open = now.iter().filter(|it| it.is_none()).count();
            more.clear();
            more.extend(now.iter().map(|place| match *place {
            more: &more,
            more: &more,
            None => {
            places.next_if(|_| implicit.is_none());
            prefix = Prefix {
            return Ok(out);
            return self.check_con(cx, e, h, gives, goal);
            return self.insert(cx, e, it, goal, &mut |el, cx, g| {
            return self.places_filled(cx, e, bound, goal);
            Some(prefix.thing).filter(|&it| it != Thing::None),
            Some(text) => (Give::Text(text), at),
            text: List::EMPTY,
            text: List::EMPTY,
            Text::App(h, _) | Text::Section(h, _) => h,
            Text::Con(_) | Text::OwnCon(..) => self.con_function(cx, e, h),
            Text::Con(_) | Text::OwnCon(..) if goal.ahead == 0 => {
            Text::Sibling(_) => self.serve(cx, e, it.out.tm, it.ty, checked),
            Text::Sibling(_) if self.ambient(cx).second => {
            Text::Sibling(d) if let Some(it) = self.compiled_head(cx, h, d, &mut none) => Ok(it),
            ty = self.m.fresh_variable(cx.depth(), ty).1;
            ty = self.m.pi_cod(pi, ty);
            ty = self.m.pi_dom(pi);
            unreachable!("a section")
            unreachable!()
            unreachable!()
            unreachable!()
            Vec::new(),
            View::Ext(arity, ..) => {
            View::Ext(n, ..) if n <= left => {
            View::Pi(..) => {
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
            }));
            });
            };
            };
            };
        (h, &self.tree[places])
        (one, places.all(Option::is_some))
        );
        // (to read it may leave something out too)
        if left == 0 {
        if let Some(it) = self.place(goal.ahead).0 {
        if let Some(out) = self.enter_by(cx, e, goal, &mut |el, cx, g| {
        if let Text::Con(_) | Text::OwnCon(..) = tree[h] {
        let (body, cod) = (self.served(cx, e, it, false)?, self.quote(cx, it.ty));
        let (h, mut none) = (self.section(e).0, List::EMPTY);
        let (h, places) = self.section(e);
        let (left, depth) = (open - bound.len() as u32, cx.depth());
        let (mut more, mut binders) = (Vec::<(Give, Place)>::new(), Vec::<(Name, Val)>::new());
        let (mut places, mut skeleton) = (self.tree[places].iter().peekable(), it.skeleton);
        let (mut prefix, mut places) = (self.operator(cx, e)?, &tree[places]);
        let (mut ty, mut silent, levels) = match it.head {
        let (of, mut doms) = (
        let (out, ty) = self.section_past(cx, e, &[])?;
        let (tree, at, mut bound) = (self.tree, self.tree.at(e), bound.iter());
        let (tree, at, mut cx) = (self.tree, self.tree.at(e), outer);
        let (trial, open) = (self.begin_trial(), self.m.open_blanks());
        let at = self.tree.at(e);
        let each = |place: &Option<TmId>| match *place {
        let gives = Gives {
        let gives = Gives {
        let head = match self.tree[e] {
        let head = self.m.former(goal.ty);
        let it = self.apply(cx, e, prefix, gives, End::Check(goal), false)?;
        let it = self.apply(cx, e, prefix, gives, End::Synth, false)?;
        let more = Vec::from_iter(tree[places].iter().map(each));
        let mut bound = bound.iter().copied();
        let one = levels == 0 && !self.may_leave_out(it.skeleton);
        let open = places.iter().filter(|it| it.is_none()).count() as u32;
        let open = self.section(e).1.iter().filter(|it| it.is_none()).count() as u32;
        let pi = |b, (&(x, _), &a): (&(Name, Val), _)| self.m.out().pi(x, a, b);
        let prefix = self.operator(cx, e)?;
        let takes = self.operator(cx, e).map(|it| self.what_it_takes(cx, e, it));
        let Text::Section(_, places) = self.tree[e] else {
        let Text::Section(_, places) = tree[e] else {
        let Text::Section(h, places) = self.tree[e] else {
        let Text::Section(h, places) = tree[e] else {
        let tm = self.lams(&binders, body.tm);
        let ty = binders.iter().zip(&doms).rev().fold(cod, pi);
        let whole = self.m.open_blanks() == open;
        match self.m.view(head) {
        match self.tree[h] {
        match self.tree[h] {
        match self.tree[head] {
        Ok((out, ty))
        Ok((Out::term(self.mk(Node::The(ty, tm))), self.eval(outer, ty)))
        self.drop_trial(trial).does_not_count(Because::AskedAgain);
        self.hover_head(cx, e, prefix);
        self.hover_head(cx, e, prefix);
        self.hover_name(cx, antt_tree::made::Hovered::Node(e), ty);
        self.m.deeper();
        self.served(cx, e, it, true)
        takes.map(|(one, terms)| (one && whole, terms))
        while !places.is_empty() {
        while let Some(place) = places.peek()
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
        })? {
        };
        };
        };
        };
        };
        };
        };
        };
        };
    /// `bound`: the levels of the variables for its first open places.
    /// A section against a type (s4 §4.5).
    /// A section and its type (s4 §4.5).
    /// By the operator's type, at any arguments: whether it leaves nothing out, so that the section has one type, and whether each open
    /// place takes an element of a type.
    /// The application is a recursive call, which the match serves.
    /// The goal is entered as a λ enters it. `bound`: the levels of the variables for the places so far.
    fn enter_places(&mut self, cx: Cx, e: TmId, bound: &[u32], goal: Goal) -> Res<Out> {
    fn its_operator_takes(&mut self, cx: Cx, e: TmId) -> Res<(bool, bool)> {
    fn operator(&mut self, cx: Cx, e: TmId) -> Res<Prefix> {
    fn places_filled(&mut self, cx: Cx, e: TmId, bound: &[u32], goal: Goal) -> Res<Out> {
    fn section(&self, e: TmId) -> (TmId, &[Option<TmId>]) {
    fn section_past(&mut self, outer: Cx, e: TmId, bound: &[u32]) -> Res<(Out, Val)> {
    fn what_it_takes(&mut self, cx: Cx, e: TmId, it: Prefix) -> (bool, bool) {
    pub fn check_section(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn served(&mut self, cx: Cx, e: TmId, it: Applied, checked: bool) -> Res<Out> {
    pub fn synth_section(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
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
//! Sections: an operator with places left open (s4 §4.5).
impl El<'_, '_> {
use antt_tree::finding::{ExpectedFunctionType, Meets, Thing};
use antt_tree::Place;
use antt_tree::syntax::{List, Tm as Text, TmId};
use antt_values::{Lenv, Name, Node, Val, View};
use crate::call::{Applied, End, Give, Gives, Head, Prefix};
use crate::lam::binder_at;
use crate::wait::{Because, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res};
}
