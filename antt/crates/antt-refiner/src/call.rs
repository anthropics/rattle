// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names and applications; implicit and level arguments (s4 §4.2, §4.5, §4.11).

use crate::ahead::Needs;
use crate::drive::{blames_the_text, emptied};
use crate::fit::{At, Call, LevelArgs, Slot};
use crate::hover::{self, Noted};
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::told::{blank, sym};
use crate::unify::Pair;
use crate::wait::{Late, On, Role, Site, Speaks, Until, When};
use crate::{Cx, El, Goal, Out, Res};
use antt_tree::finding::parts::{BinderSort, InACall, NoDimension};
use antt_tree::finding::{
    BlankOrigin, ExpectedFunctionType, ImplicitRequired, Shown, Thing, TypeMismatch,
};
use antt_tree::made::Shows;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{Arg, ArgKind, ArgLabel, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::hold::Held;
use antt_values::level::FIRST_BLANK;
use antt_values::{
    BitSet, ConId, DataId, DefId, Entry, Kind, Labels, Lenv, Level, Levels, Name, Node, Open,
    RecId, Scope, Tag, Tm, Val, View,
};

#[derive(Default)]
pub struct State {
    pub slots: Vec<Slot>,
    pub values: Vec<Val>,
    terms: Vec<Tm>,
    pub levels: Vec<Level>,
    /// of each call, whether it will ask for its expected type
    pub ahead: Vec<Option<bool>>,
    pub holds_a_call: Vec<Option<bool>>,
    pub levels_in: Map<Tm, BitSet>,
    /// the parts of texts that did not fit, and how much was known then
    pub missed: Map<([usize; 2], u32, Tm, Val, bool), [u32; 4]>,
    pub most_missed: usize,
    pub met_again: usize,
    pub heads: crate::head::State,
    pub cons: crate::con::State,
    /// for words: text is being read again
    reads_anew: bool,
    /// the place of the refusal that last came of such a reading
    told_anew: Option<Place>,
}

impl State {
    /// The state for another run, which keeps what has been allocated.
    pub fn again(mut self) -> State {
        self.slots.clear();
        self.values.clear();
        self.terms.clear();
        self.levels.clear();
        State {
            slots: self.slots,
            values: self.values,
            terms: self.terms,
            levels: self.levels,
            levels_in: emptied(self.levels_in),
            heads: self.heads.again(),
            cons: self.cons.again(),
            ..State::default()
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Const {
    Def(DefId),
    Data(DataId, u32),
    Record(RecId),
    PathCon(ConId),
    /// a point constructor, as the function of its type's parameters and its fields
    Con(ConId),
    /// a point constructor that is short of fields, for which the last variables stand in its term
    Short(ConId),
}

/// What the first places of a constant's telescope hold, which no text writes.
#[derive(Clone, Copy)]
pub enum Leading {
    /// so many parameters of the blocks around
    Blocks(u32),
    /// the parameters of this data type
    ParamsOf(Val),
    /// the parameters in this tuple; `Val::STAR` stands for one that is to be found
    Shown(Val),
    /// the parts of this tuple, which a `use` line passes
    Passed(Val),
    /// the parameters of the type that a constructor states: so many of the blocks around, of so many in all
    Stated(u32, u32),
}

#[derive(Clone, Copy)]
pub enum Head {
    /// a term and its type
    Term(Out, Val),
    /// a constant with its closed type
    Const(Const, Tm, LevelArgs, Leading),
}

/// What is applied so far.
#[derive(Clone, Copy)]
pub struct Prefix {
    pub head: Head,
    /// the implicit places from here on
    pub skeleton: u32,
    pub thing: Thing,
    pub at: Place,
}

#[derive(Clone, Copy)]
pub enum Give {
    Text(TmId),
    Named(ArgLabel, TmId),
    Levels,
    /// a term in hand and its type
    Have(Out, Val),
}

/// The arguments that are left: those of the text, then others. Each has the place of the application up to it.
#[derive(Clone, Copy)]
pub struct Gives<'g> {
    pub text: List<Arg>,
    pub more: &'g [(Give, Place)],
}

/// How a spine ends.
#[derive(Clone, Copy)]
pub enum End {
    /// an explicit argument follows: what stands before its place is put in
    More,
    /// the implicit places at the end stay
    Keep,
    Synth,
    Check(Goal),
}

/// What a spine has come to.
#[derive(Clone, Copy)]
pub struct Applied {
    pub out: Out,
    pub ty: Val,
    pub skeleton: u32,
}

/// How far an argument can do without its domain.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Infers {
    /// it states its type
    Yes,
    /// it states its type, but for what the expected type is to tell
    ByItsGoal,
    No,
}

/// What gives a place its value.
pub type Make<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, &mut Call, usize, Val) -> Res;

/// Whether the result has met the goal.
#[derive(Clone, Copy, PartialEq)]
enum Met {
    No,
    /// it was matched, and the match could not tell
    Tried,
    Yes,
}

#[derive(Clone, Copy)]
struct Spine<'g> {
    cx: Cx,
    /// the whole application
    e: TmId,
    at: Place,
    end: End,
    want: bool,
    /// the arguments' values are wanted
    reads: bool,
    /// what is given beside the text: of a section, its operands and the variables for its open places
    more: &'g [(Give, Place)],
    /// where the terms of the arguments begin
    terms: usize,
    /// the note of its head, for hovers
    head: u32,
}

impl El<'_, '_> {
    fn next_given(&self, gives: Gives) -> Option<(Give, Place)> {
        match self.tree[gives.text].first() {
            None => gives.more.first().copied(),
            Some(arg) => Some((
                match arg.kind {
                    ArgKind::Explicit(e) => Give::Text(e),
                    ArgKind::Named(label, e) => Give::Named(label, e),
                    ArgKind::Levels(_) => Give::Levels,
                },
                arg.upto,
            )),
        }
    }

    /// A name, an application or a projection.
    pub fn check_spine(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
        let (h, text) = self.head_and_args(e);
        if let Text::Blank | Text::Proj(..) | Text::ProjN(..) = self.tree[h]
            && self.is_printed_blank(e)
        {
            return self.check_printed_blank(cx, e, goal);
        }
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
            return self.check_con(cx, e, h, Gives { text, more: &[] }, goal);
        }
        Ok(self.whole_call(cx, e, End::Check(goal), goal.want)?.out)
    }

    /// A name, an application or a projection, synthesized.
    pub fn synth_spine(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
        let it = self.whole_call(cx, e, End::Synth, want)?;
        Ok((it.out, it.ty))
    }

    pub fn head_and_args(&self, e: TmId) -> (TmId, List<Arg>) {
        match self.tree[e] {
            Text::App(h, args) => (h, args),
            _ => (e, List::EMPTY),
        }
    }

    pub fn whole_call(&mut self, cx: Cx, e: TmId, end: End, want: bool) -> Res<Applied> {
        let (h, mut text) = self.head_and_args(e);
        if let Text::Con(_) | Text::OwnCon(..) = self.tree[h] {
            let keeps = matches!(end, End::Keep);
            return self.synth_con(cx, e, h, Gives { text, more: &[] }, (keeps, want));
        }
        let more = &[][..];
        if let Text::Sibling(d) = self.tree[h]
            && let Some(prefix) = self.compiled_head(cx, h, d, &mut text)
        {
            self.at_its_own_levels(cx, d, e)?;
            self.hover_head(cx, e, prefix);
            let it = self.apply(cx, e, prefix, Gives { text, more }, end, false)?;
            let out = self.served(cx, e, it, matches!(end, End::Check(_)))?;
            return Ok(Applied { out, ..it });
        }
        if let End::Check(_) = end {
            self.matches.heads_a_check(self.tree, h);
        }
        if let Text::Proj(r, _) | Text::ProjN(r, ..) = self.tree[h] {
            let (out, ty) = self.synth(cx, r, true)?;
            let (out, ty) = self.unwrapped(cx, self.tree.at(h), out, ty)?;
            let f = self.m.former(ty);
            let rest = move |el: &mut El<'_, '_>, end, want| {
                let prefix = el.projected(cx, h, out, ty)?;
                el.hover_head(cx, e, prefix);
                el.apply(cx, e, prefix, Gives { text, more: &[] }, end, want)
            };
            return match self.m.blocker(f) {
                Some(_) => self.rest_waits(cx, e, end, f, move |el, end, _| rest(el, end, true)),
                None => rest(self, end, want),
            };
        }
        let prefix = self.head(cx, h, &mut text, want)?;
        self.hover_head(cx, e, prefix);
        self.apply(cx, e, prefix, Gives { text, more }, end, want)
    }

    /// The prefix at these arguments. `e`: the whole application. `want`: its value is wanted; the prefix's own is at hand or can be had.
    pub fn apply(
        &mut self,
        cx: Cx,
        e: TmId,
        prefix: Prefix,
        gives: Gives,
        end: End,
        want: bool,
    ) -> Res<Applied> {
        self.m.meter.probe();
        let calls = &self.calls;
        let marks = (calls.values.len(), calls.slots.len(), calls.terms.len());
        let (terms, at, levels) = (marks.2, self.tree.at(e), calls.levels.len());
        let recursive =
            matches!(prefix.thing, Thing::Decl(d) if self.being_compiled(cx, d).is_some());
        // (a head that states no type may come to compute, and then the kernel does not check the arguments where they stand;
        // where each part is read nothing is left to the kernel anyway)
        let states = self.each_part_is_read()
            || !matches!(prefix.head, Head::Term(it, _) if !self.states_its_type(cx, it.tm));
        let spine = Spine {
            cx: if recursive {
                self.in_a_recursive_call(cx)
            } else {
                self.for_arguments(cx, e, prefix.head)
            },
            e,
            at,
            end,
            want,
            reads: want || recursive || !states,
            more: gives.more,
            terms,
            head: self.told.head.take().unwrap_or(hover::NONE),
        };
        let before = recursive.then(|| self.open_before_a_call(cx, e)).flatten();
        self.now.around += 1;
        let done = self.applied_to(&spine, prefix, gives);
        self.now.around -= 1;
        let stays = |el: &mut Self| before.map_or(Ok(()), |it| el.no_subject_has_left(cx, e, it));
        let done = done.and_then(|it| stays(self).map(|()| it));
        self.calls.values.truncate(marks.0);
        self.calls.slots.truncate(marks.1);
        self.calls.terms.truncate(marks.2);
        self.calls.levels.truncate(levels);
        done.inspect(|_| self.hover(cx, || Noted::Used(spine.head)))
    }

    fn applied_to(&mut self, s: &Spine, mut prefix: Prefix, mut gives: Gives) -> Res<Applied> {
        let (cx, mut around) = (s.cx, self.operator_sees_them(s, prefix.head));
        loop {
            let mut c = match prefix.head {
                Head::Const(what, ty, levels, _) => {
                    let con = if let Const::Con(c) | Const::Short(c) = what {
                        Some(c)
                    } else {
                        None
                    };
                    let lv = Lenv::new(levels.all, cx.k.held());
                    self.call(&prefix, ty, levels, Scope::empty(lv), con)
                }
                Head::Term(out, ty) => {
                    let next = self.next_given(gives);
                    let more = matches!(s.end, End::More);
                    if next.is_none() && !more && !self.owes_a_place(s, ty, prefix.skeleton) {
                        self.hover(cx, || Noted::Used(s.head));
                        return self.ended(s, out, ty, prefix.skeleton);
                    }
                    let f = self.m.former(ty);
                    let View::Pi(..) = self.m.view(f) else {
                        let tm = self.m.out().app(out.tm, &self.calls.terms[s.terms..]);
                        let out = Out { tm, ..out };
                        self.calls.terms.truncate(s.terms);
                        prefix.head = Head::Term(out, ty);
                        self.hover(cx, || Noted::Broken(s.head));
                        match self.no_function(s, &mut prefix, &mut gives, out, f)? {
                            Some(done) => return Ok(done),
                            None => continue,
                        }
                    };
                    let (text, scope) = (self.m.text_in(f), self.m.scope_of(f));
                    let states = !self.each_part_is_read() && self.states_its_type(cx, out.tm);
                    let it = self.call(&prefix, text, LevelArgs::NONE, scope, None);
                    Call { states, ..it }
                }
            };
            let leading = match prefix.head {
                Head::Const(.., leading) => Some(leading),
                _ => None,
            };
            let begun = (leading, prefix.skeleton);
            let last = self.lay(s, &mut c, &mut prefix.skeleton, &mut gives, leading)?;
            if !s.more.is_empty() {
                c.sees = self.see_later_binders(&c, around);
                around |= !c.sees.is_empty();
            }
            let goal = match s.end {
                End::Check(goal) if last && self.is_plain(c.cod) => Some(goal),
                _ => None,
            };
            let laid = match self.mode.hovers {
                true => self.calls.slots[c.first..][..c.len].to_vec(),
                false => Vec::new(),
            };
            let filled = self.fill_places(s, &mut c, goal);
            if filled.is_err() && self.mode.hovers {
                self.hover_refused((cx, s.e, s.head), &mut c, &laid);
            }
            let met = filled?;
            for p in 0..c.len {
                let tm = match self.slot(&c, p).is {
                    At::Done(tm) => tm,
                    At::Found if self.is_param(&c, p) => Tm(0),
                    _ => {
                        let (v, dom) = (self.value_at(&c, p), self.slot(&c, p).dom);
                        let v = self.m.open(v);
                        if self.sketch && v.stale() {
                            let stated = self.read(&mut c, p, dom);
                            self.told.found_at.push([v, stated]);
                        }
                        let ty = match self.m.is_introduction(v) || v.tag() == Tag::Con {
                            true => self.read(&mut c, p, dom),
                            false => Val::NONE,
                        };
                        // (what a line, a block or the expected type passes stays as it is)
                        let given =
                            matches!(leading, Some(Leading::Passed(_) | Leading::ParamsOf(_)))
                                && p < self.how_many(leading);
                        let found = match (!given).then(|| self.no_field(&mut c, p, v)) {
                            Some(Some(labels)) => self.mk(Node::Rec(labels, &[])),
                            _ => self.what_was_found(cx, &c, p, [v, ty], s.at),
                        };
                        match self.slot(&c, p).applied {
                            true if v.neutral() => self.m.applied_all_the_way(found, dom),
                            true => self.m.as_found(cx.k, found, ty),
                            false if given => found,
                            false => {
                                let found = self.m.shortened(found);
                                self.m.as_found(cx.k, found, ty)
                            }
                        }
                    }
                };
                self.calls.terms.push(tm);
            }
            let ty = match s.end {
                End::Check(goal) if met => goal.ty,
                _ => {
                    let (len, cod) = (c.len, c.cod);
                    self.read(&mut c, len, cod)
                }
            };
            // (while arguments follow, the term stays the head's and those so far are kept)
            let follows = c.con.is_none() && self.next_given(gives).is_some();
            let round = self.calls.terms.len() - c.len;
            let out = self.built(s, &mut c, prefix.head, follows);
            if self.mode.hovers {
                let terms = self.calls.terms[round..].to_vec();
                self.hover_round((cx, s.e, s.head), (&c, laid, terms), begun);
            }
            self.calls.values.truncate(c.base);
            self.calls.slots.truncate(c.first);
            if !follows {
                self.calls.terms.truncate(s.terms);
            }
            match (c.con, self.next_given(gives)) {
                (Some(_), Some((Give::Named(label, _), _))) => {
                    return Err(self.names_no_place(&c, (prefix.skeleton, None), label));
                }
                (Some(_), Some((_, at))) if !matches!(s.end, End::Keep) => {
                    let (constructor, call) = (c.head, s.at);
                    let it = TypeMismatch::TooManyArgumentsForThisConstructor { constructor, call };
                    return Err(it.at(at));
                }
                _ => {}
            }
            if met || c.con.is_some() {
                if let (End::Check(goal), false) = (s.end, met) {
                    self.hover(cx, || Noted::Used(s.head));
                    self.meets_goal(cx, s.at, &c, ty, goal.ty)?;
                }
                let skeleton = prefix.skeleton;
                return Ok(Applied { out, ty, skeleton });
            }
            prefix.head = Head::Term(out, ty);
            if matches!(s.end, End::More) && self.next_given(gives).is_none() {
                let f = self.m.former(ty);
                if !self.is_implicit(prefix.skeleton) && !self.is_partial_or_sub(f) {
                    let skeleton = prefix.skeleton;
                    return Ok(Applied { out, ty, skeleton });
                }
            }
        }
    }

    pub fn call(
        &mut self,
        p: &Prefix,
        cod: Tm,
        levels: LevelArgs,
        scope: Scope,
        con: Option<ConId>,
    ) -> Call {
        let before = self.calls.levels.len();
        let mut open = BitSet::NONE;
        if levels.left_out != 0 {
            let all = self.m.terms.levels(levels.all);
            self.calls.levels.extend(all);
            open = BitSet::first(levels.left_out as usize).up(all.len() - levels.left_out as usize);
        }
        Call {
            found: before..self.calls.levels.len(),
            base: self.calls.values.len(),
            first: self.calls.slots.len(),
            len: 0,
            cod,
            unknown: BitSet::NONE,
            named: BitSet::NONE,
            stale: false,
            left_out: (open.clone(), false),
            levels,
            open,
            scope,
            known: 1,
            tells: 0,
            instances: BitSet::NONE,
            sees: BitSet::NONE,
            walked: None,
            stand_ins: (Vec::new(), BitSet::NONE),
            misses: 0,
            head: p.thing,
            head_at: p.at,
            born: self.m.blanks_made(),
            con,
            short: matches!(p.head, Head::Const(Const::Short(_), ..)),
            states: match p.head {
                Head::Const(Const::Con(_), .., leading) => matches!(leading, Leading::ParamsOf(_)),
                Head::Const(Const::Short(_), ..) => false,
                Head::Const(..) => true,
                Head::Term(..) => false,
            },
            blocks: match p.head {
                Head::Const(.., Leading::Blocks(n) | Leading::Stated(n, _)) => n,
                _ => 0,
            },
        }
    }

    fn is_param(&mut self, c: &Call, p: usize) -> bool {
        (c.con).is_some_and(|con| p < self.m.con_of(con).1.params.len())
    }

    fn is_implicit(&self, skeleton: u32) -> bool {
        self.place(skeleton).0.is_some()
    }

    fn is_partial_or_sub(&mut self, f: Val) -> bool {
        match self.m.kind_of(f) {
            Some(Kind::Sub) => true,
            Some(Kind::Pi) => {
                let dom = self.m.pi_dom(f);
                self.m.kind_of(dom) == Some(Kind::ProofSort)
            }
            _ => false,
        }
    }

    /// With no argument left: an implicit place is next, perhaps behind proofs.
    fn owes_a_place(&mut self, s: &Spine, ty: Val, skeleton: u32) -> bool {
        let keeps = matches!(s.end, End::Keep) && self.is_implicit(skeleton);
        skeleton != 0 && !keeps && {
            let ty = self.m.open(ty);
            match self.m.view(ty) {
                View::Pi(..) => self.behind_proofs(self.m.text_in(ty), skeleton),
                _ => self.is_implicit(skeleton),
            }
        }
    }

    /// Gives the written arguments their places, as far as the text shows its binders. `true`: the spine ends here.
    fn lay(
        &mut self,
        s: &Spine,
        c: &mut Call,
        skeleton: &mut u32,
        gives: &mut Gives,
        leading: Option<Leading>,
    ) -> Res<bool> {
        let terms = self.m.terms;
        let silent = self.how_many(leading);
        let (mut filling, mut last) = (false, false);
        let places = match self.tree[s.e] {
            Text::Section(_, places) => places.len(),
            _ => 0,
        };
        while let Node::Pi(dom, cod) = terms.node(c.cod) {
            let next = self.next_given(*gives);
            let at = next.map_or(s.at, |it| it.1);
            let (implicit, after) = self.place(*skeleton);
            let is = match (implicit, next) {
                _ if c.len < silent => At::Stated,
                _ if matches!(terms.node(dom), Node::PrfSort(_)) => {
                    let ends = next.is_none() && !matches!(s.end, End::More);
                    if ends && !self.behind_proofs(c.cod, *skeleton) {
                        last = true;
                        break;
                    }
                    At::Proof(self.places(*skeleton).flatten().next().filter(|_| ends))
                }
                (Some(_), Some((Give::Have(out, ty), _))) if filling => At::Have(out, ty),
                (Some(it), Some((Give::Named(label, e), _))) => {
                    let name = self.name(label.label.name);
                    if (name, label.instance) == (it.name, it.instance) {
                        At::Text(e)
                    } else if self.in_the_run(after, name, label.instance) {
                        omitted(it.name, it.instance)
                    } else if c.len > silent {
                        break;
                    } else {
                        return Err(self.names_no_place(c, (*skeleton, None), label));
                    }
                }
                (Some(_), None) if matches!(s.end, End::Keep) => {
                    last = true;
                    break;
                }
                (Some(it), _) => omitted(it.name, it.instance),
                (None, None) => {
                    last = true;
                    break;
                }
                (None, Some((Give::Text(e), _))) => At::Text(e),
                (None, Some((Give::Have(out, ty), _))) => {
                    // (from the first field on that is missing, which is past a section's places)
                    filling = c.con.is_some() && s.more.len() - gives.more.len() >= places;
                    At::Have(out, ty)
                }
                (None, Some(_)) if c.len > silent => break,
                (None, Some((Give::Named(label, _), _))) => {
                    return Err(self.names_no_place(c, (*skeleton, None), label));
                }
                (None, Some((Give::Levels, at))) => {
                    return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(at));
                }
            };
            let is = match is {
                At::Text(e)
                    if matches!(self.tree[e], Text::Blank)
                        && self.is_plain(dom)
                        && s.more.is_empty()
                        && self.ambient(s.cx).compared == 0 =>
                {
                    At::Blank(e)
                }
                is => is,
            };
            if let At::Text(_) | At::Blank(_) | At::Have(..) = is {
                match gives.text.is_empty() {
                    true => gives.more = &gives.more[1..],
                    false => gives.text = gives.text.skip(1),
                }
            }
            if c.len >= silent {
                *skeleton = after;
            }
            let by_name = implicit.is_some();
            if let (Some(it), At::Text(e), true) = (implicit, is, self.wording) {
                (self.told.given_by_name).push((self.calls.slots.len(), it, e));
            }
            self.calls.slots.push(Slot {
                was: None,
                lacks: None,
                applied: false,
                dom,
                is,
                at,
                by_name,
            });
            (c.len, c.cod) = (c.len + 1, cod);
        }
        if !matches!(terms.node(c.cod), Node::Pi(..)) {
            last = self.next_given(*gives).is_none() && !self.is_implicit(*skeleton);
        }
        self.lay_leading(s.cx, c, leading)?;
        Ok(last && !matches!(s.end, End::More))
    }

    /// By the head's type as it is written: what is left out sees them, and so does an argument whose domain names what does. `around`: what
    /// the type names beside its own places does.
    fn see_later_binders(&mut self, c: &Call, around: bool) -> BitSet {
        let mut sees = BitSet::NONE;
        for p in 0..c.len {
            let Slot { dom, is, .. } = self.slot(c, p);
            let its = match is {
                At::Text(_) | At::Instance(_) => {
                    around && self.m.terms.loose(dom) as usize > p
                        || (self.m.variables_below(dom, p).iter()).any(|x| sees.has(p - 1 - x))
                }
                At::Have(..) | At::Done(_) | At::Proof(_) => false,
                _ => true,
            };
            if its {
                sees.add(p);
            }
        }
        sees
    }

    /// The type of a section's operator names the binders that the section takes: reading it has left something out.
    fn operator_sees_them(&mut self, s: &Spine, head: Head) -> bool {
        let text = s.more.iter().find(|it| matches!(it.0, Give::Text(_)));
        let (Head::Term(_, ty), Some(&(Give::Text(e), _))) = (head, text) else {
            return false;
        };
        self.later_binders(s, e).first().is_some_and(|&first| {
            let ty = self.quote(s.cx, ty);
            self.m.terms.mentions(ty, 0, s.cx.index(first) + 1)
        })
    }

    /// How many places lead.
    pub fn how_many(&self, leading: Option<Leading>) -> usize {
        match leading {
            Some(Leading::Blocks(n) | Leading::Stated(_, n)) => n as usize,
            Some(Leading::ParamsOf(ty)) => self.m.params(ty).len(),
            Some(Leading::Passed(all) | Leading::Shown(all)) => self.m.parts(all).len(),
            None => 0,
        }
    }

    /// The places are laid out: which are named, and what leads.
    pub fn lay_leading(&mut self, cx: Cx, c: &mut Call, leading: Option<Leading>) -> Res {
        self.note_places([c.len; 2], c.cod, &mut c.named);
        for p in 1..c.len {
            self.note_places([p, c.len], self.slot(c, p).dom, &mut c.named);
        }
        c.unknown = BitSet::first(c.len);
        self.calls.values.truncate(c.base);
        self.calls.values.resize(c.base + c.len, Val::STAR);
        for p in 0..self.how_many(leading).min(c.len) {
            match leading {
                Some(it @ (Leading::ParamsOf(of) | Leading::Passed(of))) => {
                    let v = match it {
                        Leading::Passed(_) => self.m.part(of, p),
                        _ => self.m.params(of).get(p),
                    };
                    let is = match it {
                        Leading::Passed(_) => {
                            let tm = self.quote_or_name(cx, v, Val::NONE, c.head_at);
                            self.m.hold_always(Held::Read(cx.k, tm, [v, Val::NONE]));
                            At::Done(tm)
                        }
                        _ => At::Found,
                    };
                    self.slot_is(c, p, is);
                    self.know(c, p, v);
                }
                Some(Leading::Shown(all)) if self.m.part(all, p) != Val::STAR => {
                    self.slot_is(c, p, At::Found);
                    self.know(c, p, self.m.part(all, p));
                }
                Some(Leading::Blocks(n) | Leading::Stated(n, _)) if p < n as usize => {
                    let (out, ty) = self.block_parameter(cx, p, c.head_at)?;
                    if !self.calls.heads.left_open {
                        self.slot_is(c, p, At::Done(out.tm));
                        self.know(c, p, out.val);
                    } else {
                        self.slot_is(c, p, At::Have(out, ty));
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The neutral value at this place is of a record type that has no field, as it stands.
    fn no_field(&mut self, c: &mut Call, p: usize, v: Val) -> Option<Labels> {
        let dom = self.slot(c, p).dom;
        (v.neutral() && !matches!(self.m.node(dom), Node::Type(_) | Node::Pi(..))).then_some(())?;
        let ty = self.read(c, p, dom);
        let ty = self.m.open(ty);
        match self.m.view(ty) {
            View::RecTy(labels, []) => Some(labels),
            View::Record(r, ..) => Some(self.m.record(r))
                .filter(|it| it.fields.is_empty())
                .map(|it| it.labels),
            _ => None,
        }
    }

    /// A text that is no binder sort, subtype or partial type.
    pub fn is_plain(&self, dom: Tm) -> bool {
        match self.m.node(dom) {
            Node::Pi(a, _) => !matches!(self.m.node(a), Node::PrfSort(_)),
            Node::Interval | Node::CofSort | Node::PrfSort(_) | Node::Sub(..) => false,
            Node::Let(..) | Node::Sys(_) | Node::The(..) | Node::Moved(..) => {
                self.m.terms.flags(dom) & antt_values::term::DIM == 0
            }
            _ => true,
        }
    }

    /// An implicit place stands right behind the proofs with which the type begins.
    pub fn behind_proofs(&self, mut ty: Tm, mut skeleton: u32) -> bool {
        let terms = self.m.terms;
        while let Node::Pi(dom, cod) = terms.node(ty)
            && let Node::PrfSort(_) = terms.node(dom)
        {
            (ty, skeleton) = (cod, self.place(skeleton).1);
        }
        self.is_implicit(skeleton)
    }

    fn in_the_run(&self, mut skeleton: u32, name: Name, instance: bool) -> bool {
        while let (Some(it), after) = self.place(skeleton) {
            if (it.name, it.instance) == (name, instance) {
                return true;
            }
            skeleton = after;
        }
        false
    }

    #[cold]
    fn names_no_place(
        &mut self,
        c: &Call,
        (mut skeleton, applied): (u32, Option<(Shown, Shown)>),
        label: ArgLabel,
    ) -> Finding {
        let (name, at) = (self.name(label.label.name), label.label.at);
        if self.in_the_run(skeleton, name, !label.instance) {
            let (binder, binds) = (binder(name, !label.instance), false);
            return TypeMismatch::InOtherBrackets { binder, binds }.at(at);
        }
        let given = Thing::Label(label.label.name, label.instance);
        if self.is_con(c.head) {
            let (written, constructor) = (given, c.head);
            return TypeMismatch::NamesNoImplicitField {
                written,
                constructor,
            }
            .at(at);
        }
        let mut expected = Vec::new();
        while let (Some(it), after) = self.place(skeleton) {
            expected.push(binder(it.name, it.instance));
            skeleton = after;
        }
        TypeMismatch::NoImplicitArgumentOfThatName {
            given,
            expected,
            applied,
        }
        .at(at)
    }

    /// Every place gets its term, and its value if that is wanted. `true`: the result has met the goal.
    fn fill_places(&mut self, s: &Spine, c: &mut Call, goal: Option<Goal>) -> Res<bool> {
        let mut met = Met::No;
        // nothing behind a face is read before it holds
        for p in 0..c.len {
            match self.slot(c, p).is {
                At::Proof(_) => self.settle_place(s, c, p)?,
                At::Instance(_) => c.instances.add(p),
                _ => {}
            }
        }
        self.in_written_order(s, c, goal, &mut met)?;
        (0..c.len).try_for_each(|p| self.settle_place(s, c, p))?;
        self.make_all_levels(c);
        Ok(met == Met::Yes)
    }

    /// From left to right. The goal is met before the first argument that needs it, or last.
    fn in_written_order(
        &mut self,
        s: &Spine,
        c: &mut Call,
        goal: Option<Goal>,
        met: &mut Met,
    ) -> Res {
        let shows = |el: &mut Self, ty| {
            let ty = el.m.open(ty);
            el.m.blocker(ty).is_none()
        };
        let con = c.con.is_some() && !c.short;
        let early = goal.filter(|goal| !con && shows(self, goal.ty));
        let (mut free_from, mut least, mut gave_way) = (0, Needs::Early, BitSet::NONE);
        // a constructor's fields and a section's operands are all read before an instance whose type they tell is looked up
        let hears = con || matches!(self.tree[s.e], Text::Section(..));
        // and at its data type it reads them in turn, as `chain` does
        let in_turn = con && goal.is_some();
        let mut late = BitSet::NONE;
        // arguments that gave way, for a blank and for a place, with the counts at which they did
        let mut gave = [const { (BitSet::NONE, [0; 2]) }; 2];
        let now = |el: &Self, c: &Call, lacks| [c.tells, if lacks { 0 } else { el.m.moves() }];
        for p in 0..c.len {
            let slot = self.slot(c, p);
            if hears && matches!(slot.is, At::Instance(_)) && self.lacks(c, p, slot.dom) {
                late.add(p);
            }
            if let (Some(goal), At::Text(e), Met::No) = (early, slot.is, *met)
                && !slot.by_name
                && p >= free_from
                && let asks = self.asks(s.cx, c, p, e)
                && asks >= least
            {
                match self.stop_of_walk(c, p) {
                    Some(_) if asks == Needs::Early => least = Needs::Yes,
                    Some(stop) => free_from = stop + 1,
                    None => self.meet_goal(s, c, goal, met, true)?,
                }
            }
            let again = std::mem::take(&mut gave_way);
            for q in std::iter::once(p).chain(again.iter()) {
                if !matches!(self.slot(c, q).is, At::Text(_) | At::Have(..)) {
                } else if (gave.iter().zip([false, true]))
                    .any(|(it, lacks)| it.0.has(q) && it.1 == now(self, c, lacks))
                {
                    gave_way.add(q);
                } else if !in_turn && let Some(lacks) = self.gives_way(c, q) {
                    gave_way.add(q);
                    let (it, now) = (&mut gave[usize::from(lacks)], now(self, c, lacks));
                    if std::mem::replace(&mut it.1, now) != now {
                        it.0 = BitSet::NONE;
                    }
                    it.0.add(q);
                } else {
                    let read = self.read_argument(s, c, q);
                    // (what is written before a call that is given up has been read)
                    if read
                        .as_ref()
                        .is_err_and(|no| self.may_be_given_up(s.cx, no))
                    {
                        for k in 0..q {
                            if let At::Text(_) = self.slot(c, k).is {
                                self.read_argument(s, c, k)?;
                            }
                        }
                    }
                    // (the fault may lie in what has given way)
                    if self.wording && read.as_ref().is_err_and(blames_the_text) {
                        for k in 0..q {
                            if let At::Text(_) = self.slot(c, k).is {
                                let fault = self.read_argument(s, c, k).err();
                                self.fails_too(fault.filter(|it| it.open.is_none()));
                            }
                        }
                    }
                    read?;
                    self.look_up_what_is_known(s, c, p + 1, &late)?;
                }
            }
            self.look_up_what_is_known(s, c, p + 1, &late)?;
        }
        let left = (0..c.len).any(|p| matches!(self.slot(c, p).is, At::Text(_)));
        if let Some(goal) = early.filter(|_| left && *met != Met::Yes) {
            self.meet_goal(s, c, goal, met, true)?;
        }
        match goal {
            Some(goal) if *met != Met::Yes => self.meet_goal(s, c, goal, met, false),
            _ => Ok(()),
        }
    }

    /// A call in the argument would have to wait for what its domain leaves open. `true`: for a place.
    fn gives_way(&mut self, c: &mut Call, p: usize) -> Option<bool> {
        let Slot {
