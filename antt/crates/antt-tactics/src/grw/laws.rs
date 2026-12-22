






































                (Former::Field(label), named, None, vec![field])
                argument(tc, vars, a, &bound)?,
                argument(tc, vars, b, &bound)?,
                bound.push(variable(tc, dom).1);
                carrier,
                ends,
                let d = tc.definition(head)?.0;
                let field = tc.cut(&spine, front.len());
                middle,
                n < all,
                named?,
                None
                None,
                premise,
                premises: [first.premise, second.premise],
                sides,
                Some((Lemma::Def(head.clone(), d), tc.named_function(head)?))
                spine.arguments().take(front.len()).collect(),
                stages(tc, rest).iter().map(|it| it.former).collect(),
                ty = tc.m.pi_cod(pi, bound[bound.len() - 1]);
                under,
                written.get_or_insert(it);
            (ends[0] != ends[1]).then_some(Link {
            ))
            ),
            .before
            .checked_sub(2)
            .copied()
            .filter(|_| kind == 0 || kind == 2)?;
            .iter()
            .len()
            .zip(other.before.iter().copied());
            [None, None] => Kind::Congruence,
            [Some(a), Some(b)] => (self.chain(tc, relations, n, [a, b])).ok_or("FitsEverything")?,
            [Some(a), Some(b)] if a == b => Kind::Reflexivity,
            ];
            _ => Kind::Rule,
            _ => of.vars.truncate(n),
            _ => return Ok((kind, Vec::new())),
            at: entry.at,
            back: entry.back,
            before: args.to(n).to_vec(),
            carrier: Some(carrier),
            end,
            false => Ok((kind, links)),
            false => tc.premises_of(&lemma, function.ty, &[]),
            false if end.sides.iter().any(applied) => Err("CarriesAProofUnderItsOwnArgument"),
            field_of: None,
            former: Former::Declared([kind, item, sort]),
            function,
            head: None,
            it => {
            it if self.0.is_empty() => Some(it),
            kind,
            Kind::Congruence => self.links(tc, relations, n),
            Kind::Congruence if entry.back => return marked("Congruence"),
            Kind::Reflexivity if entry.back => return marked("Reflexivity"),
            Kind::Transitivity { .. } if entry.back => return marked("Transitivity"),
            lemma,
            let (mut ty, mut bound) = (self.vars[premise].ty, Vec::new());
            let (var, x) = variable(tc, dom);
            let [a, b] = [a, b].map(|it| argument(tc, &self.vars[..n], it, &[]));
            let [a, b] = none.read(tc, rest)?.sides;
            let [a, b] = relations.read(tc, ty)?.sides;
            let ends = [
            let kind = Refusal::DependsOnUnadmitted;
            let middle = first.ends[1];
            let named = heads.first().and_then(|head| {
            let rest = self.rests[n];
            let second = links.iter().find(|it| it.ends == [middle, sides[1]])?;
            let spine = headed_by(tc, vars, side);
            let spine = tc.spine(self.whole)?;
            let under = bound.len() as u32;
            let vars = &self.vars[..premise];
            links,
            named,
            named.push(tc.mentions_its_variable(pi));
            names,
            names.push(name);
            names_a_premise: (0..n).any(|k| of.premise[k] && of.named[k]),
            None => (
            of,
            premise,
            rests,
            rests.push(tc.m.pi_cod(pi, x));
            return found;
            return named.ok_or_else(|| No::new(kind, Class::EntryUnusable, "", entry.at));
            return Some(tc.cut(&spine, spine.frames.len() - 2));
            self.chain(tc, &none, n, [a?, b?]).filter(|_| a != b)?;
            sides: [args.get(n), args.get(n + 1)],
            Some(&Frame::Proj(label)) => {
            Some((
            Some(_) => return None,
            Some(it) if self.0.contains(&it.former) => Some(Some(it)),
            Some(Kind::Transitivity {
            spine.is_some_and(|it| !matches!(it.1.frames[0], Frame::Proj(_)))
            text: entry.whole,
            true => Ok((Kind::Rule, links)),
            true => Vec::new(),
            vars,
            vars.push(var);
            while let Some((_, dom, pi)) = written_binder(tc, ty) {
            whole,
            }
            }
            }
            })
            })
            });
        !self.0.is_empty() && unfoldings(tc, ty, listed).is_some()
        &self,
        &self,
        &self.of
        (n, end): (usize, &Stated),
        (self.former, self.before.len()) == (other.former, other.before.len())
        (unfold_to_functions.0).extend(formers.iter().filter(|_| short));
        .and_then(|d| tc.locals.iter().position(|&it| it == d));
        .flatten()
        .with("entry", quoted(entry.whole))
        // (a data type or a record type)
        [all].into_iter().chain(0..all).find_map(|n| {
        [right, !right].map(|it| self.ends[usize::from(it)])
        _ => (None, None),
        all.extend(it);
        before,
        carrier,
        field_of: own.filter(|_| matches!(front[..], [Frame::Proj(_), ..])),
        former,
        from_the_left.find_map(|first| {
        head,
        if let found @ Some(_) = each(stated(tc, v)) {
        Is::Name(heads) => {
        Is::Where(read, _) | Is::Term(read) => read,
        let (kind, links) = of.kind(tc, &relations, (n, &end)).map_err(no_kind)?;
        let (mut vars, mut names, mut named) = (Vec::new(), Vec::new(), Vec::new());
        let (none, all) = (Relations::default(), self.vars.len());
        let [mine, its] = levels.map(|it| it.map_or(&[][..], |it| tc.m.terms.levels(it)));
        let applied = |&side: &Val| {
        let args = self
        let end = end.ok_or_else(|| no_kind("EndsInNoRelation"))?;
        let end = relations.read(tc, of.rests[n]);
        let former = tc.m.constant_node(self.whole);
        let former = tc.m.eval_in(cx.env, former);
        let Former::Declared(_) = self.former else {
        let goes_on = |&n: &usize| !unfold_to_functions.shows_in(tc, of.rests[n]);
        let kind = match end.sides.map(|it| argument(tc, vars, it, &[])) {
        let levels = [self, other].map(|it| it.carrier.map(|it| tc.m.levels_at(it)));
        let link = |premise: usize| {
        let links = match kind {
        let links = self.links(tc, relations, n);
        let listed = unfoldings(tc, ty, |it| match it {
        let listed = |it: Option<Stated>| it.filter(|it| self.0.contains(&it.former));
        let marked = |is| Err(unusable("grw-mark-on-no-rule", entry).with("is", Part::Word(is)));
        let mut from_the_left = links.iter().filter(|it| it.ends[0] == sides[0]);
        let mut rests = vec![function.ty];
        let mut written = None;
        let n = (0..of.vars.len()).take_while(goes_on).count();
        let n = args
        let next = tc.unfolding(v);
        let no_kind = |why| unusable("grw-entry-is-of-no-kind", entry).with("why", Part::Word(why));
        let of = (self.vars.iter()).position(|it| self.end.field_of == Some(it.key));
        let premise = match vars.is_empty() {
        let proved = (0..n).filter(|&k| self.is_proved(k));
        let universes = |(&p, &l)| (tc.m.universe_at(p), tc.m.universe_at(l));
        let vars = &self.vars[..n];
        listed.or(written).flatten()
        match front.iter().rfind(|it| !matches!(it, Frame::App(_))) {
        match kind {
        match links.is_empty() {
        middle: usize,
        mine.iter().zip(its).map(universes).chain(args).collect()
        n: usize,
        None::<()>
        of.is_some_and(|k| self.is_an_instance(k))
        Ok(Law {
        premises: [usize; 2],
        proved.filter_map(link).collect()
        relations.0.extend(formers);
        relations: &Relations,
        relations: &Relations,
        return Err(unusable("grw-entry-has-no-inferred-type", entry));
        return None;
        return Some(Stated {
        self.function.in_brackets.get(k) == Some(&true)
        self.premise[k] && !self.is_an_instance(k)
        self.vars.is_empty() && self.function.levels.is_empty()
        sides: [left, right],
        sides: [usize; 2],
        sides: [usize; 2],
        Some(tc.m.apps(former, self.before.iter().copied()))
        tc: &mut Tc,
        tc: &mut Tc,
        Telescope {
        v = as_written(tc, next);
        v = tc.unfolding(v);
        v.waits().then_some(())?;
        Vars::new(&self.vars, &self.function.levels, true)
        View::Call(d, ..) | View::Rigid(d, ..) => (Some(Former::Defined(d)), Some(spine.head)),
        View::Var(l) if own.is_none() => (Some(Former::Bound(l)), None),
        while let Some((name, dom, pi)) = binder(tc, rests[vars.len()]) {
        whole,
        |(frame, &x): (&Frame, &Val)| matches!(*frame, Frame::App(it) if tc.fold(it) == x);
        }
        }
        }
        }
        }
        }
        })
        })
        })
        });
        });
        };
        };
        };
        };
        };
        };
        };
    (spine.frames.len() == bound.len() && pairs.all(applied)).then_some(k)
    (Var { key, own: 0, ty }, x)
    ) -> Option<Kind> {
    ) -> Result<(Kind, Vec<Link>), &'static str> {
    /// a field, of whatever record
    /// If it is a transitivity as it is written: the relations in which it ends, and whether it ends before binders that these unfold to.
    /// It has no argument and no level.
    /// It is a premise that no look-up fills.
    /// Its relation is a field of an argument in `⦃ ⦄`.
    /// of a field, what the record comes from, if that has a name
    /// Of an entry that ends after `n` arguments and has these two for its sides.
    /// of each argument, whether nothing after it depends on it
    /// of each argument, whether the text after it names it
    /// the arguments that are its sides, the one between them, and the premises on the left and on the right
    /// The end on this side, then the other.
    /// The relation as a function of its sides.
    /// the text names a premise, in a place that computes away
    /// The type at the first unfolding that shows a listed relation; else as it is written.
    /// the variable of a pattern whose field the relation is
    /// what carries the relation's levels, if it has any
    /// what is left of the type before each argument, and after the last
    /// What it is if it ends so after `n` arguments. `Err`: why it is nothing.
    /// What stands before the sides of the two, pair by pair; levels as their universes.
    /// what stands before the sides: the arguments, or the field itself
    /// with its mark
    all
    at.is_some_and(|k| tc.local_rows[k].of.is_some())
    before: Vec<Val>,
    binder(tc, Some(ty).filter(|it| !it.waits())?)
    Bound(u32),
    carrier: Option<Val>,
    Congruence,
    Declared([u32; 3]),
    Defined(DefId),
    Field(Name),
    field_of: Option<Key>,
    fn chain(
    fn deref(&self) -> &Telescope {
    fn ends_a_chain(&self, tc: &mut Tc) -> Option<(Vec<Former>, bool)> {
    fn kind(
    fn links(&self, tc: &mut Tc, relations: &Relations, n: usize) -> Vec<Link> {
    fn of(tc: &mut Tc, lemma: Lemma, function: Function) -> Telescope {
    fn shows_in(&self, tc: &mut Tc, ty: Val) -> bool {
    for (formers, short) in opened.iter().filter_map(|it| it.ends_a_chain(tc)) {
    if !tc.is_a_rule(read, &function) || read.blanks.is_empty() && !tc.m.infers(read.term) {
    if let Some((carrier, args, [kind, item, sort])) = tc.constant(whole) {
    let &[ref front @ .., Frame::App(left), Frame::App(right)] = &spine.frames[..] else {
    let (dom, pi) = tc.term_pi(ty)?;
    let (former, head, carrier, before) =
    let (k, spine) = headed_by(tc, vars, v)?;
    let (level, x) = tc.rigid(ty);
    let (mut relations, mut unfold_to_functions) = (Relations::default(), Relations::default());
    let (named, carrier) = match tc.m.view(spine.head) {
    let applied =
    let at = called
    let called = (v.waits() && !tc.locals.is_empty()).then(|| tc.called(v));
    let function = tc.function(read);
    let functions = Res::<Vec<_>>::from_iter(list.iter().map(|it| function(tc, it)))?;
    let key = Key::Rigid(level);
    let key = tc.key_of(spine.head)?;
    let law = |(entry, mut of): (&Entry, Telescope)| {
    let laws = Res::from_iter(list.iter().zip(opened).map(law))?;
    let mut all = Vec::new();
    let mut pairs = spine.frames.iter().zip(bound);
    let mut v = as_written(tc, ty);
    let mut v = tc.fold(ty);
    let open = |(lemma, function)| Telescope::of(tc, lemma, function);
    let opened = Vec::from_iter(functions.into_iter().map(open));
    let own = tc.key_of(spine.head);
    let read = match &entry.is {
    let spine = tc.spine(v).filter(|_| !v.waits())?;
    let spine = tc.spine(whole)?;
    let ty = as_written(tc, ty);
    let v = tc.fold(v);
    loop {
    mut each: impl FnMut(Option<Stated>) -> Option<T>,
    named: Vec<bool>,
    No::new(Refusal::TacticRefused, Class::EntryUnusable, code, entry.at)
    of: Telescope,
    Ok((laws, relations))
    Ok((Lemma::Term(function.term), function))
    premise: Vec<bool>,
    pub at: Place,
    pub back: bool,
    pub end: Stated,
    pub ends: [usize; 2],
    pub fn beside(&self, tc: &mut Tc, other: &Stated) -> Vec<(Val, Val)> {
    pub fn ends_from(&self, right: bool) -> [usize; 2] {
    pub fn is_an_instance(&self, k: usize) -> bool {
    pub fn is_closed(&self) -> bool {
    pub fn is_like(&self, other: &Stated) -> bool {
    pub fn is_of_its_instance(&self) -> bool {
    pub fn is_proved(&self, k: usize) -> bool {
    pub fn pattern(&self) -> Vars<'_> {
    pub fn read(&self, tc: &mut Tc, ty: Val) -> Option<Stated> {
    pub fn relation(&self, tc: &mut Tc, cx: Cx) -> Option<Val> {
    pub former: Former,
    pub function: Function,
    pub head: Option<Former>,
    pub kind: Kind,
    pub lemma: Lemma,
    pub links: Vec<Link>,
    pub names: Vec<Name>,
    pub names_a_premise: bool,
    pub premise: usize,
    pub sides: [Val; 2],
    pub text: TmId,
    pub under: u32,
    pub vars: Vec<Var>,
    pub whole: Val,
    Reflexivity,
    rests: Vec<Val>,
    Rule,
    Some((tc.m.terms.binder(tc.m.text_in(pi)), dom, pi))
    Some((vars.iter().position(|it| it.key == key)?, spine))
    Some(Stated {
    tc.goes_to_the_kernel(entry.text, &function);
    tc: &mut Tc,
    Transitivity {
    ty: Val,
    type Target = Telescope;
    unfoldings(tc, ty, |it| {
    v
    while is_a_where_call(tc, v) {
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
    }
    }
    })
    });
    },
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
) -> Option<T> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The list of `grw`: what each entry states, and what it is by the shape of that.
/// A premise whose sides are two arguments of its entry, under so many binders of its own.
/// A type that applies a relation to two sides.
/// An entry and its statement; `vars` ends where the statement begins.
/// An entry's type, with a variable for each argument.
/// Folded, with the calls of `where` functions at its head opened.
/// Goes through the unfoldings of a type until `each` has an answer.
/// The argument at the head of the value, and what is done to it.
/// The entries in the list's order, and the relations by which they were read.
/// The name, the domain and the head form of a function type.
/// The number of the argument `x`, if the value is `x` at `bound` and no more.
/// The relations in which a listed transitivity ends.
/// The same of a type that is written as one.
/// The statement that a folded type is, as it stands.
/// The statements among the unfoldings of a type.
/// What tells one relation from another.
fn argument(tc: &mut Tc, vars: &[Var], v: Val, bound: &[Val]) -> Option<usize> {
fn as_written(tc: &mut Tc, ty: Val) -> Val {
fn function(tc: &mut Tc, entry: &Entry) -> Res<(Lemma, Function)> {
fn headed_by(tc: &mut Tc, vars: &[Var], v: Val) -> Option<(usize, Spine)> {
fn is_a_where_call(tc: &mut Tc, v: Val) -> bool {
fn stated(tc: &mut Tc, whole: Val) -> Option<Stated> {
fn unfoldings<T>(
fn unusable(code: &'static str, entry: &Entry) -> Box<No> {
fn variable(tc: &mut Tc, ty: Val) -> (Var, Val) {
impl Law {
impl Link {
impl Relations {
impl Stated {
impl std::ops::Deref for Law {
impl Telescope {
pub enum Former {
pub enum Kind {
pub fn binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
pub fn read(tc: &mut Tc, list: &[Entry]) -> Res<(Vec<Law>, Relations)> {
pub fn stages(tc: &mut Tc, ty: Val) -> Vec<Stated> {
pub fn written_binder(tc: &mut Tc, ty: Val) -> Option<(Name, Val, Val)> {
pub struct Law {
pub struct Link {
pub struct Relations(Vec<Former>);
pub struct Stated {
pub struct Telescope {
use antt_tree::finding::Kind as Refusal;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::{Cx, DefId, Name, Val, View};
use crate::added::*;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Is};
use crate::matcher::{Frame, Key, Spine, Var, Vars};
use crate::no::{Class, Part};
use crate::rules::quoted;
use crate::{No, Res, Tc};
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
}
}
}
}
}
