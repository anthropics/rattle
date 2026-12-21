





























                        && (args.iter()).any(|x| x.tag() > Tag::Con && x.tag() != Tag::Rec)
                        todo.push_back((x, [&fields[..], &[self.name(label)]].concat()));
                    !(s.frames.is_empty() || a_path && s.head.tag() == Tag::Var)
                    && self.keeps_its_name(q, part, *parts, (&read, false)).is_ok())
                    (2u8, self.m.aux(it), self.m.parts(it).from(1).to_vec()).hash(&mut so_far);
                    *met += all.len();
                    data && self.m.con_of(c).1.params.is_empty()
                    digest.inspect(|&it| lets.add(Listed::Spine(it), (level, Vec::new())));
                    for (&label, x) in self.m.terms.labels(labels).iter().zip(all.iter()) {
                    let a_path = s.frames.iter().all(|it| matches!(it, Frame::Proj(_)));
                    let digest = self.digests(&s).pop();
                    let ty = self.head_form(ty);
                    self.listed.remove(&key);
                    self.quote_to_the_letter(q, ty, &[], (through, None))
                    }
                (_, Some(s)) => {
                (_, Some(s)) if fields.is_empty() => {
                (by.alike)(read, q.lvl)
                (View::Con(c, args), _) => {
                (View::Data(.., args) | View::Record(.., args), _) => !args.is_empty(),
                (View::Rec(labels, all), _) if fields.len() < FIELDS_DEEP && *met < MOST_PARTS => {
                .borrow()
                .copied()
                .get(&(part.0, part.1[..k].to_vec()))
                .named
                _ => !matches!(v.tag(), Tag::Rec | Tag::Lam),
                _ => {}
                _ if !parts => {}
                Frame::App(x) => x.hash(&mut so_far),
                Frame::ExtApp(it) | Frame::Elim(it) => {
                Frame::Proj(f) => (1u8, f).hash(&mut so_far),
                if parts.is_empty() {
                let read = both.map(|ty| {
                lets.at_the_root.insert(v, early);
                lets.list(v, (level, fields.clone()));
                parts.retain(|part| part.0 < level);
                ty = Some(ts.get(then));
                || !(begins_a_proof && from == s.frames.len())
                }
                }
                }
                }
                }
                }
                });
            (_, None) | (Some(Some(true)), _) => return Ok(()),
            (None, Some(_)) => {}
            (shown.is_none()
            (Some(None), _) | (Some(Some(false)), Some(_)) => return Err(None),
            ..Unfolding::Nothing.into()
            .then(|| self.path_from(q, part))
            .then_some((from, part))
            // (not what can stand for something else, or at another type)
            // (what can stand for something else is named only where it was read before it was computed)
            _ => LetsHere::all(how.written_calls?.names?),
            _ => LetsHere::all(shown?.lets),
            calls.kept.borrow_mut().truncate(before.0);
            calls.patterns.set(before.1);
            eliminators_as_written: how.eliminators_as_written,
            Err(computed) => computed,
            fit: &|_| true,
            how.written_calls?.lets.as_ref()?,
            how.written_calls?.spec.depth,
            if !lets.listed.contains_key(&head_form) && self.m.kind_of(v) == Some(Kind::Thunk) {
            if its_own {
            if let Some(parts) = self.listed.get_mut(&key) {
            in_a_list,
            let (from, part) = (k + 1, lets.under(Listed::Spine(digest))?);
            let early = self.as_computed(v, drop) == v;
            let head_form = (computes && fields.is_empty()).then(|| self.force(v).v);
            let head_form = Listed::Value(self.force(v).v);
            let its_own = match (self.m.view(v), &spine) {
            let met = &mut lets.fields_met[level as usize];
            let mut ty = g.def(d).map(|def| ts.get(def.ty));
            let read = |r: &mut Self, q: Q, how: How<'_>| r.quote_spine(q, s, from, how);
            let so_far = self.as_computed(v, |it| lets.list(it, (level, fields.clone())));
            let spine = (v.neutral() && v.tag() != Tag::Cell).then(|| self.spine(v));
            let v = head_form.unwrap_or(so_far);
            let v = self.m.at_level(env, level);
            lets,
            lets,
            lets.fields_met.last().copied().unwrap_or(0),
            level as usize + 1,
            match (self.m.view(v), spine) {
            match *frame {
            matches!(ty, Some(Tm::Type(_)))
            named,
            None => s.head.hash(&mut so_far),
            Ok(()) => Some(self.path_from(q, part)),
            return Err(None);
            return Err(Some(computed));
            return None;
            self.add(Listed::Value(v), part);
            self.by_level.resize_with(level + 1, Vec::new);
            self.list_a_let(&mut lets, (level, v), [true; 3]);
            self.spines -= usize::from(matches!(key, Listed::Spine(_)));
            self.step();
            shown
            so_far.finish()
            Some((d, lv)) => (d, lv.levels()).hash(&mut so_far),
            Some(Variables::OfLets(lets)) => lets,
            Some(Variables::OfLets(lets)) => lets,
            unfolded.into_iter().any(|through| {
            while let Some(Tm::Pi(_, _, then)) = ty {
            written_calls: how.written_calls,
            || (shown.lets.at_the_root.get(&v)).is_some_and(|early| !early || q.lvl > depth)
            || crate::elab::termmap::alike_where_read(self.ts, uncounted, computed, written)
            || shown.in_a_list && words((computed, q.lvl), calls, false).0 > LONG_VALUE;
            }
            }
            }
            }
            }
            }
            })
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!lets.is_empty()).then_some(lets)
        (by.written)(self.m.aux(x), q.lvl, fits)
        (fields.iter()).fold(variable, |of, field| self.ts.add(Tm::Proj(of, *field)))
        (level, v): (u32, Val),
        (read, takes): (&Reads<'_, 'r, 'h>, bool),
        (this, parts): (&How<'_>, &How<'_>),
        );
        );
        // (a record is not written from its own fields while it is read)
        // (first as they are stated, then with the definitions of types unfolded)
        [computes, parts, data]: [bool; 3],
        asked.fired.get() || asked.own.contains(&v) || asked.own.contains(&self.force(v).v)
        at: &At<'_>,
        at: &At<'_>,
        both.is_none_or(|(own, here)| self.m.conv_ty(q.lvl as usize, own, here))
        by: &ByPlaces<'_>,
        drop_what_was_kept();
        drop_what_was_kept();
        fitting.min_by_key(|(x, fields)| (fields.len(), *x))
        for &level in levels {
        for key in self.by_level.drain(from..).flatten() {
        found.or_else(|| lets.under(Listed::Value(last)))
        how: How<'_>,
        how: How<'_>,
        if !named && takes && how.asked.is_none() {
        if (0..part.1.len()).any(|k| known(k) == Some(None)) {
        if how.calls.is_some_and(|stands| stands != Stands::Inside)
        if self.by_level.len() <= level {
        if v.tag() > Tag::Lit {
        let (from, part) = (digests.iter().enumerate().rev()).find_map(|(k, &digest)| {
        let (now, lets) = (self.force(v).v, LetsHere::all(shown.lets));
        let (shown, depth) = (
        let (ts, g) = (self.ts, self.g);
        let as_written = How {
        let before = (calls.kept.borrow().len(), calls.patterns.get());
        let begins_a_proof = this.calls.is_some_and(|it| it != Stands::Inside);
        let both = own.and_then(|&own| Some((own, self.type_at(at)?)));
        let calls = how.written_calls.ok_or(None)?;
        let computed = read(self, within, How { asked: None, ..how });
        let digests = (lets.lets.spines > 0).then(|| self.digests(s))?;
        let drop_what_was_kept = || {
        let fits = types.is_some_and(|both| {
        let fitting = (self.lets.listed.get(&key)?.iter()).filter(|part| (self.fit)(part.0));
        let from = self.by_level.len().min(level as usize);
        let known = |k: usize| {
        let last = self.as_computed(v, |it| found = found.or(lets.under(Listed::Value(it))));
        let lets = match this.variables {
        let level = part.0 as usize;
        let mut found = None;
        let mut lets = Lets::default();
        let mut so_far = antt_terms::store::FixedHasher::default();
        let mut todo = std::collections::VecDeque::from([(v, Vec::new())]);
        let named = Default::default();
        let named = self.steps() > within.until
        let names = match how.variables {
        let note = |named| shown.named.borrow_mut().insert(part.clone(), named);
        let own = names.lets.types.get(&self.as_computed(v, drop));
        let part = self.listed(lets, v).or_else(|| self.listed(lets, now))?;
        let part = self.listed(names, v)?;
        let read = |r: &mut Self, q: Q, how: How<'_>| r.quote_at_how(q, at, v, how);
        let shown = calls.lets.as_ref().ok_or(None)?;
        let shown = this.written_calls.and_then(|calls| calls.lets.as_ref());
        let states_a_type = |d| {
        let types = (self.m.part(x, 0).some()).and_then(|own| Some([own, self.type_at(at)?]));
        let uncounted = &mut crate::elab::termmap::Uncounted::in_a_task(calls.seen.stack());
        let unfolded: [Option<&dyn Fn(_) -> bool>; 2] = [None, Some(&states_a_type)];
        let variable = self.path_from(q, part);
        let variable = self.ts.add(Tm::Var(Ix(q.lvl - 1 - x)));
        let with = |frame: &Frame| {
        let within = q.within(self.steps() + STATEMENT_STEPS);
        let written = read(self, q, as_written);
        lets.fields_met.resize(
        lets: &mut Lets,
        LetsHere {
        LetsShown {
        match (known(part.1.len()), how.calls) {
        match self.keeps_its_name(q, part, how, (&read, true)) {
        match self.reference(s.head) {
        named.then_some(()).ok_or(None)
        note(None);
        note(Some(named));
        part: &PartOfALet,
        q: Q,
        q: Q,
        q: Q,
        q: Q,
        s.frames.iter().map(with).collect()
        s: &Spine,
        self.by_level[level].push(key);
        self.fields_met.truncate(level as usize);
        self.list(v, part);
        self.listed.entry(key).or_default().push(part);
        self.listed.is_empty()
        self.spines += usize::from(matches!(key, Listed::Spine(_)));
        Some(self.quote_frames(q, variable, 0, s, from..usize::MAX, *parts))
        ty.inspect(|&ty| _ = self.types.entry(v).or_insert(ty));
        use std::hash::{Hash, Hasher};
        v: Val,
        while let Some((v, fields)) = todo.pop_front() {
        x: Val,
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
        });
        })?;
        };
        };
        };
        };
        };
        };
        };
    #[expect(clippy::disallowed_methods, reason = "the type holds them")]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Option<TmId> {
    ) -> Option<TmId> {
    ) -> Result<(), Option<TmId>> {
    ) -> TmId {
    ) {
    /// a digest of the spine that a `let`'s value is: what begins with it is written from the variable, `p.n` for `(f x).n`
    /// A name goes before a projection, and an outer `let` before an inner one.
    /// A spine written from the variable of a `let` whose value it begins with, the longest that keeps its name. `how`: for the whole, and for its parts.
    /// Drops the `let`s at this level and above.
    /// for a line or a field, in which a `let` that computes to more than [`LONG_VALUE`] words keeps its name
    /// If `v` is the value of a `let` that may be shown, or a field of it: the variable with the fields that lead to `v`, or else what `v` computes to, if that has been read to decide.
    /// if computing takes more than [`STATEMENT_STEPS`], or if the result is long. `Err`: the computed form, if one was read and the caller `takes` it.
    /// Lists the entry `v` of the `let` at `level` as far as it has been computed; with `computes`, up to its head form. With `parts`, the fields of its record and what begins with its
    /// of a value that can stand at several types, that of its variable
    /// One digest for each beginning of a spine. Values with one digest are taken for one.
    /// Only [`Stands::Inside`], since elsewhere the type tells how a proof begins.
    /// The `let`s at these levels, each brought to a head form, with their parts.
    /// The answer is known, or `v` is one of the call's own arguments.
    /// the cells that are named under no binder of the form, if at all
    /// value are written from the variable too; with `data`, the constructor that it comes to.
    /// What `by` writes for the variable `x`; `at`: where it stands, if it stands alone.
    /// What is listed for `v`, or for what the cell `v` has come to.
    /// What is written for a mention, given the variable's level, the number of variables around the mention, and whether its place asks for the variable's own type. That is not found
    /// where the place tells no type, or the variable is applied, projected from or matched on.
    /// Whether a part of a `let` is shown by its name; `read` reads its value. Yes where the value would be read as written. Where it would be computed: yes if nothing computes in it,
    /// Whether the name is shown. `None` while that value is read.
    /// whether two types are one, each a graph over the given number of variables
    at_the_root: Map<Val, bool>,
    by_level: Vec<Vec<Listed>>,
    ByPlaces(&'a ByPlaces<'a>),
    fields_met: Vec<usize>,
    fn add(&mut self, key: Listed, part: PartOfALet) {
    fn all(lets: &'a Lets) -> Self {
    fn digests(&self, s: &Spine) -> Vec<u64> {
    fn keeps_its_name(
    fn list(&mut self, v: Val, part: PartOfALet) {
    fn listed<'l>(&self, lets: LetsHere<'l>, v: Val) -> Option<&'l PartOfALet> {
    fn path_from(&self, q: Q, (x, fields): &PartOfALet) -> TmId {
    fn under(&self, key: Listed) -> Option<&'a PartOfALet> {
    in_a_list: bool,
    lets: &'a Lets,
    listed: Map<Listed, Vec<PartOfALet>>,
    named: RefCell<Map<PartOfALet, Option<bool>>>,
    OfLets(LetsHere<'a>),
    pub(crate) alike: &'a dyn Fn([TmId; 2], u32) -> bool,
    pub(crate) fit: &'a dyn Fn(u32) -> bool,
    pub(crate) fn is_empty(&self) -> bool {
    pub(crate) fn leave_from(&mut self, level: u32) {
    pub(crate) fn lets_at(&mut self, env: Scope, levels: &[u32]) -> Option<Lets> {
    pub(crate) fn list_a_let(
    pub(crate) fn new(lets: &'a Lets, in_a_list: bool) -> Self {
    pub(crate) lets: &'a Lets,
    pub(crate) levels: std::ops::Range<u32>,
    pub(crate) written: &'a dyn Fn(u32, u32, bool) -> TmId,
    pub(super) fn a_let(&mut self, q: Q, at: &At<'_>, v: Val, &how: &How<'_>) -> Option<TmId> {
    pub(super) fn begun_by_a_let(
    pub(super) fn list_at(&mut self, v: Val, ty: Option<Val>, part: PartOfALet) {
    pub(super) fn tells_nothing(&mut self, v: Val, asked: &Asked<'_>) -> bool {
    pub(super) fn variable_of_a_let(
    pub(super) fn written_by_its_caller(
    Spine(u64),
    spines: usize,
    types: Map<Val, Val>,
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The `let`s of a context that a reading writes by their variables.
/// A mention of a `let` is the cell that it put into the environment, or what that came to. A value that is listed stands only where the variable could, at its type.
/// About a line.
/// The `let`s that one reading names: those of whose levels `fit` says yes.
/// The level of a `let`, and the fields that lead to a part of its value.
/// The variables whose mentions a reading leaves to its caller.
/// The written `let`s that a computed form may show by name.
/// What a reading knows of its context's variables beyond their levels.
const FIELDS_DEEP: usize = 3;
const LONG_VALUE: usize = 32;
const MOST_PARTS: usize = 4096;
enum Listed {
impl Lets {
impl<'a> LetsHere<'a> {
impl<'a> LetsShown<'a> {
impl<'r, 'h> Reader<'r, 'h> {
pub(crate) enum Variables<'a> {
pub(crate) struct ByPlaces<'a> {
pub(crate) struct Lets {
pub(crate) struct LetsHere<'a> {
pub(crate) struct LetsShown<'a> {
type PartOfALet = (u32, Vec<Name>);
type Reads<'a, 'r, 'h> = dyn Fn(&mut Reader<'r, 'h>, Q, How<'_>) -> TmId + 'a;
use antt_terms::syntax::{Ix, Name, Tm, TmId};
use antt_text::readback::Stands;
use antt_values::{Kind, Scope, Tag, Val, View};
use crate::hash::Map;
use std::cell::RefCell;
use super::calls::Asked;
use super::read::{At, Frame, How, Q, Reader, Spine, Unfolding};
use super::simplified::{STATEMENT_STEPS, words};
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
