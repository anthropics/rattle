// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words for a no of the kernel's rules, which gives its kind alone: the rules are run on values, and tell the place and what they compared there.

use super::read::{Q, Reader, Unfolding};
use crate::hash::{Map, Set};
use antt_terms::error::Part;
use antt_terms::globals::Statement;
use antt_terms::syntax::{Name, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind as K};
use antt_values::limit::No;
use antt_values::{self as new, Lenv, Val, View};
use std::sync::Arc;

/// The steps in which a value that is shown is read.
const TO_READ: u64 = 200_000;

/// As the door calls it.
pub(crate) const A_JUDGMENT: &str = "a judgment";

/// What a door was asked of closed terms.
#[derive(Clone, Copy)]
pub(crate) enum Asked<'a> {
    /// name, type and body
    Def(&'a str, TmId, Option<TmId>),
    Judge(Statement),
    Declared(super::declared::Declared<'a>, antt_terms::store::Limits),
}

/// The kinds that the typing rules give. The others come of the form of a text, which the rules take for granted.
fn of_the_rules(name: &str) -> Option<K> {
    use K::*;
    let all = [
        AnnotationMismatch,
        BoundaryMismatch,
        CannotInfer,
        CofibrationNotEntailed,
        ExpectedCofibration,
        ExpectedComposite,
        ExpectedDataType,
        ExpectedDimension,
        ExpectedFunction,
        ExpectedPath,
        ExpectedRecord,
        ExpectedType,
        ExpectedVType,
        ExtBoundaryScope,
        FieldMismatch,
        IndexMismatch,
        InvalidRecordType,
        LevelTooLarge,
        NotKan,
        TypeMismatch,
        UnknownField,
    ];
    all.into_iter().find(|it| format!("{it:?}") == name)
}

/// Whether the rules may be asked about what the kernel has refused so.
pub(crate) fn may_tell(kind: K) -> bool {
    of_the_rules(&format!("{kind:?}")).is_some()
}

/// The names that `t` binds over its part `k`.
fn bound_over(ts: &Terms, t: TmId, k: usize) -> Vec<Name> {
    match ts.get(t) {
        Tm::RecTy(fields) => Vec::from_iter((0..k).map(|j| ts.field(fields, j).0)),
        Tm::Pi(x, ..) => Vec::from_iter((k == 1).then_some(x)),
        Tm::Let(x, ..) => Vec::from_iter((k == 2).then_some(x)),
        Tm::Lam(x, _) => vec![x],
        _ => Vec::from_iter(ts.shape(t).and_then(|it| it.1[k].binder)),
    }
}

/// Whether part `k` of the form is a dimension or a face, which no rule checks.
fn of_the_cube(form: Tm, k: usize) -> bool {
    match form {
        Tm::Coe(..) | Tm::FCoe(..) | Tm::TCoe(_) => k < 2,
        Tm::HCom(_) | Tm::Cap(_) => k < 2 || k >= 4 && k.is_multiple_of(2),
        Tm::Box(_) => k < 2 || k >= 4 && k % 3 == 1,
        Tm::V(..) | Tm::VIn(_) | Tm::VProj(_) | Tm::LamP(..) => k == 0,
        Tm::Sys(_) => k.is_multiple_of(2),
        Tm::SubTy(..) => k == 1,
        Tm::ExtApp(_) => k > 0,
        _ => false,
    }
}

/// The first part of `t` that stands under a binder, with the names.
fn first_bound(ts: &Terms, t: TmId) -> Option<Placed> {
    let all = ts.children_under(t);
    let k = all.iter().position(|it| it.1 > 0)?;
    Some((all[k].0, bound_over(ts, t, k)))
}

/// A text with the names of the variables over it.
type Placed = (TmId, Vec<Name>);

/// What is said, as it is put together.
struct Saying<'x, 'a, 'h> {
    r: &'x mut Reader<'a, 'h>,
    levels: &'x [Arc<str>],
    /// of the variables over the refused text, and then of those under which two values were compared
    names: Vec<Name>,
    depth: usize,
    said: Vec<Part>,
}

impl Saying<'_, '_, '_> {
    fn words(&mut self, it: impl Into<String>) -> &mut Self {
        self.said.push(Part::Words(it.into()));
        self
    }

    /// A text that stands where the refused one does.
    fn text(&mut self, t: TmId) -> &mut Self {
        let names = self.names[..self.depth].to_vec();
        (self.said).push(self.r.g.shown(t, names, self.levels.to_vec()));
        self
    }

    fn value(&mut self, v: Val) -> &mut Self {
        let it = self.r.part_for(&self.names, self.levels, v);
        self.said.push(it);
        self
    }

    /// The first part of `t` that stands under a binder, where texts are shown from now on.
    fn goes_under(&mut self, t: TmId) -> TmId {
        let (part, names) = first_bound(self.r.ts, t).expect("it binds");
        self.names.truncate(self.depth);
        self.names.extend(names);
        self.depth = self.names.len();
        part
    }

    /// None: a pretype.
    fn sort(&mut self, level: Option<new::Level>) -> &mut Self {
        match level.map(|it| self.r.m.universe_at(it)) {
            Some(it) => self.words("a type in `").value(it).words("`"),
            None => self.words("a pretype"),
        }
    }

    fn about(&mut self, before: &str, t: TmId, after: &str) -> &mut Self {
        self.words(before).text(t).words(after)
    }

    fn wrong_head(&mut self, t: TmId, doing: &str, what: &str, ty: Val) -> &mut Self {
        let ty = self.r.m.former(ty);
        let doing = format!("` {doing} the non-{what} type `");
        self.about("`", t, &doing).value(ty).words("`")
    }

    fn versus(&mut self, t: TmId, [a, b]: [Val; 2]) -> &mut Self {
        self.words(": `").value(a).words("` versus `").value(b);
        self.about("` (at `", t, "`)")
    }
}

impl Reader<'_, '_> {
    /// A value under variables of these names, for a refusal to show.
    pub(super) fn part_for(&mut self, names: &[Name], levels: &[Arc<str>], v: Val) -> Part {
        let q = Q::new(names.len() as u32).until(self.steps() + TO_READ);
        let t = self.quote_as_a_graph(q, v, Unfolding::Nothing.into());
        if self.steps() > q.until {
            return Part::Words(format!(
                "(not shown: writing it out takes more than {TO_READ} steps. A definition is written by its name, so making a shared part a definition may make it small enough)"
            ));
        }
        self.g.shown(t, names.to_vec(), levels.to_vec())
    }

    /// What is to be said of what was `asked`, which the kernel has refused as `kind`. If the rules take it, one of the two is at fault.
    pub(crate) fn refusal_of(
        &mut self,
        kind: K,
        levels: &[Arc<str>],
        asked: Asked<'_>,
    ) -> Option<Error> {
        let declared = matches!(asked, Asked::Declared(..));
        let ours = may_tell(kind) || declared && kind == K::InvalidSignature;
        match (ours || declared).then(|| self.takes(levels, asked))? {
            Ok(()) => ours.then(|| {
                let said = format!("this is a bug in antt: the kernel refuses this ({kind:?}), but the elaborator's checker accepts it; please report it with the file");
                Error::new(K::Internal, said)
            }),
            Err(found) => found.filter(|it| declared || it.kind == kind),
        }
    }

    /// Whether the rules take it. If not: why, if that can be said.
    fn takes(&mut self, levels: &[Arc<str>], asked: Asked<'_>) -> Result<(), Option<Error>> {
        let all = match asked {
            Asked::Declared(it, limits) => return self.fault_of(limits, it),
            Asked::Def(name, ty, body) => [(name, ty, body), ("", ty, None)],
            Asked::Judge(Statement::Holds { ty, tm }) => {
                [(A_JUDGMENT, ty, Some(tm)), ("", ty, None)]
            }
            Asked::Judge(Statement::Equal { ty, a, b }) => {
                [(A_JUDGMENT, ty, Some(a)), (A_JUDGMENT, ty, Some(b))]
            }
            Asked::Judge(Statement::EqualTypes { a, b }) => {
                [(A_JUDGMENT, a, None), (A_JUDGMENT, b, None)]
            }
        };
        let empty = (new::Cx::empty(Lenv::NONE), &[][..], levels);
        let first = all.into_iter().find_map(|(name, ty, body)| {
            let Err(no) = self.denied(empty, ty, None) else {
                let (body, ty) = (body?, self.eval(empty.0.env, ty));
                return Some(("body", name, self.denied(empty, body, Some(ty)).err()?));
            };
            Some(("type", name, no))
        });
        let Some((part, name, no)) = first else {
            return Ok(());
        };
        let (no, lead) = (no.ok_or(None)?, format!("in the {part} of `{name}`: "));
        let lead = Part::Words(lead);
        let said = Vec::from_iter([lead].into_iter().chain(no.parts().iter().cloned()));
        let at = no.term;
        Err(Some(no.worded(said, at)))
    }

    /// Whether the rules take `t`, which holds no metavariable, at `ty`, or else as a type or pretype, in a context whose variables and levels have these names.
    /// If not: why, if that can be said.
    pub(crate) fn denied(
        &mut self,
        (cx, names, levels): (new::Cx, &[Name], &[Arc<str>]),
        t: TmId,
        ty: Option<Val>,
    ) -> Result<(), Option<Error>> {
        let its = super::taken(self.g, self.m, &[t])[0];
        let held = match ty {
            Some(ty) => self.m.check_in(cx, its, ty),
            None => match self.m.sort_in(cx, its) {
                Ok(new::Sort::Binder) => {
                    self.m.refused = (its, cx.depth, [Val::STAR, Val::NONE]);
                    Err(No("ExpectedType"))
                }
                other => other.map(drop),
            },
        };
        held.map_err(|no| self.refused(names, levels, t, no))
    }

    /// To be called when the rules have just said `no` of `root`, a term under variables of these `names`. `None`: the place is not found.
    pub(crate) fn refused(
        &mut self,
        names: &[Name],
        levels: &[Arc<str>],
        root: TmId,
        no: No,
    ) -> Option<Error> {
        let (kind, by, (text, depth, sides)) =
            (of_the_rules(no.0)?, self.m.refused_by(), self.m.refused);
        (text != new::Tm(0) || by.pretype.is_some()).then_some(())?;
        let index = self.m.index_that_differs();
        let (ts, mut all) = (self.ts, Vec::new());
        ts.for_each_reachable(&[root], |t, _| all.push(t));
        let ours = Map::from_iter(all.iter().copied().zip(super::taken(self.g, self.m, &all)));
        let mut way = self.m.refused_within.clone();
        let after: Map<_, _> = self.m.refused_after.iter().copied().rev().collect();
        let unlisted = by.pretype.or(way.is_empty().then_some((text, depth)));
        way.splice(..0, unlisted);
        let (mut t, mut names) = (root, names.to_vec());
        for (k, &it) in way.iter().enumerate().rev() {
            let listed = k + usize::from(unlisted.is_none());
            let after = after.get(&listed).copied().unwrap_or(0);
            match self.found_in(&ours, (t, names.len() as u32), it, after) {
                Some((part, more)) => {
                    t = part;
                    names.extend(more);
                }
                None if k == 0 => return None,
                None => {}
            }
        }
        let depth = names.len();
        // (what the rule has bound for its premise: the dimensions of a cube, or that of a tube)
        let later = |it: &(TmId, u32)| ours.get(&it.0) == Some(&by.faces[0]);
        if let (Tm::HCom(_) | Tm::Box(_) | Tm::Cap(_), true) =
            (ts.get(t), depth < by.compared.0 as usize)
            && let Some(face) = ts.children_under(t).iter().skip(4).position(later)
        {
            names.extend(bound_over(ts, t, 4 + face + 1));
        }
        let mut inner = t;
        while names.len() < by.compared.0 as usize {
            let (next, more) = first_bound(ts, inner).unwrap_or((inner, vec![ts.name("i")]));
            names.extend(more);
            inner = next;
        }
        let face = |it: new::Tm| {
            let its = ts.children_under(t).into_iter().map(|it| it.0);
            { its }.find(|part| ours.get(part) == Some(&it))
        };
        let faces = by.faces.map(face);
        let mut to = Saying {
            r: self,
            levels,
            names,
            depth,
            said: Vec::new(),
        };
        let head = |behind: u32| {
            (0..behind).fold(t, |t, _| if let Tm::App(f, _) = ts.get(t) { f } else { t })
        };
        let ([one, other], mut at) = (sides, t);
        let both = other != Val::NONE;
        match (kind, ts.get(t)) {
            _ if by.pretype.is_some() => to.about(
                "`",
                t,
                "` is a pretype, not a term: it is in no universe, so it has no type",
            ),
            (K::TypeMismatch | K::AnnotationMismatch | K::ExpectedVType, Tm::VIn(_)) if both => to
                .words("vin: the V type it carries is not the type it is checked against")
                .versus(t, sides),
            (K::TypeMismatch | K::AnnotationMismatch | K::ExpectedComposite, Tm::Box(_)) if both => {
                to.words("box: the composite type it carries is not the type it is checked against")
                    .versus(t, sides)
            }
            (K::TypeMismatch, _) if both => (to.about("`", t, "` has type `").value(one))
                .words("` but is expected to have type `")
                .value(other)
                .words("`"),
            (K::TypeMismatch, _) if one == Val::INTERVAL => {
                to.words("the argument of a [φ]-function must be *")
            }
            (K::TypeMismatch, Tm::InS(_)) => {
                to.wrong_head(t, "is an in_s checked against", "expected", one)
            }
            (K::TypeMismatch, Tm::OutS(of)) => {
                at = of;
                to.wrong_head(of, "is an out_s of something with", "expected", one)
            }
            (K::TypeMismatch, Tm::LamP(phi, _)) => to.about(
                "λ* assumes `",
                phi,
                "` but the type's hypothesis is different",
            ),
            (K::TypeMismatch, Tm::FCoe(..)) => {
                let (k, x) = (to.r.m.parameter_that_varies()? + 1, first_bound(ts, t)?.1[0]);
                let said = format!(
                    "`: an fcoe moves along the INDICES of its sort; parameter #{k} of the line varies with `{}` (that is coe's to do)",
                    &*ts.name_str(x)
                );
