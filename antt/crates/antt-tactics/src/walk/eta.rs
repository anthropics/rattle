





                .as_ref()
                .is_none_or(|it| it.iter().any(|it| it.is_empty()));
                continue;
                continue;
                false => None,
                let field = tc.mk(Node::Proj(whole, label));
                new.map_or(field, |it| around(tc, p.cx, it.0, field))
                None => (self.fields(tc, &here, field, further.as_deref())?).map(|t| (t, true)),
                rests.map(|it| Vec::from_iter(it.into_iter().filter(|it| !it.is_empty())));
                Some(t) => Some((t, false)),
                true => self.asks(tc, &here, field, Is::Field)?,
                Vec::from_iter(all.iter().filter_map(|it| it.strip_prefix(&[label])))
            _ => {
            all.push(None);
            all[k] = match new {
            if S::passes_a_front_by(self, tc, p.cx, field) {
            if self.stop || rests.as_ref().is_some_and(Vec::is_empty) {
            let ends_here = rests
            let field = tc.m.proj(v, label);
            let further =
            let here = p.part(usize::MAX - 1 - k, field, of);
            let new = match ends_here {
            let of = Ty::Of(tc.m.field_type(ty, v, k));
            let on = |all: &[&'n [Name]]| {
            let rests = paths.map(on);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return self.fields(tc, p, v, None);
            return self.fields(tc, p, v, None);
            self.trail.pop();
            self.trail.push(Step::Field("projection", label));
            Some((t, false)) => t,
            tc.spend(1);
            }
            }
            }
            };
            };
            };
        &mut self,
        for (k, &label) in tc.m.terms.labels(labels).iter().enumerate() {
        if !is_a_record(tc, ty) || paths.is_some_and(|it| it.is_empty()) {
        if all.iter().all(Option::is_none) {
        if fields.is_empty() || !is_a_record(tc, ty) {
        if p.role == Role::Waited || !matches!(p.ty, Ty::Of(_)) {
        if tc.m.kind(form.head) == Kind::Blank {
        let (labels, mut all) = (tc.m.labels(ty), Vec::new());
        let (terms, whole) = (tc.m.terms, tc.m.out().var(p.cx.depth));
        let all = Vec::from_iter(terms.labels(labels).iter().zip(all).map(one));
        let Ends::Fields { fields, frames } = &*ends else {
        let fits = |n: &usize| frames.is_none_or(|all| all as usize == n + form.frames.len());
        let form = tc.m.force(v);
        let one = |(&label, new): (_, Option<(Tm, bool)>)| match new {
        let paths = Vec::from_iter((1..=fields.len()).filter(fits).map(tail));
        let Some(ends) = S::ends(self, tc) else {
        let Some(form) = tc.spine(form) else {
        let tail = |n: usize| &fields[fields.len() - n..];
        let ty = Self::former(tc, p);
        let ty = Self::former(tc, p);
        Ok(Some(tc.mk(Node::Rec(labels, &all))))
        p: &Place,
        paths: Option<&[&'n [Name]]>,
        self.fields(tc, p, v, Some(&paths))
        tc.m.meter.probe();
        tc.m.meter.probe();
        tc: &mut Tc,
        v: Val,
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
    #[inline(never)]
    ) -> Res<Option<Tm>> {
    /// A field is tested, and entered only as a record. `paths`: the ways through fields at whose ends to test; none: at each field.
    /// context, for which [`around`] puts what the neutral has become.
    /// Of a neutral at a record type, if a field has changed: the record. Its other fields project from a variable just outside the
    fn fields<'n>(
    let mark = tc.m.out().var(cx.depth);
    matches!(tc.m.kind_of(ty), Some(Kind::RecTy | Kind::Record))
    pub(super) fn by_eta(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
    tc.m.rewrite(record, &mut |_, t, _| (t == mark).then_some(whole))
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The fields of a stuck record, which η shows.
/// The record that `by_eta` gave, now that the neutral has become `whole`.
fn is_a_record(tc: &Tc, ty: Val) -> bool {
impl<S: Seeker> Walk<'_, S> {
pub(super) fn around(tc: &mut Tc, cx: Cx, record: Tm, whole: Tm) -> Tm {
use antt_values::{Cx, Kind, Name, Node, Tm, Val};
use crate::matcher::Ends;
use crate::{Res, Tc};
use super::told::Step;
use super::Ty;
use super::visit::{Is, Place, Role, Seeker, Walk};
}
}
}
