// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The fields of a stuck record, which η shows.

use super::Ty;
use super::told::Step;
use super::visit::{Is, Place, Role, Seeker, Walk};
use crate::matcher::Ends;
use crate::{Res, Tc};
use antt_values::{Cx, Kind, Name, Node, Tm, Val};

impl<S: Seeker> Walk<'_, S> {
    /// Of a neutral at a record type, if a field has changed: the record. Its other fields project from a variable just outside the
    /// context, for which [`around`] puts what the neutral has become.
    #[inline(never)]
    pub(super) fn by_eta(&mut self, tc: &mut Tc, p: &Place, v: Val) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        if p.role == Role::Waited || !matches!(p.ty, Ty::Of(_)) {
            return Ok(None);
        }
        let Some(ends) = S::ends(self, tc) else {
            return Ok(None);
        };
        let Ends::Fields { fields, frames } = &*ends else {
            return self.fields(tc, p, v, None);
        };
        let ty = Self::former(tc, p);
        if fields.is_empty() || !is_a_record(tc, ty) {
            return Ok(None);
        }
        let form = tc.m.force(v);
        let Some(form) = tc.spine(form) else {
            return Ok(None);
        };
        if tc.m.kind(form.head) == Kind::Blank {
            return self.fields(tc, p, v, None);
        }
        let tail = |n: usize| &fields[fields.len() - n..];
        let fits = |n: &usize| frames.is_none_or(|all| all as usize == n + form.frames.len());
        let paths = Vec::from_iter((1..=fields.len()).filter(fits).map(tail));
        self.fields(tc, p, v, Some(&paths))
    }

    /// A field is tested, and entered only as a record. `paths`: the ways through fields at whose ends to test; none: at each field.
    fn fields<'n>(
        &mut self,
        tc: &mut Tc,
        p: &Place,
        v: Val,
        paths: Option<&[&'n [Name]]>,
    ) -> Res<Option<Tm>> {
        tc.m.meter.probe();
        let ty = Self::former(tc, p);
        if !is_a_record(tc, ty) || paths.is_some_and(|it| it.is_empty()) {
            return Ok(None);
        }
        let (labels, mut all) = (tc.m.labels(ty), Vec::new());
