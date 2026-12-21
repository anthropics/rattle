// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words for a declaration that the kernel has refused: the walk over what it states, typed on values.

use super::read::Reader;
use crate::pvec::PVec;
use antt_terms::data::{ConSig, DataSig, Typing};
use antt_terms::error::Part;
use antt_terms::globals::ItemRef;
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{DataId, Name, TmId};
use antt_terms::{Error, ErrorKind};
use antt_values::limit::No;
use antt_values::{self as new, Lenv, Val};
use std::sync::Arc;

#[derive(Clone, Copy)]
pub(crate) enum Declared<'a> {
    Data(DataId, &'a DataSig),
    Record(&'a RecordSig),
}

struct OnValues<'x, 'a, 'h> {
    r: &'x mut Reader<'a, 'h>,
    levels: Vec<Arc<str>>,
    /// the data declaration, until the machine has taken it in
    own: Option<(DataId, &'x DataSig)>,
    /// the rules said no, and the place was not found
    lost: bool,
    passed: bool,
}

type Cx = (new::Cx, PVec<Name>);

fn listed(names: &PVec<Name>) -> Vec<Name> {
    names.iter().copied().collect()
}

impl OnValues<'_, '_, '_> {
    fn lost(&mut self) -> Error {
        self.lost = true;
        Error::new(ErrorKind::Internal, "")
    }

    fn check(
        &mut self,
        (cx, names): (new::Cx, &PVec<Name>),
        t: TmId,
        ty: Val,
    ) -> Result<(), Error> {
        let its = super::taken(self.r.g, self.r.m, &[t])[0];
        (self.r.m.check_in(cx, its, ty)).map_err(|no| {
            (self.r.refused(&listed(names), &self.levels, t, no)).unwrap_or_else(|| self.lost())
        })
    }

    /// The context and the type under each clause of the face.
    fn under(&mut self, [cx, base]: [&Cx; 2], [face, sort]: [TmId; 2]) -> Vec<(new::Cx, Val)> {
        let (face, sort) = (self.r.eval(cx.0.env, face), self.r.eval(base.0.env, sort));
        let m = &mut *self.r.m;
        let all = Vec::from_iter(m.clauses(face));
        Vec::from_iter((all.into_iter()).map(|s| (m.under(cx.0, s), m.subst(sort, s))))
    }
}

impl Typing for OnValues<'_, '_, '_> {
    type Cx = Cx;

    fn empty(&mut self) -> Cx {
        (new::Cx::empty(Lenv::NONE), PVec::new())
    }

    fn sees_itself(&mut self) -> bool {
        let Some((id, sig)) = self.own.take() else {
            return true;
        };
        self.r.so_far.2.set(Some(ItemRef::Data(id)));
        let names = |c: &ConSig| [&c.name, &sig.sorts[c.sort as usize].name].map(String::clone);
        self.r.own_names = sig.cons.iter().map(names).collect();
        // (it stays in the copy, where nothing meets it again: an id is issued once)
        #[expect(clippy::disallowed_methods, reason = "it writes what it is handed")]
        let part = antt_text::door::data_part(self.r.g.showing(), id, sig);
        self.r.m.install(&part).is_ok()
    }

    fn found_nothing(&mut self) {
