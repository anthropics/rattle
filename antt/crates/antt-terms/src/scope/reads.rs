










                _ => None,
                crate::globals::DefBody::Symbol(bound) => Some(bound),
                unreachable!("the shape rule (`globals::seal_ok`)")
            (iface.ty, iface.seal) = (a, Some((def.ty, psi, u)));
            .record(ItemRef::Record(r), ReadKind::Interface);
            bound: match def.body {
            let Tm::SubTy(a, psi, u) = self.terms().get(def.ty) else {
            level_params: def.level_params,
            name: &def.name,
            seal: None,
            ty: def.ty,
            },
            };
        &self,
        &self,
        decl
        decl
        decl
        if def.body == crate::globals::DefBody::Sealed {
        iface
        let decl = self.data_iface(st, x);
        let decl = self.items().data(x).expect("an existing data declaration");
        let decl = self.items().record(r).expect("an existing record");
        let def = self.items().def(d).expect("an existing definition");
        let mut iface = Iface {
        r: crate::syntax::RecordId,
        self.items().data(x).is_some()
        self.items().def(d).is_some()
        self.items().record(r).is_some()
        st.task_mut()
        st.task_mut().record(ItemRef::Data(x), ReadKind::Answer);
        st.task_mut().record(ItemRef::Data(x), ReadKind::Interface);
        st.task_mut().record(ItemRef::Def(d), ReadKind::Interface);
        st: &mut Store<'v>,
        st: &mut Store<'v>,
        x: crate::syntax::DataId,
        }
        };
    ) -> &'g DataDecl {
    ) -> &'g RecordDecl {
    // ---- existence: which ids a candidate may mention. Those below the task's bound (for a
    // abandoned or withdrawn holds none. Every existence test goes through these. ----
    // front-door check the published tables' lengths, for an item of a load "below this item's own
    // id": `docs/parallelism.md`, stage two) that hold an item: an id whose item was refused,
    /// [`Ev::data_iface`] of the declaration `x` of an extension's sort, recording as well that the task met
    /// `f : A [ψ ↦ u]` stands for `out_s f`, and this is `A`.
    /// Data declaration `x` (its derived content is all interface), recording the read.
    /// Definition `d`'s interface (name, level arity, type) — and nothing else of it — recording
    /// Likewise for data declarations.
    /// Likewise for record declarations.
    /// Of a proposition symbol alone: its bound.
    /// Of a sealed constant alone: its declared type `A [ψ ↦ u]`, then `ψ` and `u`.
    /// one of its literals.
    /// Record declaration `r`, recording the read.
    /// the read.
    /// The type of a REFERENCE to it: the declared type. But a reference to a sealed constant
    /// Whether a candidate may refer to definition `d`.
    pub(crate) bound: Option<TmId>,
    pub(crate) fn data_iface(&self, st: &mut Store<'v>, x: crate::syntax::DataId) -> &'g DataDecl {
    pub(crate) fn def_iface(&self, st: &mut Store<'v>, d: crate::syntax::DefId) -> Iface<'g> {
    pub(crate) fn has_data(&self, x: crate::syntax::DataId) -> bool {
    pub(crate) fn has_def(&self, d: crate::syntax::DefId) -> bool {
    pub(crate) fn has_record(&self, r: crate::syntax::RecordId) -> bool {
    pub(crate) fn literal_iface(
    pub(crate) fn record_iface(
    pub(crate) level_params: u32,
    pub(crate) name: &'g std::sync::Arc<str>,
    pub(crate) seal: Option<(TmId, TmId, TmId)>,
    pub(crate) ty: TmId,
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a task reads of other items: it goes through these, so the task's trace is complete (`trace.rs`).
/// A definition's interface, as a walk may see it (`Ev::def_iface`).
impl<'g, 'v> Ev<'g, 'v> {
pub(crate) struct Iface<'g> {
use crate::data::DataDecl;
use crate::eval::Ev;
use crate::globals::ItemRef;
use crate::record::RecordDecl;
use crate::syntax::{Tm, TmId};
use crate::trace::ReadKind;
use crate::value::Store;
}
}
