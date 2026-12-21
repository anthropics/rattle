// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record declarations (`docs/kernel/signatures.md`, "record declarations as negative
//! signatures"): the negative counterpart of a data declaration. A declared record is
//! **nominal** — its type former `R{ᾱ} ps` has its own identity and is equal only to itself at
//! convertible parameters; two declarations with the same fields are different types — and
//! **non-recursive by rule** ("`data` should be recursive, `record` should not be"): every field type
//! is an ambient type over the parameters and the earlier fields, checked before the record's
//! name exists, so a field cannot mention the record.
//!
//! What is derived is small: the formation type `(ps : Γ_P) → Type ℓ` and the field
//! telescope over `Γ_P`. Introduction is the core's record literal `record {f₁ = t₁; …}` checked
//! against `R ps`, elimination the core's projection `t.f`, both through the same telescope
//! machinery the structural record former of `core.md` uses — so β, η and the Kan
//! operations are that former's.

use crate::data::{Typing, Walk, sig_err, within};
use crate::error::Error;
use crate::level::Level;
use crate::published::View;
use crate::store::FixedState;
use crate::syntax::{Fields, Name, RecordId, Terms, Tm, TmId};
use crate::value::Store;
use std::collections::HashSet;
use std::sync::Arc;

/// A record declaration as handed to [`crate::Globals::add_record`].
#[derive(Clone, Debug)]
pub struct RecordSig {
    pub name: String,
    pub level_names: Vec<String>,
    /// The universe `Type ℓ` the record lives in; every field type must fit in it.
    pub level: Level,
    /// `Γ_P`: each type scoped in the previous parameters.
    pub params: Vec<(String, TmId)>,
    /// The fields, possibly none: each type scoped in `Γ_P` + the earlier fields.
    pub fields: Vec<(String, TmId)>,
}

/// An installed record declaration.
#[derive(Debug)]
pub struct RecordDecl {
    pub id: RecordId,
    pub name: Arc<str>,
    pub level_names: Arc<[Arc<str>]>,
    pub level_params: u32,
    pub level: Level,
    /// `Γ_P` as a field list.
    pub params: Fields,
    /// The field telescope, each type scoped in `Γ_P` + earlier fields.
    pub fields: Fields,
    /// The fields' names in rising order, each with its place.
    places: Box<[(Name, u32)]>,
    /// `(ps : Γ_P) → Type ℓ`, closed.
    pub formation_ty: TmId,
    pub block: crate::syntax::Block,
    pub trace: crate::trace::Trace,
    /// Every other item the declaration's terms mention (set at installation, like `trace`).
    pub mentions: Vec<crate::globals::ItemRef>,
    /// Whether this session's kernel checked it, or took it on trust (`crate::trust`): set when
    /// the declaration is admitted (`Checked` from derivation until then).
    pub admission: crate::trust::Admission,
    /// [`crate::Globals::set_home`]
    pub home: u32,
}

impl RecordDecl {
    pub fn nparams(&self) -> usize {
        self.params.len()
    }

    /// The place of the first field that is called `f`.
    pub fn place_of(&self, f: Name) -> Option<usize> {
        let at = self.places.partition_point(|it| it.0 < f);
        (self.places.get(at)).and_then(|it| (it.0 == f).then_some(it.1 as usize))
    }
}

/// What a record declaration states.
pub(crate) struct Stated<'a> {
    pub(crate) name: &'a str,
    pub(crate) levels: &'a [Arc<str>],
    pub(crate) level: &'a Level,
    pub(crate) params: Vec<(Name, TmId)>,
    pub(crate) fields: Vec<(Name, TmId)>,
}

/// The shape and the scope of a declaration, with nothing typed.
pub(crate) fn in_shape<'v>(
    view: View<'_>,
    st: &mut Store<'v>,
    decl: &RecordDecl,
) -> Result<(), Error> {
    let all = |run: Fields| Vec::from_iter((0..run.len()).map(|k| view.terms.field(run, k)));
    let stated = Stated {
        name: &decl.name,
        levels: &decl.level_names,
        level: &decl.level,
        params: all(decl.params),
        fields: all(decl.fields),
    };
    stated_ok(view, st, &stated, &mut ())
