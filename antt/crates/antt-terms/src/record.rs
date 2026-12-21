










                "record `{}`: field `{}` appears twice",
                "record `{}`: field `{}` has the name of a parameter",
                "record `{}`: field `{}` lives in `Type {l}`, which does not fit in the record's `Type {most}`",
                sig.name,
                sig.name,
                sig.name,
                ts.name_str(f)
                ts.name_str(f)
                ts.name_str(f)
            "record `{}`: parameter `{}` appears twice",
            )
            )));
            )));
            .collect(),
            .iter()
            .level_names
            .map(|s| Arc::from(s.as_str()))
            format!(
            return Err(sig_err(format!(
            return Err(sig_err(format!(
            sig.name,
            ts.name_str(x)
        (self.places.get(at)).and_then(|it| (it.0 == f).then_some(it.1 as usize))
        )));
        .collect();
        .map(|k| ts.field(d.params, k).1)
        .map_err(|e| within("the record's universe", e))?;
        // a field named like a parameter would make the declaration's printed form (and its
        // later field types) ambiguous; names are cheap, so the kernel asks for distinct ones
        admission: crate::trust::Admission::Checked,
        block,
        cx = w.bind_stated(&cx, (f, a), &here, Some((sig.level, &too_large)))?;
        cx = w.bind_stated(&cx, (x, a), &here, None)?;
        fields: all(decl.fields),
        fields: ts.fields(&fields),
        formation_ty,
        home: 0,
        id,
        if !earlier.insert(f) {
        if params.contains(&f) {
        let at = self.places.partition_point(|it| it.0 < f);
        let here = |e| within(&format!("field `{}`", ts.name_str(f)), e);
        let here = |e| within(&format!("parameter `{}`", ts.name_str(x)), e);
        let too_large = |l, most| {
        level: &decl.level,
        level: sig.level.clone(),
        level_names: sig
        level_params: sig.level_names.len() as u32,
        levels: &decl.level_names,
        mentions: Vec::new(),
        name: &decl.name,
        name: sig.name.as_str().into(),
        params: all(decl.params),
        params: ts.fields(&params),
        places,
        return Err(sig_err(format!(
        self.params.len()
        trace: crate::trace::Trace::default(),
        }
        }
        };
    // the roots are the parameter types, the field types and the formation type
    /// [`crate::Globals::set_home`]
    /// `(ps : Γ_P) → Type ℓ`, closed.
    /// `Γ_P` as a field list.
    /// `Γ_P`: each type scoped in the previous parameters.
    /// Every other item the declaration's terms mention (set at installation, like `trace`).
    /// the declaration is admitted (`Checked` from derivation until then).
    /// The field telescope, each type scoped in `Γ_P` + earlier fields.
    /// The fields' names in rising order, each with its place.
    /// The fields, possibly none: each type scoped in `Γ_P` + the earlier fields.
    /// The place of the first field that is called `f`.
    /// The universe `Type ℓ` the record lives in; every field type must fit in it.
    /// Whether this session's kernel checked it, or took it on trust (`crate::trust`): set when
    decl: &RecordDecl,
    for &(f, a) in &sig.fields {
    for &(x, a) in &sig.params {
    if let Some(&(x, _)) = sig.params.iter().find(|it| !params.insert(it.0)) {
    let all = |run: Fields| Vec::from_iter((0..run.len()).map(|k| view.terms.field(run, k)));
    let block = ts.close_block(&roots);
    let fields: Vec<(Name, TmId)> = sig.fields.iter().map(|(f, a)| (ts.name(f), *a)).collect();
    let formation_ty = crate::data::pis(ts, &params, ts.add(Tm::Type(lvl)));
    let lvl = ts.level(sig.level.clone());
    let mut cx = w.empty();
    let mut earlier = HashSet::with_hasher(FixedState::default());
    let mut params = HashSet::with_hasher(FixedState::default());
    let mut places = Box::from_iter(fields.iter().map(|it| it.0).zip(0..));
    let mut roots: Vec<TmId> = (0..d.params.len())
    let mut roots: Vec<TmId> = params.iter().map(|p| p.1).collect();
    let params: Vec<(Name, TmId)> = sig.params.iter().map(|(x, a)| (ts.name(x), *a)).collect();
    let stated = Stated {
    let ts = view.terms;
    let w = &mut Walk::new(&view, st, sig.levels, typing);
    Ok(())
    places.sort();
    places: Box<[(Name, u32)]>,
    pub admission: crate::trust::Admission,
    pub block: crate::syntax::Block,
    pub fields: Fields,
    pub fields: Vec<(String, TmId)>,
    pub fn nparams(&self) -> usize {
    pub fn place_of(&self, f: Name) -> Option<usize> {
    pub formation_ty: TmId,
    pub home: u32,
    pub id: RecordId,
    pub level: Level,
    pub level: Level,
    pub level_names: Arc<[Arc<str>]>,
    pub level_names: Vec<String>,
    pub level_params: u32,
    pub mentions: Vec<crate::globals::ItemRef>,
    pub name: Arc<str>,
    pub name: String,
    pub params: Fields,
    pub params: Vec<(String, TmId)>,
    pub trace: crate::trace::Trace,
    pub(crate) fields: Vec<(Name, TmId)>,
    pub(crate) level: &'a Level,
    pub(crate) levels: &'a [Arc<str>],
    pub(crate) name: &'a str,
    pub(crate) params: Vec<(Name, TmId)>,
    RecordDecl {
    roots
    roots.extend((0..d.fields.len()).map(|k| ts.field(d.fields, k).1));
    roots.extend(fields.iter().map(|f| f.1));
    roots.push(d.formation_ty);
    roots.push(formation_ty);
    sig: &Stated<'_>,
    st: &mut Store<'v>,
    st: &mut Store<'v>,
    stated_ok(view, st, &stated, &mut ())
    typing: &mut T,
    view: View<'_>,
    view: View<'_>,
    w.level_ok(sig.level)
    }
    }
    }
    }
    }
    }
    };
#[derive(Clone, Debug)]
#[derive(Debug)]
) -> Result<(), Error> {
) -> Result<(), Error> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! **nominal** — its type former `R{ᾱ} ps` has its own identity and is equal only to itself at
//! **non-recursive by rule** ("`data` should be recursive, `record` should not be"): every field type
//! against `R ps`, elimination the core's projection `t.f`, both through the same telescope
//! convertible parameters; two declarations with the same fields are different types — and
//! is an ambient type over the parameters and the earlier fields, checked before the record's
//! machinery the structural record former of `core.md` uses — so β, η and the Kan
//! name exists, so a field cannot mention the record.
//! operations are that former's.
//! Record declarations (`docs/kernel/signatures.md`, "record declarations as negative
//! signatures"): the negative counterpart of a data declaration. A declared record is
//! telescope over `Γ_P`. Introduction is the core's record literal `record {f₁ = t₁; …}` checked
//! What is derived is small: the formation type `(ps : Γ_P) → Type ℓ` and the field
/// A record declaration as handed to [`crate::Globals::add_record`].
/// An installed record declaration.
/// its mentions are read from.
/// The derived declaration (terms only; nothing evaluated), its block closed.
/// The parameter telescope; the fields (possibly none — a zero-field record is a unit type with η), names pairwise distinct; each field
/// The shape and the scope of a declaration, with nothing typed.
/// The terms that a declaration states: its parameter types, field types and formation type — what
/// type a type over `Γ_P` + earlier fields whose universe fits the record's.
/// What a record declaration states.
impl RecordDecl {
pub struct RecordDecl {
pub struct RecordSig {
pub(crate) fn decl_roots(ts: &Terms, d: &RecordDecl) -> Vec<TmId> {
pub(crate) fn derive(ts: &Terms, id: RecordId, sig: &RecordSig) -> RecordDecl {
pub(crate) fn in_shape<'v>(
pub(crate) fn stated_ok<'v, T: Typing>(
pub(crate) struct Stated<'a> {
use crate::data::{Typing, Walk, sig_err, within};
use crate::error::Error;
use crate::level::Level;
use crate::published::View;
use crate::store::FixedState;
use crate::syntax::{Fields, Name, RecordId, Terms, Tm, TmId};
use crate::value::Store;
use std::collections::HashSet;
use std::sync::Arc;
}
}
}
}
}
}
}
}
