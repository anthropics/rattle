// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! With debug assertions alone: what is derived from a data declaration says what its signature says.

use super::*;

/// The error for a declaration, named by its first sort, when the session's copy of `what` is not
/// what the signature states ([`check_transcription`]).
#[cold]
fn not_as_stated(sort: &str, what: &str) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!(
            "antt's own copy of the {what} differs from what the declaration of `{sort}` states: a bug in antt, not in the declaration; please report this (nothing was admitted)"
        ),
    )
}

/// What [`check_transcription`]'s comparisons read and charge.
struct Comparing<'a, 'v> {
    ts: &'a Terms,
    st: &'a mut Store<'v>,
    id: DataId,
    /// The numbers of parameters and of level parameters.
    np: usize,
    nlevels: usize,
}

impl Comparing<'_, '_> {
    /// [`is_placed`], each pair of nodes looked at a step.
    fn placed(&mut self, written: TmId, copy: TmId, levels: &[usize], depth: usize) -> bool {
        use crate::store::Tables as _;
        let (is, looked_at) = is_placed(self.ts, written, copy, Placing { levels, depth });
        self.st.step_by(looked_at);
        is
    }

    /// Whether `t`, `depth` deep, is `X_sort{ᾱ} ps ē` for the written index terms `ē`, whose context
    /// stands at `levels`.
    fn is_instance(
        &mut self,
        t: TmId,
        sort: u32,
        written: &[TmId],
        levels: &[usize],
        depth: usize,
    ) -> bool {
        let (ts, np) = (self.ts, self.np);
        let (head, args) = spine(ts, t);
        let own = |ls: LevelArgs| {
            let alpha = |a: usize| Level::param(crate::level::LevelParam(a as u32), 0);
            ls.len() == self.nlevels && (0..ls.len()).all(|a| ts.level_arg(ls, a) == alpha(a))
        };
        let at = SortRef {
            data: self.id,
            sort,
        };
        matches!(ts.get(head), Tm::DataTy(s, ls) if s == at && own(ls))
            && args.len() == np + written.len()
            && (0..np).all(|l| ts.get(args[l]) == Tm::Var(Ix((depth - 1 - l) as u32)))
            && (written.iter().zip(&args[np..])).all(|(&e, &a)| self.placed(e, a, levels, depth))
    }
}

/// The INSTALLED declaration `id` against the CHECKED signature `sig`: every term the signature
/// states — parameter types, index telescopes, field types, infinitary domains, instance and
/// target index terms, faces — is compared with the term the declaration holds in its place, and
/// the counts, stored names, sorts, field kinds and faces' equations beside them. Whether each
/// field's type mentions an earlier field ([`ConDecl::composes`]) is read again off the written type.
///
/// Why. A kernel is given the signature, while prints, hashes, the export and mentions go by what [`derive`] placed in fuller
/// contexts ([`rescope`]). A build without debug assertions trusts this of `derive`.
///
/// How. Placing a term only renumbers its free variables, so the comparison is literal
/// ([`is_placed`]), under a level map made here: a written term sees the parameters, the
/// constructor's earlier EXTERNAL fields and the binders entered (R1), its copy all the earlier
/// fields. Nothing is evaluated: a type may hold a computation that typing never ran. A failure
/// is a bug in `derive`, reported as `ErrorKind::Internal`.
pub(crate) fn check_transcription(
    view: View<'_>,
    st: &mut Store<'_>,
    id: DataId,
    sig: &DataSig,
) -> Result<(), Error> {
    use crate::store::Tables as _;
    let decl = (view.items.data(id)).expect("the view shows the declaration being checked");
    let ts = view.terms;
    let np = sig.params.len();
    let differs = |what: &dyn Fn() -> String| not_as_stated(&sig.sorts[0].name, &what());
    let level_names = decl.level_names.iter().map(|n| &**n);
    let counts = decl.level == sig.level
        && decl.level_params as usize == sig.level_names.len()
        && level_names.eq(sig.level_names.iter().map(String::as_str))
        && decl.params.len() == np
        && decl.sorts.len() == sig.sorts.len()
        && decl.cons.len() == sig.cons.len();
    if !counts {
        return Err(differs(&|| {
            "universe, level parameters or number of parameters, sorts or constructors".into()
        }));
    }
    let mut cmp = Comparing {
        ts,
        st,
        id,
        np,
        nlevels: sig.level_names.len(),
    };
    // where both sides see the same variables, level l is level l (and one handle is one term:
    // so the parameters and the faces)
    let widest = (sig.cons.iter().map(|c| c.fields.len() + c.dims.len()))
        .max()
        .unwrap_or(0);
    let same: Vec<usize> = (0..np + widest).collect();
    for (k, (x, a)) in sig.params.iter().enumerate() {
        let (name, held) = ts.field(decl.params, k);
        if name != ts.name(x) || !(*a == held || cmp.placed(*a, held, &same[..k], k)) {
            return Err(differs(&|| format!("parameter `{x}`")));
        }
    }
    // each formation type is (ps : Γ_P) → (δ : Δ) → Type ℓ
    for (si, (s, w)) in decl.sorts.iter().zip(&sig.sorts).enumerate() {
        let cons_of =
            (0..sig.cons.len() as u32).filter(|&c| sig.cons[c as usize].sort as usize == si);
        if *s.name != *w.name
            || s.nindices as usize != w.indices.len()
            || !cons_of.eq(s.cons.iter().copied())
        {
            return Err(differs(&|| format!("sort `{}`", w.name)));
        }
        let telescope = sig.params.iter().chain(&w.indices).map(|&(_, a)| a);
        let (is, looked_at) = is_formation_type(ts, s.formation_ty, telescope, &sig.level);
        cmp.st.step_by(looked_at);
        if !is {
            return Err(differs(&|| format!("formation type of `{}`", w.name)));
        }
    }
    for (ci, (c, w)) in decl.cons.iter().zip(&sig.cons).enumerate() {
        let of_con = |what: &str| format!("{what} of constructor `{}`", w.name);
        let (nf, nd) = (w.fields.len(), w.dims.len());
        let indexed_hyps = (w.fields.iter())
            .any(|f| matches!(f, FieldSig::Rec { indices, .. } if !indices.is_empty()));
        if c.method_index as usize != ci || c.indexed_hyps != indexed_hyps {
            return Err(differs(&|| {
                of_con("method's position, or whether a hypothesis has indices,")
            }));
        }
        let shape = *c.name == *w.name
            && c.sort == w.sort
            && c.dims as usize == nd
            && c.fields.len() == nf
            && c.kinds.len() == nf
            && c.composes.len() == nf
            && c.target_indices.len() == w.target_indices.len()
            && c.path.is_some() == (nd > 0)
            && c.path.as_ref().is_none_or(|p| {
                p.boundary.len() == w.boundary.len()
                    && p.dims.iter().copied().eq(w.dims.iter().map(|i| ts.name(i)))
            });
        if !shape {
            return Err(differs(&|| {
                of_con("name, sort, dimensions or number of fields, indices or faces")
            }));
        }
        // a written term's context in its copy's: the parameters, then the EXTERNAL fields so far
        let mut seen: Vec<usize> = (0..np).collect();
        for (k, fw) in w.fields.iter().enumerate() {
            let (x, a) = ts.field(c.fields, k);
            let (FieldSig::Ext { name, .. } | FieldSig::Rec { name, .. }) = fw;
            let as_stated = match (fw, c.kinds[k]) {
                (FieldSig::Ext { ty, .. }, FieldKind::Ext) => cmp.placed(*ty, a, &seen, np + k),
                (
                    FieldSig::Rec {
                        doms,
                        sort,
                        indices,
                        ..
                    },
                    FieldKind::Rec {
                        sort: placed_sort,
                        arity,
                        indices: held,
                    },
                ) => {
                    // (ȳ : Ā) → X_sort ps ē′: each binder entered stands next on both sides (pushed
                    // on the one map for this field and taken off after it, not on a copy of it)
                    let externals = seen.len();
                    let mut t = a;
                    let is = *sort == placed_sort
                        && arity as usize == doms.len()
                        && held.len() == indices.len()
                        && doms.iter().all(|&(_, dom)| match ts.get(t) {
                            Tm::Pi(_, copy, rest) => {
                                let depth = np + k + (seen.len() - externals);
                                let is = cmp.placed(dom, copy, &seen, depth);
                                seen.push(depth);
                                t = rest;
                                is
                            }
                            _ => false,
                        })
                        && cmp.is_instance(t, *sort, indices, &seen, np + k + doms.len())
                        // and the copy of ē′ the ι-rule states the hypothesis by
                        && (indices.iter().zip(ts.arg_vec(held)))
                            .all(|(&e, h)| cmp.placed(e, h, &seen, np + k + doms.len()));
                    seen.truncate(externals);
                    is
                }
                _ => false,
            };
            if x != ts.name(name) || !as_stated {
                return Err(differs(&|| of_con(&format!("field `{name}`"))));
