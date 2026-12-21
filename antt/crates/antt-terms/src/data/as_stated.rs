









                                is
                                let depth = np + k + (seen.len() - externals);
                                let is = cmp.placed(dom, copy, &seen, depth);
                                seen.push(depth);
                                t = rest;
                            .all(|(&e, h)| cmp.placed(e, h, &seen, np + k + doms.len()));
                            _ => false,
                            Tm::Pi(_, copy, rest) => {
                            }
                        && (indices.iter().zip(ts.arg_vec(held)))
                        && arity as usize == doms.len()
                        && cmp.is_instance(t, *sort, indices, &seen, np + k + doms.len())
                        && doms.iter().all(|&(_, dom)| match ts.get(t) {
                        && held.len() == indices.len()
                        ..
                        // and the copy of ē′ the ι-rule states the hypothesis by
                        arity,
                        doms,
                        indices,
                        indices: held,
                        sort,
                        sort: placed_sort,
                        || indices.iter().any(|&e| mentions(e, doms.len()))
                        })
                    && p.dims.iter().copied().eq(w.dims.iter().map(|i| ts.name(i)))
                    (doms.iter().enumerate()).any(|(j, &(_, a))| mentions(a, j))
                    // (ȳ : Ā) → X_sort ps ē′: each binder entered stands next on both sides (pushed
                    // on the one map for this field and taken off after it, not on a copy of it)
                    _ => None,
                    FieldKind::Rec {
                    FieldSig::Rec {
                    is
                    let externals = seen.len();
                    let is = *sort == placed_sort
                    let mut t = a;
                    mentions_between(ts, t, binders as u32..binders as u32 + earlier);
                    of_con(&format!("dependence of field `{name}` on earlier fields"))
                    of_con(&format!("face number {} (counting from 1)", k + 1))
                    seen.truncate(externals);
                    Tm::Var(j) if j.0 >= under => level_of(to.depth, j.0 - under),
                    |depth: usize, free: u32| (depth as u32).checked_sub(free)?.checked_sub(1);
                    },
                    },
                (
                (FieldSig::Ext { ty, .. }, FieldKind::Ext) => cmp.placed(*ty, a, &seen, np + k),
                ) => {
                // the written variable's level, and the level the copy's index names
                _ => false,
                _ => None,
                cmp.st.step_by(looked_at);
                depth: same.len(),
                Face::Diag { lo, hi } => lo < hi && (hi as usize) < nd,
                Face::End { dim, .. } => (dim as usize) < nd,
                FieldSig::Ext { ty, .. } => mentions(*ty, 0),
                FieldSig::Rec { doms, indices, .. } => {
                found
                has_them.then(|| f.cof_tm(ts, nd)).and_then(sides),
                l.is_some() && l.map(|l| to.levels[l as usize] as u32) == at
                let (found, looked_at) =
                let at = match copy {
                let l = level_of(to.levels.len(), i.0 - under);
                let level_of =
                levels: &same,
                of_con("method's position, or whether a hypothesis has indices,")
                of_con("name, sort, dimensions or number of fields, indices or faces")
                p.boundary.len() == w.boundary.len()
                return (false, looked_at);
                return (false, met.len() as u64);
                return Err(differs(&|| of_con(&format!("field `{name}`"))));
                return Err(differs(&|| {
                return Err(differs(&|| {
                seen.push(np + k);
                sides(phi),
                Tm::CofEq(a, b) => Some((ts.get(a), ts.get(b))),
                }
                }
                }));
                }));
                };
            "antt's own copy of the {what} differs from what the declaration of `{sort}` states: a bug in antt, not in the declaration; please report this (nothing was admitted)"
            "universe, level parameters or number of parameters, sorts or constructors".into()
            && (0..np).all(|l| ts.get(args[l]) == Tm::Var(Ix((depth - 1 - l) as u32)))
            && (written.iter().zip(&args[np..])).all(|(&e, &a)| self.placed(e, a, levels, depth))
            && args.len() == np + written.len()
            && c.composes.len() == nf
            && c.dims as usize == nd
            && c.fields.len() == nf
            && c.kinds.len() == nf
            && c.path.as_ref().is_none_or(|p| {
            && c.path.is_some() == (nd > 0)
            && c.sort == w.sort
            && c.target_indices.len() == w.target_indices.len()
            (0..sig.cons.len() as u32).filter(|&c| sig.cons[c as usize].sort as usize == si);
            );
            .all(|(&e, h)| cmp.placed(e, h, &seen, np + nf));
            .any(|f| matches!(f, FieldSig::Rec { indices, .. } if !indices.is_empty()));
            .as_ref()
            .is_none_or(|p| cmp.is_instance(p.sort_tm, w.sort, &w.target_indices, &seen, np + nf));
            .path
            // (a hole in a face is the scope pass's to refuse, when the face is typed)
            // (the equation against `Face::cof_tm`, which spells the stored face out again, and not
            // by reading it a second time as `derive` did; it may be written either way round)
            // earlier external fields just outside the binders it stands under.
            // nothing but children and binder names: the same form
            // Whether the field's type as WRITTEN mentions an earlier field. A written term sees the
            continue;
            data: self.id,
            if !is {
            if !same_equation || !same_term {
            if binds != binds_c {
            if c.composes[k] != Composes::when_it_mentions_one(mentions_one) {
            if let FieldSig::Ext { .. } = fw {
            if x != ts.name(name) || !as_stated {
            let (FieldSig::Ext { name, .. } | FieldSig::Rec { name, .. }) = fw;
            let (is, pairs) = is_placed(ts, a, dom, to);
            let (is, used) = (
            let (x, a) = ts.field(c.fields, k);
            let alpha = |a: usize| Level::param(crate::level::LevelParam(a as u32), 0);
            let as_stated = match (fw, c.kinds[k]) {
            let depth = np + nf + nd;
            let earlier = (seen.len() - np) as u32;
            let has_them = match f {
            let mentions_one = match fw {
            let mut mentions = |t: TmId, binders: usize| {
            let same_equation = is.is_some() && (is == used || is == used.map(|(a, b)| (b, a)));
            let same_term = stated == m || cmp.placed(stated, m, &same[..depth], depth);
            let sides = |t| match ts.get(t) {
            let to = Placing {
            looked_at += pairs;
            ls.len() == self.nlevels && (0..ls.len()).all(|a| ts.level_arg(ls, a) == alpha(a))
            return (false, looked_at);
            return (false, met.len() as u64);
            return Err(differs(&|| format!("formation type of `{}`", w.name)));
            return Err(differs(&|| format!("parameter `{x}`")));
            return Err(differs(&|| format!("sort `{}`", w.name)));
            return Err(differs(&|| of_con("target")));
            return Err(differs(&|| {
            return Err(differs(&|| {
            sort,
            Tm::Con(a, _) => matches!(copy, Tm::Con(b, _) if a == b),
            Tm::DataTy(s, k) => matches!(copy, Tm::DataTy(t, l) if s == t && same_levels(k, l)),
            Tm::Def(d, k) => matches!(copy, Tm::Def(e, l) if d == e && same_levels(k, l)),
            Tm::Elim(s, k) => matches!(copy, Tm::Elim(t, l) if s == t && same_levels(k, l)),
            Tm::PathCon(a, k) => matches!(copy, Tm::PathCon(b, l) if a == b && same_levels(k, l)),
            Tm::Proj(_, f) => matches!(copy, Tm::Proj(_, g) if f == g),
            Tm::Rec(f) => matches!(copy, Tm::Rec(g) if same_names(f, g)),
            Tm::RecordTy(r, k) => matches!(copy, Tm::RecordTy(s, l) if r == s && same_levels(k, l)),
            Tm::RecTy(f) => matches!(copy, Tm::RecTy(g) if same_names(f, g)),
            Tm::Type(k) => matches!(copy, Tm::Type(l) if ts.get_level(k) == ts.get_level(l)),
            Tm::Var(i) => {
            Tm::Var(i) if i.0 < under => copy == Tm::Var(i),
            work.push((w, c, under + binds));
            written @ (Tm::Let(..)
            written @ (Tm::Lit(_) | Tm::Meta(_) | Tm::CofSym(_)) => written == copy,
            | Tm::App(..)
            | Tm::Bind(..)
            | Tm::Box(..)
            | Tm::Cap(..)) => std::mem::discriminant(&written) == std::mem::discriminant(&copy),
            | Tm::CLam(..)
            | Tm::Coe(..)
            | Tm::CofAnd(..)
            | Tm::CofBot
            | Tm::CofEq(..)
            | Tm::CofOr(..)
            | Tm::CofTop
            | Tm::CofType
            | Tm::Ext(..)
            | Tm::ExtApp(..)
            | Tm::ExtBody(..)
            | Tm::ExtLam(..)
            | Tm::FCoe(..)
            | Tm::HCom(..)
            | Tm::I0
            | Tm::I1
            | Tm::ILam(..)
            | Tm::InS(..)
            | Tm::IType
            | Tm::Lam(..)
            | Tm::LamP(..)
            | Tm::OutS(..)
            | Tm::Pi(..)
            | Tm::Prf
            | Tm::PrfType(..)
            | Tm::Spec(..)
            | Tm::SubTy(..)
            | Tm::Sys(..)
            | Tm::TCoe(..)
            | Tm::The(..)
            | Tm::V(..)
            | Tm::VIn(..)
            | Tm::VProj(..)
            || !cons_of.eq(s.cons.iter().copied())
            || s.nindices as usize != w.indices.len()
            }
            }
            }
            }
            }
            }
            }
            }));
            }));
            });
            };
            };
            };
            };
            };
            };
        && decl.cons.len() == sig.cons.len();
        && decl.level_params as usize == sig.level_names.len()
        && decl.params.len() == np
        && decl.sorts.len() == sig.sorts.len()
        && level_names.eq(sig.level_names.iter().map(String::as_str))
        &mut self,
        ),
        .max()
        .unwrap_or(0);
        // a written term's context in its copy's: the parameters, then the EXTERNAL fields so far
        // node, with no catch-all: a new form of term does not compile until it is placed here.
        // the faces see what their copies see: the parameters, all the fields, the dimensions
        // What a node holds besides its children and its binders' names. Exhaustive on the written
        cmp.st.step_by(looked_at);
        Default::default();
        depth: usize,
        ErrorKind::Internal,
        f.len() == g.len() && (0..f.len()).all(|i| ts.field(f, i).0 == ts.field(g, i).0)
        for (&(w, binds), &(c, binds_c)) in kids_w.iter().zip(&kids_c) {
        for (k, (&(f, m), &(phi, stated))) in p.boundary.iter().zip(&w.boundary).enumerate() {
        for (k, fw) in w.fields.iter().enumerate() {
        format!(
        id,
        if !agree || kids_w.len() != kids_c.len() {
        if !is {
        if !met.insert((w, c, under)) {
        if !shape {
        if !target || !sort_tm {
        if *s.name != *w.name
        if a != dom {
        if c.method_index as usize != ci || c.indexed_hyps != indexed_hyps {
        if name != ts.name(x) || !(*a == held || cmp.placed(*a, held, &same[..k], k)) {
        is
        k.len() == l.len() && (0..k.len()).all(|i| ts.level_arg(k, i) == ts.level_arg(l, i))
        let (head, args) = spine(ts, t);
        let (is, looked_at) = is_formation_type(ts, s.formation_ty, telescope, &sig.level);
        let (is, looked_at) = is_placed(self.ts, written, copy, Placing { levels, depth });
        let (kids_w, kids_c) = (ts.children_under(w), ts.children_under(c));
        let (name, held) = ts.field(decl.params, k);
        let (nf, nd) = (w.fields.len(), w.dims.len());
        let (ts, np) = (self.ts, self.np);
        let agree = match ts.get(w) {
        let at = SortRef {
        let cons_of =
        let copy = ts.get(c);
        let indexed_hyps = (w.fields.iter())
        let mut seen: Vec<usize> = (0..np).collect();
        let of_con = |what: &str| format!("{what} of constructor `{}`", w.name);
        let own = |ls: LevelArgs| {
        let shape = *c.name == *w.name
        let Some(p) = &c.path else { continue };
        let sort_tm = c
        let target = (w.target_indices.iter().zip(ts.arg_vec(c.target_indices)))
        let telescope = sig.params.iter().chain(&w.indices).map(|&(_, a)| a);
        let Tm::Pi(_, dom, rest) = ts.get(t) else {
        levels: &[usize],
        matches!(ts.get(head), Tm::DataTy(s, ls) if s == at && own(ls))
        nlevels: sig.level_names.len(),
        np,
        return Err(differs(&|| {
        same.push(same.len());
        self.st.step_by(looked_at);
        sort: u32,
        st,
        t = rest;
        t: TmId,
        ts,
        use crate::store::Tables as _;
        written: &[TmId],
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
        }));
        };
        };
        };
        };
    (is, looked_at)
    (true, met.len() as u64)
    )
    ) -> bool {
    // each formation type is (ps : Γ_P) → (δ : Δ) → Type ℓ
    // so the parameters and the faces)
    // where both sides see the same variables, level l is level l (and one handle is one term:
    /// [`is_placed`], each pair of nodes looked at a step.
    /// stands at `levels`.
    /// The numbers of parameters and of level parameters.
    /// Whether `t`, `depth` deep, is `X_sort{ᾱ} ps ē` for the written index terms `ē`, whose context
    Error::new(
    fn is_instance(
    fn placed(&mut self, written: TmId, copy: TmId, levels: &[usize], depth: usize) -> bool {
    for (ci, (c, w)) in decl.cons.iter().zip(&sig.cons).enumerate() {
    for (k, (x, a)) in sig.params.iter().enumerate() {
    for (si, (s, w)) in decl.sorts.iter().zip(&sig.sorts).enumerate() {
    for a in telescope {
    formation_ty: TmId,
    id: DataId,
    id: DataId,
    if !counts {
    let (mut t, mut looked_at) = (formation_ty, 0);
    let counts = decl.level == sig.level
    let decl = (view.items.data(id)).expect("the view shows the declaration being checked");
    let differs = |what: &dyn Fn() -> String| not_as_stated(&sig.sorts[0].name, &what());
    let is = matches!(ts.get(t), Tm::Type(l) if ts.get_level(l) == *level);
    let level_names = decl.level_names.iter().map(|n| &**n);
    let mut cmp = Comparing {
    let mut met: std::collections::HashSet<(TmId, TmId, u32), crate::store::FixedState> =
    let mut same = Vec::new(); // both sides see the same variables: level l is level l
    let mut work = vec![(written, copy, 0u32)];
    let np = sig.params.len();
    let same: Vec<usize> = (0..np + widest).collect();
    let same_levels = |k: LevelArgs, l: LevelArgs| {
    let same_names = |f: Fields, g: Fields| {
    let ts = view.terms;
    let widest = (sig.cons.iter().map(|c| c.fields.len() + c.dims.len()))
    level: &Level,
    nlevels: usize,
    np: usize,
    Ok(())
    pub(crate) depth: usize,
    pub(crate) levels: &'a [usize],
    sig: &DataSig,
    st: &'a mut Store<'v>,
    st: &mut Store<'_>,
    telescope: impl Iterator<Item = TmId>,
    ts: &'a Terms,
    ts: &Terms,
    use crate::store::Tables as _;
    view: View<'_>,
    while let Some((w, c, under)) = work.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
#[cold]
#[derive(Clone, Copy)]
) -> (bool, u64) {
) -> Result<(), Error> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! With debug assertions alone: what is derived from a data declaration says what its signature says.
///
///
/// ([`is_placed`]), under a level map made here: a written term sees the parameters, the
/// ([`is_placed`]; one handle is one term). A declared type former is typed by its formation type,
/// `depth` deep.
/// `telescope` scoped in the earlier ones, and how many pairs of nodes were looked at to tell
/// bound variable is the same index on both sides, a free one is related by `to`, and any other
/// changed, and how many pairs of nodes were looked at to tell. The two are walked together: a
/// constructor's earlier EXTERNAL fields and the binders entered (R1), its copy all the earlier
/// context's variable at level `l` is the copy's at level `levels[l]`, and the copy's context is
/// contexts ([`rescope`]). A build without debug assertions trusts this of `derive`.
/// correspond in turn. Binder names are printing hints and are not compared. Nothing is
/// does not overflow the stack. A pair met again under the same number of binders is skipped, so
/// evaluated. It uses a work list, not recursion, so a term as deep as flat source can make it
/// field's type mentions an earlier field ([`ConDecl::composes`]) is read again off the written type.
/// fields. Nothing is evaluated: a type may hold a computation that typing never ran. A failure
/// How. Placing a term only renumbers its free variables, so the comparison is literal
/// is a bug in `derive`, reported as `ErrorKind::Internal`.
/// node has the same form, the same references, levels and field names, and children that
/// states — parameter types, index telescopes, field types, infinitary domains, instance and
/// target index terms, faces — is compared with the term the declaration holds in its place, and
/// telescope, so the two must agree.
/// the cost follows the terms' graphs (times the binder depths a shared node is met at), not
/// the counts, stored names, sorts, field kinds and faces' equations beside them. Whether each
/// The error for a declaration, named by its first sort, when the session's copy of `what` is not
/// The INSTALLED declaration `id` against the CHECKED signature `sig`: every term the signature
/// their trees.
/// What [`check_transcription`]'s comparisons read and charge.
/// what the signature states ([`check_transcription`]).
/// Where a written term's context stands in the context of the kernel's copy of it: the written
/// Whether `copy` is `written` with its free variables renumbered as `to` says and nothing else
/// Whether the closed term `formation_ty` is literally `(x̄ : telescope) → Type level`, each type of
/// while what stands under it (a constructor's or a record's fields) is checked over the
/// Why. A kernel is given the signature, while prints, hashes, the export and mentions go by what [`derive`] placed in fuller
fn is_formation_type(
fn is_placed(ts: &Terms, written: TmId, copy: TmId, to: Placing<'_>) -> (bool, u64) {
fn not_as_stated(sort: &str, what: &str) -> Error {
impl Comparing<'_, '_> {
pub(crate) fn check_transcription(
struct Comparing<'a, 'v> {
struct Placing<'a> {
use super::*;
}
}
}
}
}
}
}
