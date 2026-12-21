


















                                        "a sort of `{decl_name}` occurs in a boundary's cofibration"
                                        "a sort of `{decl_name}` occurs in a domain of the recursive {xdesc} — a sort may only be the target of an argument, never to the left of an arrow"
                                        "a sort of `{decl_name}` occurs in an index of the recursive {xdesc} — a sort cannot be indexed over itself"
                                        data: next,
                                        sort: s,
                                    "a sort of `{decl_name}` occurs in an index of the target — a sort cannot be indexed over itself"
                                    ),
                                    ),
                                    ),
                                    *d,
                                    .map_err(|bad| npos(e, mentions_rec(&xdesc, bad, &fields)))?,
                                    e,
                                    format!(
                                    format!(
                                    format!(
                                    own,
                                    phi,
                                    SortRef {
                                    ts.level(Level::param(antt_terms::level::LevelParam(k), 0))
                                    },
                                " {} its index term(s)",
                                "a sort of `{decl_name}` occurs in the type of {xdesc} other than as its target — this is the shape strict positivity forbids"
                                "{xdesc} comes after a dimension parameter — a constructor's dimensions `(i : 𝕀)` come after all its fields"
                                ))
                                ));
                                ));
                                ));
                                ),
                                .collect();
                                .map(|k| {
                                .map_err(|bad| npos(*d, mentions_rec(&xdesc, bad, &fields)))?;
                                demark(ts, m, depth, ns, &sort)
                                e,
                                format!(
                                if np == 0 { "applied to" } else { "and" },
                                m
                                reindex(ts, e, hdepth, &remap, doms.len())
                                return Err(npos(
                                return Err(npos(
                                return Err(npos(
                                ts.add(Tm::DataTy(
                                })
                            &inames[s as usize],
                            ));
                            ),
                            ),
                            );
                            );
                            .map_err(|bad| npos(a, mentions_rec(&xdesc, bad, &fields)))?;
                            .map_err(|m| perr(cur, m))?;
                            // a sort may occur in a boundary term only as the type of a
                            // composition (the kernel checks where): there it is the sort's
                            // constant at the declaration's own levels, as the kernel scopes faces
                            a,
                            a,
                            boundary.push((phi, m));
                            cur,
                            doms: rdoms,
                            format!(
                            format!(
                            format!("the type must end in `{decl_name}`{what}"),
                            hdepth,
                            head,
                            if mentions_marker(ts, *d, depth + j, ns) {
                            if mentions_marker(ts, e, hdepth, ns) {
                            if mentions_marker(ts, phi, depth, ns) {
                            indices: rindices,
                            let (phi, m) = (pair[0], pair[1]);
                            let d2 = reindex(ts, *d, depth + j, &remap, j)
                            let m = if mentions_marker(ts, m, depth, ns) {
                            let own = ts.level_args(&own);
                            let own: Vec<_> = (0..dc.level_params.len() as u32)
                            let sort = |s| {
                            name: xname,
                            name: xname,
                            nis[s as usize],
                            np,
                            npos(e, mentions_rec("the target's indices", bad, &fields))
                            ns,
                            rdoms.push((y.clone(), d2));
                            return Err(npos(
                            rindices.push(
                            sort: s,
                            ts,
                            ty: a2,
                            what += &format!(
                            what += &format!(" applied to `{}`", pnames.join(" "));
                            }
                            }
                            }
                            } else {
                            };
                            };
                        "the declared type of record `{name}` must be `Type ℓ` — records have parameters, not indices"
                        "the sorts of one declaration live in ONE universe: `{}` is declared in a different one than `{}` (antt's docs/kernel/signatures.md R6)",
                        && let Tm::Sys(run) = ts.get(s)
                        )
                        ));
                        ));
                        ));
                        .map_err(|m| perr(head, m))?;
                        // recursive: (ȳ : D̄) → Xₛ p̄ ē'
                        continue;
                        cur = b;
                        cur = f;
                        dims.push(xname);
                        doms.push((ts.name_str(y).to_string(), d));
                        fields.push(FieldSig::Ext {
                        fields.push(FieldSig::Rec {
                        for (j, (y, d)) in doms.iter().enumerate() {
                        for e in idx {
                        for pair in run.chunks(2) {
                        format!("`{xname}`")
                        format!("argument {}", kinds.len() + 1)
                        head = rest;
                        if mentions_marker(ts, e, depth, ns) {
                        if nis.iter().any(|&n| n != 0) {
                        if np != 0 {
                        kinds.push(Binder::Dim);
                        kinds.push(Binder::Ext);
                        kinds.push(Binder::Rec);
                        let a2 = reindex(ts, a, depth, &remap, 0)
                        let idx = split_target(
                        let mut rdoms = Vec::with_capacity(doms.len());
                        let mut rindices = Vec::with_capacity(idx.len());
                        let mut what = String::new();
                        let run = ts.arg_vec(run);
                        remap.push(false);
                        remap.push(false);
                        remap.push(true);
                        return Err(npos(
                        return Err(perr(
                        return Err(perr(
                        sort_names[k], sort_names[0]
                        split_target(ts, cur, depth, ns, np, nis[s as usize], &inames[s as usize])
                        tindices.push(reindex(ts, e, depth, &remap, 0).map_err(|bad| {
                        }
                        }
                        }
                        }
                        }
                        }
                        });
                        });
                        })?);
                    " — a record cannot mention itself: records are not recursive (use `data`)",
                    "the declared type of `{}` must be `Type ℓ`, or an index telescope ending in it — `(n : ℕ) → Type ℓ`",
                    ),
                    ),
                    .1
                    .expect("a cubical form")
                    .iter()
                    .map(|ch| (ch.tm, i + u32::from(ch.binder.is_some()))),
                    // (i : 𝕀) — a dimension parameter; they come after every field
                    // `[φ ↦ m | …]` — an application of the sort instance to a system, as parsed;
                    // all fields and the dimensions — everything bound here but the sort
                    // boundary terms keep their indices (the kernel scopes them in parameters,
                    // how to speak of this argument in messages: by name, or by position
                    // markers, which are outermost and may not occur)
                    // peel a's own binders
                    // the target: Xₛ p̄ ē, followed for a path constructor by its boundary
                    break;
                    con: cidx as u32,
                    cur = b;
                    data: next,
                    data: next,
                    definition: Some(name.clone()),
                    for e in idx {
                    format!(
                    FrontErrorKind::Parse,
                    if !dims.is_empty() {
                    if let Some(s) = marker_app(ts, head, hdepth, ns) {
                    if let Tm::App(f, s) = ts.get(cur)
                    if matches!(ts.get(a), Tm::IType) {
                    kind: FrontErrorKind::Parse,
                    let hdepth = depth + doms.len();
                    let idx =
                    let mut doms: Vec<(String, TmId)> = Vec::new();
                    let mut head = a;
                    let mut tindices = Vec::with_capacity(idx.len());
                    let Some(s) = marker_app(ts, cur, depth, ns) else {
                    let xdesc = if xname == "_" {
                    let xname = ts.name_str(x).to_string();
                    limit: None,
                    message: format!(
                    pos: Some(line_col(src, dc.sort_tys[0].span().start)),
                    return true;
                    sort: target.0,
                    sort_names[k]
                    span: Some((dc.sort_tys[0].span().start, dc.sort_tys[0].span().end)),
                    sty.span(),
                    target = (s, tindices);
                    while let Tm::Pi(y, d, rest) = ts.get(head) {
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if mentions_marker(ts, a, depth, ns) {
                    } else {
                    } else {
                    };
                    };
                "`{decl_name}`: the data clause's `sort_tys` holds {} declared types for {ns} sorts; it must hold one type shared by every sort, or one per sort",
                "exactly its {np} parameter(s) and then {ni} index term(s) (`{}`)",
                "the sort must be applied to its parameters unchanged — argument {} varies, so it is an index: declare it after the colon (`data X (p : A) : (i : I) → Type ℓ`), not as a parameter (antt's docs/kernel/signatures.md R3: indices only, no non-uniform parameters)",
                ));
                ),
                );
                _ => {
                arity: dims.is_empty().then_some(fields.len()),
                cref: ConRef {
                dc.sort_tys.len()
                decl_name: sort_names[0].as_str().into(),
                e.message.push_str(
                format!(
                format!("constructor `{cname}`: {m}"),
                format!("constructor `{cname}`: {m}"),
                FrontErrorKind::NotStrictlyPositive,
                FrontErrorKind::Parse,
                FrontErrorKind::Parse,
                if j.0 == i {
                inames.join(" ")
                indices,
                k + 1
                name: cname.as_str().into(),
                name: n.clone(),
                None => node,
                return Err(err(
                return Err(FrontError {
                Some(s) => sort(s),
                sort: SortRef {
                sort_name: sort_names[target.0 as usize].as_str().into(),
                span_of(t),
                span_of(t),
                sty.span(),
                t = b;
                tele.push((ts.name_str(x).to_string(), a));
                Tm::Pi(x, a, b) => {
                ts.shape(t)
                work.extend((0..fs.len()).map(|k| (ts.field(fs, k).1, i + k as u32)));
                }
                }
                }
                });
                },
                },
            "the sort must be applied to {shape}, but is given {} argument(s)",
            "{place} mentions a dimension parameter; dimensions are in scope in the boundary only (antt's docs/kernel/signatures.md R1)"
            (0, 0) => "nothing".to_string(),
            (0, _) => format!("exactly its {ni} index term(s) (`{}`)", inames.join(" ")),
            (_, 0) => format!("exactly its {np} parameter(s)"),
            )
            )
            )
            ));
            ),
            ),
            ),
            .all(|(i, (n, _))| dc.names[..i].iter().all(|(m, _)| m != n)),
            .collect(),
            .enumerate()
            .iter()
            .iter()
            .map(|(n, indices)| SortSig {
            .with_fields(&earlier)
            .with_provisional_cons(&provisional);
            .with_refs(refs)
            .with_refs(refs);
            .with_sort_markers(&sort_names, &pnames)
            .zip(teles)
            // the cubical forms: uniform shape
            _ => format!(
            _ => level = Some(l),
            _ => return None,
            _ => work.extend(
            _ => {
            args.len()
            boundary,
            cname,
            dc.span,
            dims,
            e
            err(
            err(
            err(
            fields,
            format!(
            format!("the type of {x}")
            FrontErrorKind::Parse,
            if e.kind == FrontErrorKind::UnboundName && e.message.contains(&format!("`{name}`")) {
            KnownCon {
            let depth = ns + np + kinds.len();
            map,
            match ts.get(cur) {
            name: cname.clone(),
            next: np,
            None => Err(lvl),
            np,
            ns,
            Ok(match marker_of(i, depth, ns) {
            remap.map[lvl]
            return Err(format!(
            Scope::with_locals(src, env, dc.level_params.clone(), locals.clone()).with_refs(refs);
            Scope::with_locals(src, env, dc.level_params.clone(), locals.clone()).with_refs(refs);
            Scope::with_locals(src, env, dc.level_params.clone(), pnames.clone()).with_refs(refs);
            Scope::with_locals(src, env, dc.level_params.clone(), pnames.clone()).with_refs(refs);
            self.map.push(None);
            self.map.push(Some(self.next));
            self.next += 1;
            Some(l0) if *l0 != l => {
            Some(l2) => Ok(ts.add(Tm::Var(Ix((dst - 1 - l2) as u32 + under)))),
            Some(remap.next + (lvl - base))
            sort: target.0,
            target_indices: target.1,
            Tm::Con(_, args) => work.extend((0..args.len()).map(|k| (ts.arg(args, k), i))),
            Tm::Def(..)
            Tm::Lam(_, b) => work.push((b, i + 1)),
            Tm::Let(_, a, d, u) => work.extend([(a, i), (d, i), (u, i + 1)]),
            Tm::Pi(_, a, b) => work.extend([(a, i), (b, i + 1)]),
            Tm::Pi(x, a, b) => {
            Tm::Proj(t, _) => work.push((t, i)),
            Tm::Rec(fs) => work.extend((0..fs.len()).map(|k| (ts.field(fs, k).1, i))),
            Tm::RecTy(fs) => {
            Tm::The(a, u) | Tm::App(a, u) => work.extend([(a, i), (u, i)]),
            Tm::Type(l) => return Some((tele, ts.get_level(l))),
            Tm::Type(l) => ts.get_level(l),
            Tm::Var(j) => {
            x.to_string()
            | Tm::DataTy(..)
            | Tm::Elim(..)
            | Tm::Meta(_)
            | Tm::PathCon(..)
            | Tm::RecordTy(..) => {}
            | Tm::Type(_)
            }
            }
            }
            }
            }
            }
            }
            })
            })
            },
        "build_sig: a repeated sort name reached the signature builder"
        "reindex: the depth is not the remapped context's length plus the number of domain binders"
        "{place} mentions the recursive {r}; only parameters and earlier non-recursive arguments may be used there (antt's docs/kernel/signatures.md, R1 and the counterexample at the end)"
        ));
        ));
        );
        );
        .collect();
        .iter()
        .map(|ix| ix.iter().map(|(x, _)| x.clone()).collect())
        // parameter k is level ns + k → index depth - 1 - ns - k
        // resolve with  [X₁ … Xₖ, p₁, …, pₙ]  in scope: the sorts are levels 0..k, then the parameters
        // walk the Π chain; `depth` = ns + np + (binders so far) is the context of `cur`
        _ => None,
        args.push(u);
        base + ndoms,
        cons,
        cons.push(ConSig {
        dc.names
        definition: Some(sort_names[0].clone()),
        depth,
        earlier.push(f.clone());
        Err(never) => match never {},
        fields,
        fields.push((f.clone(), t));
        FieldSig::Rec { name, .. } | FieldSig::Ext { name, .. } => name.clone(),
        format!("`{r}`")
        format!("argument {}", bad + 1)
        format!("the type of {x}")
        h = f;
        h = f;
        if !matches!(ts.get(*a), Tm::Var(Ix(i)) if i == want) {
        if kept {
        kind,
        let (indices, l) = split_sort_type(ts, t).ok_or_else(|| {
        let l2 = if lvl < base {
        let lvl = depth - 1 - i as usize;
        let mut boundary: Vec<(TmId, TmId)> = Vec::new();
        let mut cur = whole;
        let mut dims: Vec<String> = Vec::new();
        let mut fields = Vec::new();
        let mut kinds: Vec<Binder> = Vec::new(); // per binder so far
        let mut map: Vec<Option<usize>> = Vec::with_capacity(ns + np);
        let mut remap = Remap::new(ns, np); // per binder so far, for `reindex`
        let mut sc =
        let mut sc =
        let mut sc =
        let mut sc =
        let mut sc = Scope::new(src, env, dc.level_params.clone())
        let mut sc = Scope::with_locals(src, env, dc.level_params.clone(), locals.clone())
        let npos = |t: TmId, m: String| {
        let perr = |t: TmId, m: String| {
        let place = if x.starts_with("the ") {
        let shape = match (np, ni) {
        let span_of = |t: TmId| spans.get(&t).copied().unwrap_or(*cspan);
        let spans = sc.into_spans();
        let sty = dc.sort_ty(k);
        let t = sc.term(&dc.sort_tys[0])?;
        let t = sc.term(sty)?;
        let t = sc.term(ty).map_err(|mut e| {
        let target: (u32, Vec<TmId>);
        let ts = env.globals.terms();
        let want = (depth - 1 - ns - k) as u32;
        let whole = sc.term(cty)?;
        level,
        level,
        level_names: dc.level_params.clone(),
        level_names: dc.level_params.clone(),
        limit: None,
        locals.push(x.clone());
        loop {
        map.extend((0..np).map(Some));
        map.extend(std::iter::repeat_n(None, ns)); // the markers (known not to occur)
        match &level {
        match l2 {
        match ts.get(t) {
        match ts.get(t) {
        match ts.get(t) {
        message: msg,
        name,
        Ok(t) => t,
        params,
        params,
        params.push((x.clone(), sc.term(a)?));
        params.push((x.clone(), sc.term(a)?));
        pnames.push(x.clone());
        pos: Some(line_col(src, span.start)),
        provisional.insert(
        Remap {
        return Err(err(
        return Err(format!(
        return format!(
        sorts: sort_names
        span: Some((span.start, span.end)),
        teles.push(indices);
        Tm::Var(Ix(i)) => marker_of(i, depth, ns),
        ts.rebuild_free_vars(t, &mut |_, node, i, _| {
        x.to_string()
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        } else {
        } else {
        });
        });
        })?;
        })?;
        };
        };
        };
        };
        };
    (0..ns).any(|s| occurs(ts, t, (depth - 1 - s) as u32))
    (i < depth && i + ns >= depth).then(|| (depth - 1 - i) as u32)
    )
    );
    );
    .map_err(|lvl| lvl - ns - np)
    // (the declaration's names — sorts and constructors distinct, none taken — were checked by
    // each sort's declared type, in the scope of the parameters: (δ : Δ) → … → Type ℓ — its own
    // earlier constructors of THIS declaration, for boundary terms: the reference each will
    // have (the kernel says which declaration it prepares next) and its written arity
    // index telescope, one universe for the whole declaration
    // level's index, or is a recursive binder and the whole term is refused
    // parameters, each in the scope of the previous ones
    // the caller on the raw clause, `Session::prepare_all`, in the kernel's words)
    // the kernel's explicit-stack rebuild: a variable at source level `lvl` becomes its new
    /// One more binder of the resolution context: kept (an external field) or dropped.
    /// the next kernel level (= the `Some`s so far)
    args.reverse();
    assert_eq!(
    dc: &DataClause,
    dc: &DataClause,
    debug_assert!(
    depth: usize,
    Dim,
    env: NameEnv<'_>,
    env: NameEnv<'_>,
    Ext,
    false
    fn new(ns: usize, np: usize) -> Remap {
    fn push(&mut self, kept: bool) {
    for (cidx, (cname, cspan, cty)) in dc.cons.iter().enumerate() {
    for (f, _fspan, ty) in &dc.cons {
    for (k, a) in args[..np].iter().enumerate() {
    for (x, a) in &dc.params {
    for (x, a) in &dc.params {
    for k in 0..ns {
    format!(
    if args.len() != np + ni {
    if dc.sort_tys.len() != ns && dc.sort_tys.len() != 1 {
    inames: &[String],
    let (mut fields, mut earlier) = (Vec::new(), Vec::new());
    let (name, _) = dc.names[0].clone();
    let (ns, np) = (remap.ns, remap.np);
    let base = remap.map.len();
    let decl_name = sort_names.join(" | ");
    let dst = remap.next + ndoms;
    let err = |kind: FrontErrorKind, span: Span, msg: String| FrontError {
    let i = i as usize;
    let inames: Vec<Vec<String>> = teles
    let level = level.expect("at least one sort");
    let level = {
    let mut args = Vec::new();
    let mut cons = Vec::with_capacity(dc.cons.len());
    let mut h = t;
    let mut h = t;
    let mut level: Option<Level> = None;
    let mut locals: Vec<String> = Vec::new();
    let mut params = Vec::new();
    let mut params = Vec::new();
    let mut pnames: Vec<String> = Vec::new();
    let mut provisional = ProvisionalCons::default();
    let mut tele = Vec::new();
    let mut teles: Vec<Vec<(String, TmId)>> = Vec::with_capacity(ns);
    let mut work = vec![(t, i)];
    let next = env.globals.next_data_id();
    let nis: Vec<usize> = teles.iter().map(Vec::len).collect();
    let np = pnames.len();
    let ns = sort_names.len();
    let place = if x.starts_with("the ") {
    let r = if r == "_" {
    let r = match f {
    let r: Result<TmId, std::convert::Infallible> =
    let Some(f) = fields.get(bad) else {
    let sort_names: Vec<String> = dc.names.iter().map(|(n, _)| n.clone()).collect();
    let ts = env.globals.terms();
    loop {
    map: Vec<Option<usize>>,
    match r {
    match ts.get(h) {
    next: usize,
    ni: usize,
    np: usize,
    np: usize,
    ns: usize,
    ns: usize,
    Ok(args.split_off(np))
    Ok(DataSig {
    Ok(RecordSig {
    Rec,
    refs: Option<&crate::scope::RefSink>,
    refs: Option<&crate::scope::RefSink>,
    src: &str,
    src: &str,
    t: TmId,
    ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
    ts: &Terms,
    while let Some((t, i)) = work.pop() {
    while let Tm::App(f, _) = ts.get(h) {
    while let Tm::App(f, u) = ts.get(h) {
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
    } else {
    } else {
    })
    })
    })
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq)]
) -> Result<DataSig, FrontError> {
) -> Result<RecordSig, FrontError> {
) -> Result<Vec<TmId>, String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!   c : (x : A) → ((ȳ : B̄) → X p₁ … pₙ ē') → … → X p₁ … pₙ ē
//! (`NotStrictlyPositive`, or `Parse` for a varying parameter, which must be declared an index).
//! *external*; any other occurrence of the placeholder — to the left of an arrow, under another
//! ```
//! ```text
//! applied to the parameters unchanged and then `|Δ|` index terms is *recursive* (those binders
//! are its infinitary domains); an argument in which the placeholder does not occur is
//! binders and every other scoping rule are exactly the term language's), and then classified on
//! constructor type is resolved ONCE as an ordinary term, with the sorts' names (`data X | Y`
//! data X {ᾱ} (p₁ : A₁) … (pₙ : Aₙ) : (δ₁ : Δ₁) → … → (δₖ : Δₖ) → Type ℓ where
//! declares a mutual family) bound as placeholder variables outermost (so shadowing, grouped
//! Each sort's declared type is resolved in the scope of the parameters and split into its index
//! External types, infinitary domains and index terms are then re-indexed into the context the
//! field cannot be, and is refused too.
//! From a parsed `data` block to the kernel's [`DataSig`].
//! in the per-sort form `data X (ps) : T₁ | Y : T₂` each its own) and the one universe. Each
//! kernel expects (`docs/kernel/signatures.md` R1: parameters and earlier *external* fields
//! only, plus the infinitary binders for an instance's indices); one that mentions a recursive
//! telescope `Δ` (possibly empty; in the shared form `data X | Y (ps) : T` every sort has the same,
//! the de Bruijn term: an argument whose type, after its own Π binders, is the placeholder
//! type former, inside an index term, at a varying parameter position — is refused
/// `(δ₁ : Δ₁) → … → (δₖ : Δₖ) → Type ℓ` split into the telescope (each `Δᵢ` scoped under the earlier
/// `remap`'s length + `ndoms`) to the kernel's context  [p̄, earlier EXTERNAL binders, ȳ<j]: the
/// `t` (context `depth`) with every free occurrence of sort marker `s` replaced by `sort(s)` —
/// `X a₁ … aₖ` must be `X p₁ … pₙ e₁ … eₘ`: the parameter variables, in order, unchanged, then
/// `x`: how the message names the place (`the type of \`f\``-style callers pass the argument's
/// a closed term, so nothing shifts. The kernel's
/// a field mentioning it is an unbound name.
/// A work list, not a recursion: a constructor's type is as deep as the source makes it — a flat
/// and constructors distinct, none taken) — the caller refuses it first, on the raw names, so
/// any (the markers are known not to occur).
/// application spine is one `App` per argument — and no stack-probed pass has seen it yet.
/// binders go by, so that placing a field type costs its size, not the context's (rebuilding the
/// binders ȳ kept. Returns the binder position of a recursive field or dimension `t` mentions, if
/// binders, as resolved) and `ℓ`; `None` if the chain does not end in a universe.
/// clause's names already satisfy the kernel's name rule (`DataSig::first_unavailable_of`: sorts
/// description; the target passes its own phrase).
/// dropped one (a marker, a recursive binder, a dimension) — kept by the constructor loop as the
/// exactly `ni` index terms, which are returned (scoped at `depth`, not yet re-indexed).
/// explicit-stack rebuild (`Terms::rebuild_free_vars`): a constructor's type is as deep as the
/// fields. The record's own name is not in scope anywhere in it (records are not recursive), so
/// From a parsed `record Name … where` block to the kernel's [`RecordSig`]: parameters each in
/// How each binder of a constructor type was classified.
/// If `t` (in a context of `depth`) is a sort marker applied to some arguments, which sort.
/// indices in `depth-ns .. depth`.
/// map per field was quadratic: a 100,000-field constructor spent seconds in it).
/// markers, the recursive binders and the dimensions are dropped (`remap`), the `ndoms` domain
/// Move `t` from the resolution context  [X̄, p̄, binders so far, ȳ<j]  (depth `depth` =
/// Sort marker `s` (level `s`) as seen from `depth` is index `depth - 1 - s`; the markers are the
/// source makes it (see [`occurs`]).
/// that no refused name is in scope while the constructor types are read here.
/// The kernel signature of a parsed data declaration (module documentation). Precondition: the
/// The new level of each level of the resolution context [X̄, p̄, binders so far] — `None` for a
/// the scope of the previous ones, fields each in the scope of the parameters and the earlier
/// Whether any sort marker occurs free in `t` (context `depth`).
enum Binder {
fn demark(ts: &Terms, t: TmId, depth: usize, ns: usize, sort: &dyn Fn(u32) -> TmId) -> TmId {
fn marker_app(ts: &Terms, t: TmId, depth: usize, ns: usize) -> Option<u32> {
fn marker_of(i: u32, depth: usize, ns: usize) -> Option<u32> {
fn mentions_marker(ts: &Terms, t: TmId, depth: usize, ns: usize) -> bool {
fn mentions_rec(x: &str, bad: usize, fields: &[FieldSig]) -> String {
fn occurs(ts: &Terms, t: TmId, i: u32) -> bool {
fn reindex(ts: &Terms, t: TmId, depth: usize, remap: &Remap, ndoms: usize) -> Result<TmId, usize> {
fn split_sort_type(ts: &Terms, mut t: TmId) -> Option<(Vec<(String, TmId)>, Level)> {
fn split_target(
impl Remap {
pub fn build_record_sig(
pub fn build_sig(
struct Remap {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, Ix, SortRef, Terms, Tm, TmId};
use crate::ast::{DataClause, Span};
use crate::lexer::line_col;
use crate::scope::{KnownCon, NameEnv, ProvisionalCons, Scope};
use crate::{FrontError, FrontErrorKind};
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
