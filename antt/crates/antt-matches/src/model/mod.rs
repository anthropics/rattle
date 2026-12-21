






























































































































































































































                                            [&head[..], &at[..]].concat(),
                                            its,
                                            m.prim_value(prim, its, [&head[..], &at[..]].concat())
                                            Prim::RecBelow(level),
                                        (_, true) => {
                                        (false, false) => m.prim_value(
                                        (true, false) => m.app_all(head[motive], &at),
                                        ),
                                        }
                                    at.push(part);
                                    match (as_a_type, whole) {
                                    }
                                &mut |m, mut at, part| {
                                as_a_type,
                                binders,
                                fields[k],
                                member,
                                Neutrals::Convert(Some(self.subst(cod, &[(var, x)])?))
                                Neutrals::Differ
                                nth: nth - 1,
                                ty,
                                },
                            (Node::Con(c, _), Node::Con(d, _)) if c != d => Some(args[params]),
                            )?;
                            ..e.clone()
                            _ => None,
                            _ => None,
                            binders += 1;
                            continue;
                            end = *cod;
                            FieldId { rec: *rec, index },
                            head.insert(steps + place(s), own);
                            head.push(own);
                            if self.conv(x, y, dom)? {
                            implicit: info.implicit[k],
                            index,
                            index,
                            indices,
                            let one = self.over_a_field(
                            let own = head.remove(steps + place(its));
                            let steps = params + signature.len();
                            listed.push(one);
                            names: self.names_among(ty, &info.fields),
                            Node::Data(t, ..) => decl.signature.iter().position(|u| u == t),
                            nth += 1;
                            out.push((*s, self.subst(*p, map)?));
                            rec: NO_DECLARATION,
                            rec: NO_DECLARATION,
                            Recursive {
                            recursive,
                            scrutinee: part,
                            self.place_of(*part, ty, fields),
                            self.place_of(*t, Some(self.vars[y.0 as usize].ty), &info.fields)
                            |sort| signature.iter().position(|t| *t == sort).expect("in it");
                            }
                            }
                            } else {
                        (
                        (field, self.place_of(*part, Some(*ty), fields))
                        )
                        .any(|(face, value)| named(*face) || self.mentions(*value, xs))
                        .any(|(face, value)| named(*face) || self.mentions(*value, xs))
                        .collect(),
                        .collect::<Ask<Vec<Val>>>()?,
                        .collect::<Ask<Vec<Val>>>()?,
                        .iter()
                        .iter()
                        .iter()
                        .iter()
                        .iter()
                        .map(|(t, y)| {
                        .map(|f| self.walk(*f, None))
                        .map(|f| self.walk(*f, None))
                        .target
                        .zip(&decl.indices)
                        // (a path constructor's dimensions stand after its fields, and are as they are)
                        // (a sort takes its own step last, the others' in the signature's order)
                        // a sort with no member: the padded motive's one element
                        // first `P z` (or the function at z), then the `Below` (or the `below`) of z
                        // the field's type ends in X, after so many binders
                        // Under a head whose type the model does not know.
                        _ => Neutrals::Differ,
                        _ => None,
                        _ if self.same(x, y)? => Neutrals::Convert(None),
                        args.push(part);
                        args.push(self.probe(ty));
                        args[..args.len() - 1 - self.data[s.0 as usize].indices.len()].to_vec();
                        bound.push(*x);
                        cod: inner,
                        dom,
                        FaceKind::Hypothesis
                        FieldDecl {
                        for (s, p) in &e.siblings {
                        for whole in [false, true] {
                        format!("{} ↦ {}", self.show_face(*face), self.show_term(value))
                        format!("{} ↦ {}", self.show_face(*face), self.show_term(value))
                        go(m, p, bound, out);
                        go(m, ty, bound, out);
                        go(m, value, bound, out);
                        go(m, value, bound, out);
                        if fields.contains(z) && self.ends_in(self.vars[z.0 as usize].ty, sort) =>
                        if let (false, Some(own)) = (as_a_type, head.pop_if(|_| !as_a_type)) {
                        index,
                        len,
                        let (fields, dims) = fields.split_at(tele.len().min(fields.len()));
                        let (motive, mut head) = (params + place(its), head.clone());
                        let (mut end, mut binders) = (ty, 0);
                        let (u, w, at) = (m.forced(u)?, m.forced(w)?, m.forced(family)?);
                        let (u, w, at) = (m.forced(u)?, m.forced(w)?, m.forced(ty)?);
                        let a = self.put(Node::Con(c, args[params..params + n].to_vec()));
                        let b = self.put(Node::Con(c, args[params + n..params + 2 * n].to_vec()));
                        let base = self.params_of_data(s, &ps);
                        let base = self.params_of_record(r, &ps);
                        let field = FieldId {
                        let level = level.max(self.data[s.0 as usize].level);
                        let level = level.max(self.data[s.0 as usize].level);
                        let map: Vec<(VarId, Val)> = dims.into_iter().zip(rs).collect();
                        let member = match self.node(end) {
                        let mut of = args.clone();
                        let mut out = Vec::new();
                        let mut walked = self.walk_along(&tele, &base, fields)?;
                        let n = self.cons[c.0 as usize].fields.len();
                        let place =
                        let recursive = member.map(|member| {
                        let signature = &self.data[s.0 as usize].signature;
                        let Some(its) = self.end_of(self.vars[tele[k].0 as usize].ty, s) else {
                        let sorts = self.data[s.0 as usize].signature.len();
                        let tele = self.cons[c.0 as usize].fields.clone();
                        let tele = self.records[r.0 as usize].fields.clone();
                        let ty = self.entry_type(&tele, &base, &args)?;
                        let ty = self.entry_type(&tele, &base, &fields[..k])?;
                        let ty = self.put(Node::Data(s, args[..params].to_vec(), Vec::new()));
                        let ty = self.vars[info.fields[k].0 as usize].ty;
                        let ty = Some(self.vars[z.0 as usize].ty);
                        m.conv(u, w, at)
                        m.conv(u, w, at)
                        m.motive_at(e, member, &args)
                        match (self.node(args[params + 1]), self.node(args[params + 2])) {
                        named.push(FieldId {
                        named.push(FieldId { rec: *rec, index });
                        names(m, *face, bound, out);
                        names(m, *face, bound, out);
                        Node::Pi { dom, .. } => Some(dom),
                        None => Ok(m.put(Node::Tuple(Vec::new()))),
                        of.drain(params + sorts..params + 2 * sorts);
                        of: TeleOf::Record(ty),
                        out
                        out.push(*x);
                        rec: NO_DECLARATION,
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(false);
                        return Ok(Neutrals::Differ);
                        return Ok(Neutrals::Differ);
                        return Ok(None);
                        return Ok(None);
                        self.put(Node::Tuple(listed))
                        self.put(Node::Unit(level))
                        self.sigma_field(&xs, &earlier)?,
                        self.sigma_field(&ys, &earlier)?,
                        self.sigma_value(listed)
                        self.walk_along(&tele, &base, &fields)?
                        Some(e) => m.elim_value(ElimNode {
                        Some(Node::Pi { dom, var, cod, .. }) => {
                        Some(self.prim_value(Prim::Below(level), s, of)?)
                        Some(self.put(Node::Data(prelude::ID, vec![ty, a], vec![b])))
                        Some(self.put(Node::Universe(level)))
                        Some(self.subst(family, &map)?)
                        SortOf::Kan(l) => level = level.max(l),
                        SortOf::Pretype => return Ok(SortOf::Pretype),
                        ty = self.vars[self.records[rec.0 as usize].fields[index].0 as usize].ty;
                        ty = types[index].1;
                        ty,
                        value: e.methods[k],
                        var: w,
                        walked
                        walked.extend_from_slice(dims);
                        while let Node::Pi { cod, .. } = self.node(end) {
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        })
                        }),
                        });
                        });
                        };
                        };
                        };
                    !names(self, found) && !its_type.is_some_and(|ty| names(self, ty));
                    "(({} : {}) → {})",
                    "(({} : 𝕀) → {} [ {} ])",
                    "17.5, tie (4): the walk and \"lives before\" disagree on {}",
                    && e.siblings.iter().zip(&f.siblings).all(|(a, b)| a.0 == b.0)
                    && e.siblings.len() == f.siblings.len()
                    && self.conv(a, a2, ty)?
                    && self.conv(b, b2, ty)?
                    && self.conv_along(&params, &[], &e.ps, &f.ps)?
                    && self.conv_neutral_or_not(e.scrutinee, f.scrutinee)?;
                    && self.conv_neutral_or_not(q, q2)?;
                    && self.conv_types(ty, ty2)?
                    &mut |m, _, part| m.image(e, hypotheses, part),
                    &mut |m, indices, part| match &at_member {
                    &mut |m, mut args, part| {
                    (d.params.clone(), d.indices.clone())
                    (d.params.clone(), d.indices.clone())
                    (d.params.clone(), d.indices.clone())
                    (r.fields.len(), r.params.clone())
                    (self.is_refl(last), self.node(args[params + 1]).clone())
                    (SortOf::Kan(a), SortOf::Kan(b)) => SortOf::Kan(a.max(b)),
                    );
                    ..
                    .collect(),
                    .collect(),
                    .collect(),
                    .collect(),
                    .collect(),
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .enumerate()
                    .enumerate()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|(a, z)| self.place_of(*a, Some(self.vars[z.0 as usize].ty), fields))
                    .map(|(face, value)| (*face, self.read_back(*value)))
                    .map(|(face, value)| (*face, self.read_back(*value)))
                    .map(|(face, value)| {
                    .map(|(face, value)| {
                    .map(|(index, (part, (_, ty)))| {
                    .map(|(index, (part, z))| {
                    .map(|(s, p)| (*s, self.read_back(*p)))
                    .map(|(x, ty)| (*x, self.read_back(*ty)))
                    .map(|body| self.put(Node::Lam(x, body)))
                    .map(|index| FieldId {
                    .map(|k| {
                    .siblings
                    .zip(tele)
                    .zip(tele)
                    .zip(types)
                    // (a path constructor's dimensions stand after its fields)
                    // `Type (κ ⊔ ℓ_Y)`
                    // at two constructors `NoConfusion ps R s t e` is R (9.6)
                    // what stands before the indices: ps and P̄, or ps, P̄ and F̄
                    _ => break,
                    _ => Dom::Term(dom),
                    _ => FaceKind::Composite,
                    _ => fields
                    _ => fields
                    _ => None,
                    _ => None,
                    _ => None,
                    _ => SortOf::Pretype,
                    a,
                    a: a2,
                    all(m, args, bound, out);
                    all(m, dims, bound, out);
                    all(m, indices, bound, out);
                    all(m, methods, bound, out);
                    all(m, ps, bound, out);
                    all(m, ts, bound, out);
                    args.push(self.probe(at));
                    args.push(self.probe(ty));
                    args[equations..].iter().find_map(|q| self.blocked(*q))
                    at.push(x_value);
                    b,
                    b: b2,
                    base,
                    base: base2,
                    bound.extend(dims);
                    bound.extend(dims);
                    bound.pop();
                    bound.pop();
                    bound.push(*x);
                    bound.push(*x);
                    bound.truncate(bound.len() - dims.len());
                    bound.truncate(bound.len() - dims.len());
                    bound.truncate(bound.len() - fields.len());
                    cod: cod2,
                    con,
                    continue;
                    declared: Some((rec, self.typed_along(&params, &[], &ps)?)),
                    dims,
                    dims,
                    dims: dims.clone(),
                    dims: dims2,
                    dims: info.dims.len(),
                    dom: dom2,
                    e.siblings.iter().find(|(t, _)| t == s).copied()
                    earlier.push(fa);
                    earlier.push(fa);
                    earlier.push(self.probe(ty));
                    earlier.push(self.probe(x));
                    entries.push(SegEntry::Cube(copies));
                    entries.push(SegEntry::Variable(copy));
                    f = self.app_value(f, a)?;
                    faces,
                    faces: faces2,
                    faces: faces2,
                    faces: info.faces.iter().map(|(_, _, kind)| *kind).collect(),
                    faces: rows,
                    faces: under,
                    false,
                    false,
                    family,
                    family,
                    family,
                    family: family2,
                    fields,
                    fields.push((x, ty));
                    fields.push(field);
                    fields.push(field);
                    fields: (0..len).map(|index| FieldId { rec, index }).collect(),
                    fields[k],
                    fields[k],
                    for (_, p) in siblings {
                    for (face, value) in faces {
                    for (face, value) in faces {
                    for (x, ty) in fields {
                    for _ in 0..tele.len() {
                    for k in 0..fields.len() {
                    go(m, body, bound, out);
                    go(m, body, bound, out);
                    go(m, cod, bound, out);
                    go(m, dom, bound, out);
                    go(m, e, bound, out);
                    go(m, f, bound, out);
                    go(m, family, bound, out);
                    go(m, motive, bound, out);
                    go(m, scrutinee, bound, out);
                    go(m, t, bound, out);
                    go(m, ty, bound, out);
                    go(m, ty, bound, out);
                    has_a_witness,
                    head = *f;
                    if !rs.iter().zip(&ss).all(|(r, s)| self.one_dimension(*r, *s)) =>
                    if !same {
                    if !same {
                    if !self.conv(e.methods[k], f.methods[k], ty)? {
                    if !self.conv(fa, fb, fty)? {
                    if !self.conv(fa, fb, fty)? {
                    if !self.conv_types(p1, p2)? {
                    if !self.conv_types(x, y)? {
                    if !self.faces_are_one(phi, psi) {
                    if !self.faces_are_one(phi, psi) {
                    if args.len() == self.arity(*prim, *s)) =>
                    if c != d {
                    if ours && !bound.contains(x) && !out.contains(x) {
                    indices,
                    indices: self.eval_all(indices)?,
                    indices: self.subst_all(&e.indices, map)?,
                    indices: self.typed_along(&indices, &base, &is)?,
                    len: 0,
                    len: fields.len(),
                    let (fa, fb) = (self.proj_value(a, k), self.proj_value(b, k));
                    let (fa, fb) = (self.proj_value(a, k), self.proj_value(b, k));
                    let (k, k_value) = self.generic("k", args[params]);
                    let (p1, p2) = (self.app_all(*p1, &args)?, self.app_all(*p2, &args)?);
                    let (phi, psi) = (self.face_under(phi, &map), self.face_under(psi, &map2));
                    let (rs, ss) = (xs.split_off(fields.len()), ys.split_off(fields.len()));
                    let (u, w) = (self.subst(u, &map)?, self.subst(w, &map2)?);
                    let (x, x_value) = self.generic("_", ty);
                    let (x, y) = (
                    let a = self.eval_term(a)?;
                    let as_a_type = matches!(prim, Prim::Below(_));
                    let at = self.put(Node::Data(*s, e.ps.clone(), args.clone()));
                    let base = self.params_of_data(*s, &e.ps);
                    let base = self.params_of_data(s, &args[..params]);
                    let base = self.params_of_data(s, &ps);
                    let body = self.app_all(k_value, &vec![refl; fields.len() + 1])?;
                    let copies = self.fresh_dims(&hints);
                    let copy = Bound::fresh(self, ty, Hint::Like(b.var));
                    let d = &self.data[s.0 as usize];
                    let d = &self.data[s.0 as usize];
                    let d = &self.data[sort.0 as usize];
                    let dimensions = rs.iter().zip(&ss).all(|(r, s)| self.one_dimension(*r, *s));
                    let equations = args.len() - self.cons[c.0 as usize].fields.len();
                    let fields = self.cons[c.0 as usize].fields.clone();
                    let fty = self.entry_type(&fields, &base, &earlier)?;
                    let fty = self.entry_type(&tele, &base, &fields)?;
                    let fty = self.sigma_field(&fields, &earlier)?;
                    let fty = self.sigma_field(&types, &fields)?;
                    let head =
                    let hints: Vec<Hint<M>> = dims.iter().map(|d| Hint::Like(d.0)).collect();
                    let mut args = Vec::new();
                    let mut listed = Vec::new();
                    let ours = m.vars[x.0 as usize].zone == Zone::Ours;
                    let pi = fty.map(|fty| self.node(fty).clone());
                    let r = &self.records[rec.0 as usize];
                    let refl = self.put(Node::Con(prelude::REFL, Vec::new()));
                    let same = self.under_each_disjunct(phi, &mut |m| {
                    let same = self.under_each_disjunct(phi, &mut |m| {
                    let Some(field) = self.the_element(fty)? else {
                    let Some(field) = self.the_element(fty)? else {
                    let tele = self.cons[c.0 as usize].fields.clone();
                    let tele = self.data[s.0 as usize].indices.clone();
                    let ty = self.entry_type(&tele, &base, &args)?;
                    let ty = self.entry_type(&tele, &base, &at)?;
                    let ty = self.method_type_value(&e, c)?;
                    let ty = self.method_type_value(&e, c)?;
                    let ty = self.motive_type_value(&e, *sort)?;
                    let ty = self.sigma_field(&fields, &earlier)?;
                    let ty = self.subst(b.ty, &puts)?;
                    level: *level,
                    level: e.level,
                    levels: Vec::new(),
                    match pi {
                    match self.sort(ty)? {
                    methods,
                    methods: self.eval_all(methods)?,
                    methods: self.subst_all(&e.methods, map)?,
                    motive,
                    motive,
                    motive: m2,
                    motive: self.eval_term(motive)?,
                    motive: self.subst(e.motive, map)?,
                    moved
                    name(x),
                    names(dims),
                    Neutrals::Differ
                    Node::Cofibrations => Dom::Cofibration(dom),
                    Node::Con(d, _) if head == value => FaceKind::Neighbor(*d),
                    Node::Ext { dims, family, .. } => {
                    Node::Interval => Dom::Dimension,
                    Node::Interval | Node::Cofibrations | Node::Proofs(_)
                    Node::Pi { var, cod, .. } => Some(self.subst(cod, &[(var, a)])?),
                    Node::Proofs(face) => Dom::Proof(dom, face),
                    Node::Record(rec, _) => {
                    Node::Sigma(types) => {
                    Node::Sub { ty, .. } => Some(ty),
                    Node::Var(z)
                    None => None,
                    of: TeleOf::Record(ty),
                    of: TeleOf::Record(ty),
                    Ok(dimensions && self.conv_along(&fields, &base, &xs, &ys)?)
                    others.push((*s, self.eval_term(p)?));
                    out.push((*x, self.eval_term(ty)?));
                    out.push((x, self.subst(ty, map)?));
                    panic!("no record type")
                    parts.push(Typed {
                    parts.push(Typed { value: *value, ty });
                    parts.push(Typed { value: a, ty: dom });
                    Prim::Ap(c) => format!("{sort}.ap_{}", self.cons[c.0 as usize].name),
                    Prim::Ap(c) => {
                    Prim::Below(_) => format!("{sort}.Below"),
                    Prim::Below(level) => {
                    Prim::BelowValue(_) => format!("{sort}.below"),
                    Prim::BelowValue(level) => {
                    Prim::NoConfusion(_) => format!("{sort}.no_confusion"),
                    Prim::NoConfusion(_) => {
                    Prim::RecBelow(_) => format!("{sort}.rec_below"),
                    Prim::RecBelow(_) => None,
                    ps,
                    ps: self.eval_all(ps)?,
                    ps: self.subst_all(&e.ps, map)?,
                    ps: self.typed_along(&params, &[], &ps)?,
                    puts.extend(dims.iter().zip(&copies).map(|(d, c)| (d.0, c.1)));
                    puts.push((b.var, copy.value));
                    q,
                    q: q2,
                    return head;
                    return Ok(false);
                    return Ok(false);
                    return Ok(false);
                    return Ok(false);
                    return Ok(false);
                    return Ok(false);
                    return Ok(false);
                    return Ok(if as_a_type && listed.is_empty() {
                    return Ok(Neutrals::Differ);
                    return Ok(Neutrals::Differ);
                    return Ok(Neutrals::Differ);
                    return Ok(Neutrals::Differ);
                    return Ok(Neutrals::Differ);
                    return Ok(Neutrals::Differ);
                    return Ok(None);
                    return Ok(None);
                    return Ok(None);
                    return Ok(None);
                    return Ok(self.put(Node::Con(prelude::REFL, Vec::new())));
                    return Ok(self.put(Node::Lam(k, body)));
                    return Ok(true);
                    return self.subst(value, &map);
                    rows.join(" | ")
                    rows.push((*face, self.eval_term(value)?));
                    rows.push((*face, self.eval_term(value)?));
                    scrutinee,
                    scrutinee: self.eval_term(scrutinee)?,
                    scrutinee: self.subst(e.scrutinee, map)?,
                    self.app_all(e.motive, &args)?,
                    self.app_all(f.motive, &args)?,
                    self.ext_app_value(a, &fresh)?,
                    self.ext_app_value(b, &fresh)?,
                    self.face_under(face, &map),
                    self.image(e, &hypotheses, value)?,
                    self.node(dom),
                    self.params_of_record(*r, ps),
                    self.proj_value(moved, j - d - 1)
                    self.put(Node::Lam(w, inner))
                    self.put(Node::Pi {
                    self.records[r.0 as usize].fields.clone(),
                    self.show(value)
                    self.show_term(cod)
                    self.show_term(dom),
                    self.show_term(family),
                    self.subst(cod, &[(var, z)])?,
                    self.subst(cod2, &[(var2, z)])?,
                    siblings,
                    siblings: others,
                    siblings: {
                    solved,
                    solved, parts[0], parts[1], parts[2], parts[3], parts[4], parts[5],
                    solved: s2,
                    Some((*s, e.motive))
                    Some(fty) => match *self.node(fty) {
                    Some(Node::Data(s, ps, _)) => {
                    Some(Node::Record(r, ps)) => {
                    sort,
                    sort: *sort,
                    sort: e.sort,
                    target: info
                    tele: Tele {
                    true,
                    ty,
                    ty,
                    ty,
                    ty,
                    ty,
                    ty: ty2,
                    ty: ty2,
                    under.push((self.face_under(face, &map), self.subst(value, &map)?));
                    under.push((self.face_under(face, map), self.subst(value, map)?));
                    unreachable!("just asked")
                    value: e.motive,
                    ValueHead::Component { of: x, path }
                    ValueHead::Variable(x)
                    var: var2,
                    yes,
                    z_value,
                    {
                    || !self.conv_along(&tele, &base, &e.indices, &f.indices)?
                    || any(&[e.motive, e.scrutinee])
                    || any(&e.indices)
                    || any(&e.methods)
                    || e.siblings.iter().any(|(_, p)| self.mentions(*p, xs))
                    || faces
                    || faces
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
                    } else if as_a_type {
                    } else {
                    })
                    })
                    })
                    })
                    })
                    })
                    })
                    });
                    });
                    })?;
                    })?;
                    },
                    },
                    },
                    },
                    },
                    };
                    };
                "a signature is declared before its constructors"
                "the level of {what}, which is {}",
                && let Some((_, value)) = faces.iter().find(|(face, _)| self.face_is_top(*face))
                &decl.indices[j..=j],
                (
                (face, value, kind)
                (faces.iter())
                (faces.iter())
                (i, self.var_value(i))
                (info.fields.clone(), self.params_of_data(info.sort, ps))
                (Node::Con(c, mut xs), Node::Con(d, mut ys)) => {
                (self.data[sort.0 as usize].params.clone(), Vec::new())
                )
                )
                )
                )
                ));
                );
                );
                );
                );
                );
                )?;
                )?;
                )?;
                *projections_only = false;
                *projections_only = false;
                *solved,
                ..
                ..
                .all(|(x, _)| self.vars[x.0 as usize].zone == Zone::Outer)
                .any(|j| self.mentions(self.vars[tele[j].0 as usize].ty, &tele[d..=d]));
                .clone()
                .cloned()
                .get(at.0 as usize)
                .iter()
                .unwrap_or_else(|| format!("p{}", at.0)),
                .words
                // The motives are compared at a fresh end and a fresh equation.
                // the motives, at fresh indices and a fresh scrutinee
                [*ty, *a, *motive, *base, *b, *q].map(|v| self.read_back(v)),
                _ => args.last().and_then(|last| self.blocked(*last)),
                _ => self.conv_neutral_or_not(a, b),
                _ => SortOf::Kan(0),
                _,
                _,
                a,
                a,
                a,
                a,
                any(&e.ps)
                applied(format!("elim_{}", self.data[sort.0 as usize].name), &args)
                args.extend(indices.iter().cloned());
                args.extend(methods.iter().cloned());
                args.extend(self.read_back_all(is));
                args.extend(siblings.iter().map(|(_, p)| p.clone()));
                args.push(a);
                args.push(m.probe(ty));
                args.push(motive.clone());
                args.push(scrutinee.clone());
                args.push(self.probe(at));
                assert_eq!(
                b,
                b,
                b,
                b,
                base,
                base,
                base,
                base,
                before,
                binders.push(h);
                c[d + 1]
                c[j] = if one {
                client,
                cod: Clo { var, body: cod },
                ConDecl {
                continue;
                d.params.len() + 2 * sorts + d.indices.len() + 1
                decl.cons.is_empty(),
                declared: None,
                declared: None,
                dims,
                dims,
                dims,
                dims.clone(),
                dims: xs, faces, ..
                dom: match *self.node(dom) {
                f
                faces,
                faces,
                faces,
                faces.push((
                false => decl.below,
                family,
                family,
                family: ty,
                fields
                fields: (0..fields.len())
                fields: Vec::new(),
                for ((phi, u), (psi, w)) in faces.into_iter().zip(faces2) {
                for ((phi, u), (psi, w)) in faces.into_iter().zip(faces2) {
                for ((s, p1), (_, p2)) in e.siblings.iter().zip(&f.siblings) {
                for (face, value) in faces {
                for (face, value) in faces {
                for (face, value) in faces {
                for (face, value) in faces {
                for (k, c) in self.listed_cons(&e).into_iter().enumerate() {
                for (k, c) in self.listed_cons(&e).into_iter().enumerate() {
                for (s, p) in siblings {
                for (sort, value) in &e.siblings {
                for (x, ty) in fields {
                for (x, ty) in fields {
                for _ in 0..fields.len() {
                for _ in 0..tele.len() {
                for _ in 0..tele.len() {
                for _ in 0..types.len() {
                for _ in 0..xs.len() {
                for _ in later.clone() {
                for a in args {
                for k in 0..fields.len() {
                for k in 0..fields.len() {
                format!(
                format!(
                format!("({} @ {})", self.show_term(e), dims.join(" "))
                format!("({} [ {} ])", self.show_term(ty), rows.join(" | "))
                format!("⟨{}⟩", fields.join(" , "))
                format!("⟪{}⟫", fields.join(" × "))
                found,
                go(m, &Term::Var(x), bound, out);
                go(m, t, bound, out);
                headed_by: None,
                hypotheses.push((z, h_value));
                if !no_term {
                if !same {
                if !same {
                if !self.conv(base, base2, base_ty)? {
                if !self.conv_along(&params, &[], &ps, &qs)? {
                if !self.conv_types(dom, dom2)? {
                if !self.conv_types(family, family2)? {
                if !self.conv_types(p1, p2)?
                if !self.conv_types(p1, p2)? {
                if *s == e.sort {
                if args.is_empty() {
                if args[params + 2 * fields..].iter().all(|q| self.is_refl(*q)) {
                if dims.len() != dims2.len() || faces.len() != faces2.len() {
                if faces.len() != faces2.len() || !self.conv_types(ty, ty2)? {
                if let (true, Node::Con(_, fields)) =
                if let Node::Con(c, fields) = self.node(last).clone() {
                if matches!(self.node(f), Node::Prim(prim @ Prim::NoConfusion(_), s, args)
                if p != q || s != t || !self.same_all(&xs, &ys)? {
                if s != t {
                if self.face_is_top(face) {
                if self.find_in(v, ty, part, part_ty, path)? {
                if xs.len() != ys.len() {
                indices,
                indices,
                indices: self.read_back_all(&e.indices),
                label: Label::empty(Form::Statement),
                let (a, b) = (self.out_value(a)?, self.out_value(b)?);
                let (c1, c2) = (
                let (dom, cod) = (self.eval_term(dom)?, self.eval_term(cod)?);
                let (dom, cod) = (self.subst(dom, map)?, self.subst_beneath(var, cod, map)?);
                let (dom, cod) = (self.walk(dom, None)?, self.walk(cod, None)?);
                let (e, dims) = (self.eval_term(e)?, self.eval_all(dims)?);
                let (e, dims) = (self.subst(e, map)?, self.subst_all(&dims, map)?);
                let (ea, eb) = (
                let (f, a) = (self.subst(f, map)?, self.subst(a, map)?);
                let (f, a) = (self.walk(f, None)?, self.walk(a, dom)?);
                let (fa, fb) = (self.app_value(a, z)?, self.app_value(b, z)?);
                let (family, family2) = (self.subst(family, &map)?, self.subst(family2, &map2)?);
                let (h, h_value) = self.generic(&format!("h_{name}"), hypothesis);
                let (len, params) = {
                let (map, _) = self.fresh_for(&dims);
                let (map, fresh) = self.fresh_for(&dims);
                let (map, fresh) = self.fresh_for(&dims);
                let (map, fresh) = self.fresh_for(&xs);
                let (mut level, mut earlier) = (0, Vec::new());
                let (p1, p2) = (
                let (p1, p2) = (self.app_value(motive, end)?, self.app_value(m2, end)?);
                let (p1, p2) = (self.app_value(p1, eq)?, self.app_value(p2, eq)?);
                let (params, indices) = {
                let (params, indices) = {
                let (params, indices) = {
                let (phi, psi) = (self.face_of(a), self.face_of(b));
                let (ps, is) = (self.subst_all(&ps, map)?, self.subst_all(&is, map)?);
                let (s, t) = (self.subst(s, &[(x, z)])?, self.subst(t, &[(y, z)])?);
                let (s, t) = (self.subst(s, &map)?, self.subst(t, &map2)?);
                let (w, w_value) = self.generic("w", dom);
                let (x, x_value) = self.generic("_", dom);
                let args = self.subst_all(&args, map)?;
                let at = self.put(Node::Data(e.sort, e.ps.clone(), args.clone()));
                let at_a = self.app_value(motive, a)?;
                let at_b = self.app_value(motive, b)?;
                let at_b = self.app_value(motive, b)?;
                let at_indices = self.app_all(e.motive, &e.indices)?;
                let at_indices = self.app_all(e.motive, &e.indices)?;
                let at_member = self.turned_to(&e, member);
                let base = self.params_of_data(e.sort, &e.ps);
                let base = self.params_of_data(s, &ps);
                let base = self.params_of_data(s, &ps);
                let base = self.params_of_data(sort, &ps);
                let base = self.params_of_record(r, &ps);
                let base = self.params_of_record(r, &ps);
                let base_ty = self.app_value(at_a, refl)?;
                let before = params + 2 * self.data[s.0 as usize].signature.len();
                let below = self.prim_value(Prim::BelowValue(level), s, args.clone())?;
                let body = self.eval_term(body)?;
                let body = self.eval_term(body)?;
                let body = self.subst(body, &map)?;
                let body = self.subst_beneath(x, body, map)?;
                let body = self.walk(body, None)?;
                let cod = self.subst(cod, &[(var, w_value)])?;
                let cod = self.subst(cod, &[(var, x_value)])?;
                let cod = self.subst(cod, &[(var, z)])?;
                let cod = self.subst(cod, &[(var, z)])?;
                let dims: Vec<String> = dims.iter().map(|r| self.show_term(r)).collect();
                let dom = match self.type_of_neutral(f)? {
                let e = ElimNode {
                let e = ElimNode {
                let end = self.probe(ty);
                let eq = self.probe(eq_ty);
                let eq_ty = self.type_of_neutral(q)?.unwrap_or(ty);
                let face = self.face_under(face, &map);
                let face = self.face_under(face, map);
                let face = self.face_under(face, map);
                let family = self.eval_term(family)?;
                let family = self.subst(family, &map)?;
                let family = self.subst(family, &map)?;
                let family = self.subst(family, &map)?;
                let field = self.cons[c.0 as usize].fields[k];
                let field = self.records[f.rec.0 as usize].fields[f.index];
                let fields = (0..info.fields.len())
                let fields = match ty_node {
                let fields = match ty_node {
                let fields = self.cons[c.0 as usize].fields.len();
                let fields = self.eval_all(fields)?;
                let fields = self.eval_all(fields)?;
                let fields = self.records[r.0 as usize].fields.clone();
                let fields = self.subst_all(&fields, map)?;
                let fields = self.subst_all(&fields, map)?;
                let fields: Vec<String> = fields.iter().map(|(_, ty)| self.show_term(ty)).collect();
                let fields: Vec<String> = fields.iter().map(|f| self.show_term(f)).collect();
                let has_a_witness =
                let head = Rc::new(Term::Derived(*s, *prim));
                let hypothesis = self.over_a_field(
                let hypothesis = self.over_a_field(
                let hypothesis = self.over_a_field(
                let i = self.new_var(&name, interval, Zone::Ours);
                let index = self.data[s.0 as usize].indices[k];
                let info = &self.cons[con.0 as usize];
                let info = &self.cons[con.0 as usize];
                let inner = self.over_a_field(part, cod, at_the_end, as_a_type)?;
                let is = ps.split_off(self.data[s.0 as usize].params.len());
                let is = self.walk_along(&indices, &base, &is)?;
                let kind = match self.node(head) {
                let m = self.blocked(ty).expect("just asked");
                let map = Model::but_for(map, &dims);
                let map = Model::but_for(map, &dims);
                let map2: Vec<(VarId, Val)> = dims2.into_iter().zip(fresh).collect();
                let map2: Vec<(VarId, Val)> = ys.into_iter().zip(fresh).collect();
                let more = self.as_a_substitution(one);
                let mut args = args.clone();
                let mut args = ps.clone();
                let mut args = self.read_back_all(ps);
                let mut args = Vec::new();
                let mut earlier = Vec::new();
                let mut earlier = Vec::new();
                let mut earlier = Vec::new();
                let mut f = self.eval_term(f)?;
                let mut fields = Vec::new();
                let mut fields = Vec::new();
                let mut fields = Vec::new();
                let mut head = value;
                let mut nth = 0;
                let mut others = Vec::new();
                let mut out = Vec::new();
                let mut out = Vec::new();
                let mut ps = self.eval_all(args)?;
                let mut rows = Vec::new();
                let mut rows = Vec::new();
                let mut to = args[before..].to_vec();
                let mut under = Vec::new();
                let mut under = Vec::new();
                let name = self.name_for(*hint, "i");
                let names = |m: &Model, v| m.mentions(v, &Model::vars_of(from));
                let no_term = matches!(
                let Node::Pi { dom, .. } = *self.node(fty) else {
                let Node::Prim(_, s, args) = self.node(f) else {
                let Node::Record(r, ps) = self.node(*ty) else {
                let ours = std::mem::take(&mut self.alive);
                let p = self.eval_all(parts)?;
                let p = self.eval_term(p)?;
                let p = self.subst(p, map)?;
                let p = self.walk(p, None)?;
                let params = self.data[e.sort.0 as usize].params.clone();
                let params = self.data[s.0 as usize].params.len();
                let params = self.records[r.0 as usize].params.clone();
                let params = self.records[r.0 as usize].params.clone();
                let part = self.app_value(part, w_value)?;
                let part = self.proj_value(at, k);
                let parts = self.subst_all(&[ty, a, motive, base, b, q], map)?;
                let places = args
                let places = parts
                let places = parts
                let print = self.show_term(t);
                let ps = self.eval_all(ps)?;
                let ps = self.subst_all(&ps, map)?;
                let ps = self.walk_along(&params, &[], &ps)?;
                let ps = self.walk_along(&params, &[], &ps)?;
                let refl = self.put(Node::Con(prelude::REFL, Vec::new()));
                let rows: Vec<String> = (faces.iter())
                let rows: Vec<String> = (faces.iter())
                let same = e.sort == f.sort
                let same = solved == s2
                let Some(fty) = self.type_of_neutral(f)? else {
                let Some(head) = self.inert_spine(e.scrutinee, parts, projections_only)? else {
                let Some(head) = self.inert_spine(f, parts, projections_only)? else {
                let Some(part_ty) = self.field_type_at(at_ty, at, k)? else {
                let sort = &self.data[s.0 as usize].name;
                let step = args[before - 1];
                let tele = &self.cons[c.0 as usize].fields;
                let tele = &self.records[rec.0 as usize].fields;
                let tele = self.data[e.sort.0 as usize].indices.clone();
                let tele = self.records[r.0 as usize].fields.clone();
                let term = f(self, &leaf);
                let ty = m.entry_type(&tele, &base, &args)?;
                let ty = self.entry_type(&tele, &base, &fields[..k])?;
                let ty = self.eval_term(ty)?;
                let ty = self.motive_type_value(&e, e.sort)?;
                let ty = self.subst(ty, map)?;
                let v = self.eval_term(t)?;
                let v = self.subst(v, map)?;
                let value = self.subst(value, &map)?;
                let x = self.eval_term(t)?;
                let x = self.subst(x, map)?;
                let z = self.probe(dom);
                let z = self.probe(dom);
                let z = self.probe(dom);
                let z = self.probe(self.vars[x.0 as usize].ty);
                level,
                level,
                level: e.level,
                list: Vec::new(),
                map.iter().filter(|(x, _)| *x != binder).copied().collect();
                match (self.sort(dom)?, self.sort(cod)?) {
                match prim {
                match prim {
                match self.node(ty) {
                methods,
                methods,
                methods: self.read_back_all(&e.methods),
                motive,
                motive,
                motive,
                motive,
                motive,
                motive,
                motive: self.read_back(e.motive),
                names: self.names_among(v, fields),
                Neutrals::Convert(_)
                Neutrals::Convert(_) => Neutrals::Convert(self.type_of_neutral(a)?),
                Neutrals::Convert(_) => Neutrals::Convert(self.type_of_neutral(a)?),
                Neutrals::Convert(fty) => {
                Neutrals::Convert(self.type_of_neutral(a)?)
                Neutrals::Convert(Some(pty)) => Neutrals::Convert(self.field_type_at(pty, p, i)?),
                Neutrals::Convert(Some(self.app_value(at_b, q)?))
                Neutrals::Convert(Some(self.app_value(at_indices, e.scrutinee)?))
                Neutrals::Convert(Some(self.vars[x.0 as usize].ty))
                Neutrals::Differ => Neutrals::Differ,
                Neutrals::Differ => Neutrals::Differ,
                Neutrals::Differ => Neutrals::Differ,
                Node::Ext {
                Node::Ext {
                Node::J {
                Node::J {
                Node::Lam(..)
                Node::Pi {
                Node::Pi { .. }
                Node::Pi { dom, var, cod },
                Node::Sub {
                Node::Sub { ty, faces },
                None => 1_000_000,
                None => Neutrals::Differ,
                None => None,
                None => None,
                None => None,
                None => None,
                None => TypeHead::Stuck,
                Ok(if as_a_type {
                Ok(r == t && self.conv_along(&params, &[], &ps, &qs)?)
                Ok(self.faces_are_one(phi, psi))
                Ok(true)
                Ok(true)
                Ok(true)
                Ok(true)
                Ok(true)
                Ok(true)
                Open::ClosedByShape(ClosedBy::Index)
                Open::ClosedByShape(ClosedBy::PathConstructor)
                Open::Open
                other => other,
                part: value,
                parts.push(Typed {
                path.pop();
                path.push(FieldId { rec: r, index: k });
                Place::Con(*c, places)
                Place::Record(places)
                Place::Record(places)
                Prim::Ap(c) => {
                ps,
                ps,
                ps: self.read_back_all(&e.ps),
                q,
                q,
                q,
                q,
                Rc::new(Term::Lam(self.generic("_", Val(0)).0, t))
                return head;
                return Ok(*value);
                return Ok(false);
                return Ok(false);
                return Ok(false);
                return Ok(if path.is_empty() {
                return Ok(ValueHead::Con { con, fields });
                return Ok(ValueHead::Other);
                return self.app_all(step, &to);
                return self.halt(Halt::Waits(m));
                return self.sort(family);
                return self.subst(value, &map);
                rows.push((face, self.subst(value, &map)?));
                scrutinee,
                scrutinee,
                scrutinee: self.read_back(e.scrutinee),
                SegEntry::Cube(dims) => dims.iter().map(|d| d.0).collect(),
                SegEntry::Cube(dims) => {
                SegEntry::Variable(b) => vec![b.var],
                SegEntry::Variable(b) => {
                self.alive = self.shelved.pop().expect("pushed above");
                self.alive.push(i);
                self.app_value(f, a)?
                self.app_value(f, a)?
                self.con_at(*c, fields)?
                self.con_at(c, fields)?
                self.conv(a, b, ty)
                self.conv(ea, eb, family)
                self.conv(fa, fb, cod)
                self.conv_along(&indices, &base, &is, &js)
                self.conv_types(c1, c2)
                self.data[sort.0 as usize].indices.clone(),
                self.elim_value(e)?
                self.elim_value(e)?
                self.entry_type(&tele, &base, &at)?
                self.ext_app_value(e, &dims)?
                self.ext_app_value(e, &dims)?
                self.j_value(
                self.j_value(*solved, p[0], p[1], p[2], p[3], p[4], p[5])
                self.mentions(*family, xs)
                self.mentions(*ty, xs)
                self.out_value(x)?
                self.out_value(x)?
                self.params_of_data(*sort, ps),
                self.prim_value(prim, s, args)
                self.prim_value(prim, s, args)?
                self.proj_value(p, *k)
                self.proj_value(p, k)
                self.proj_value(p, k)
                self.put(Node::Cof(face))
                self.put(Node::Con(c, fields))
                self.put(Node::Data(*s, ps, is))
                self.put(Node::Data(s, ps, is))
                self.put(Node::Data(s, ps, is))
                self.put(Node::Ext {
                self.put(Node::Ext {
                self.put(Node::ExtLam(dims, body))
                self.put(Node::ExtLam(dims.clone(), body))
                self.put(Node::InS(v))
                self.put(Node::InS(v))
                self.put(Node::Lam(*x, body))
                self.put(Node::Lam(x, body))
                self.put(Node::Lam(x, body))
                self.put(Node::Opaque(print.into()))
                self.put(Node::Pi { dom, var, cod })
                self.put(Node::Pi { dom, var, cod })
                self.put(Node::Pi { dom, var: *x, cod })
                self.put(Node::Proofs(face))
                self.put(Node::Record(*r, ps))
                self.put(Node::Record(r, ps))
                self.put(Node::Record(r, ps))
                self.put(Node::Sigma(fields))
                self.put(Node::Sigma(out))
                self.put(Node::Sigma(out))
                self.put(Node::Sub { ty, faces: rows })
                self.put(Node::Sub { ty, faces: under })
                self.put(Node::Tuple(c[d + 1..].to_vec()))
                self.put(Node::Tuple(fields))
                self.put(Node::Tuple(fields))
                self.put(Node::Tuple(fields))
                self.read_back(*family),
                self.read_back(*ty),
                self.restrict(more)?;
                self.same(s, t)
                self.same(s, t)
                self.shelved.push(ours);
                self.show(ty)
                self.the_element(cod)?
                self.vars[decl.indices[k].0 as usize].ty,
                self.vars[field.0 as usize].name.clone()
                self.vars[field.0 as usize].name.clone()
                self.vars[index.0 as usize].name.clone()
                siblings,
                siblings,
                siblings: e
                solved,
                solved,
                solved,
                Some(_) => 50_000_000,
                Some(args[self.data[s.0 as usize].params.len()])
                Some(ety) => match self.node(ety).clone() {
                Some(fty) => match *self.node(fty) {
                Some(head)
                Some(head)
                Some(m) => return self.halt(Halt::Waits(m)),
                Some(m) => return self.halt(Halt::Waits(m)),
                Some(Node::Universe(l)) => SortOf::Kan(l),
                Some(pty) => self.field_type_at(pty, p, k)?,
                Some(self.app_value(at_b, q)?)
                Some(self.app_value(at_indices, e.scrutinee)?)
                Some(self.put(Node::Tuple(fields)))
                Some(self.put(Node::Tuple(fields)))
                Some(xty) => match *self.node(xty) {
                sort,
                sort,
                sort: e.sort,
                SortOf::Kan(level)
                tele: Tele {
                tele: Tele {
                term
                term = self.app_value(term, hypothesis)?;
                term = self.app_value(term, hypothesis)?;
                Term::App(f, args) => {
                Term::App(head, self.read_back_all(args))
                Term::Ascribe(ty, t) => {
                Term::Cof(face) | Term::Proofs(face) => names(m, *face, bound, out),
                Term::Data(*s, args)
                Term::Data(_, ts) | Term::Record(_, ts) | Term::Con(_, ts) | Term::Tuple(ts) => {
                Term::Elim {
                Term::Ext(dims, family, faces) => {
                Term::ExtApp(e, dims) => {
                Term::ExtLam(dims, body) => {
                Term::InS(t) | Term::OutS(t) => go(m, t, bound, out),
                Term::Interval | Term::Dim(_) | Term::Cofibrations | Term::Proof => {}
                Term::J(_, parts) => all(m, parts, bound, out),
                Term::Lam(x, body) => {
                Term::Pi(*var, self.read_back(*dom), self.read_back(*cod))
                Term::Pi(x, dom, cod) => {
                Term::Proj(p, _) => go(m, p, bound, out),
                Term::Refl
                Term::Sigma(fields) => {
                Term::Sub(ty, faces) => {
                Term::Var(x) => {
                to.push(below);
                true => Open::ClosedByShape(ClosedBy::Mutual),
                ty,
                ty,
                ty,
                ty,
                ty,
                ty: ty.unwrap_or(value),
                TypeHead::Data {
                TypeHead::Record {
                value,
                value,
                value: values[k],
                while let Node::App(f, _) = self.node(head) {
                {
                {
                {
                | Node::Cof(_)
                | Node::Cofibrations
                | Node::Con(..)
                | Node::Data(..)
                | Node::Ext { .. }
                | Node::ExtLam(..)
                | Node::InS(_),
                | Node::Interval
                | Node::Pretype
                | Node::Proofs(_)
                | Node::Record(..)
                | Node::Sigma(_)
                | Node::Sub { .. },
                | Node::Tuple(_)
                | Node::Unit(_)
                | Node::Universe(_)
                | Term::Body(_) => {}
                | Term::Derived(..)
                | Term::Meta(_)
                | Term::Named(_)
                | Term::Pretype
                | Term::Unit(_)
                | Term::Universe(_)
                |m: &Model, r: &Val| matches!(m.node(*r), Node::Var(i) if m.alive.contains(i));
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
                }
                }
                }
                }
                }
                } => {
                } else {
                } else {
                } else {
                } else {
                })
                })
                })
                });
                });
                },
                },
                },
                },
                },
                },
                },
                },
                },
                },
                },
                },
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
                };
            "a term that is to be shared names a binder of the crate's that nothing above it binds"
            && let Node::Ext {
            && let Node::Sigma(fields) = self.node(ty).clone()
            && let Ok(SortOf::Kan(found)) = self.sort(ty)
            && let Some((_, h)) = hypotheses.iter().find(|(field, _)| *field == z)
            && let Some(element) = self.the_element(ty)?
            && let Some(k) = fields.iter().position(|f| f == x)
            (
            (
            (
            (
            (
            (
            (decl.cons.iter()).any(|c| !self.cons[c.0 as usize].dims.is_empty());
            (info.dims.clone(), info.faces.clone())
            (info.fields.clone(), info.target.clone())
            (info.sort, info.fields.clone())
            (info.sort, info.fields.clone())
            (Node::App(f, x), Node::App(g, y)) => match self.conv_neutrals(f, g)? {
            (Node::Cof(phi), Node::Cof(psi)) => Ok(self.faces_are_one(phi, psi)),
            (Node::Con(c, args), _) => {
            (Node::Con(c, xs), Node::Con(d, ys)) if c == d => self.same_all(&xs, &ys),
            (Node::Data(s, ps, is), Node::Data(t, qs, js)) => {
            (Node::Dim(a), Node::Dim(b)) => a == b,
            (Node::Dim(r), Node::Dim(s)) if r == s => Neutrals::Convert(None),
            (Node::Elim(e), Node::Elim(f)) => {
            (Node::ExtApp(e, rs), Node::ExtApp(f, ss)) => match self.conv_neutrals(e, f)? {
            (Node::ExtLam(xs, s), Node::ExtLam(ys, t)) if xs.len() == ys.len() => {
            (Node::InS(x), Node::InS(y)) => self.same(x, y),
            (Node::Lam(x, s), Node::Lam(y, t)) => {
            (Node::Meta(m), _) | (_, Node::Meta(m)) => return self.halt(Halt::Waits(m)),
            (Node::Meta(m), _) | (_, Node::Meta(m)) => self.halt(Halt::Waits(m)),
            (Node::Opaque(x), Node::Opaque(y)) if x == y => Neutrals::Convert(None),
            (Node::OutS(x), Node::OutS(y)) => match self.conv_neutrals(x, y)? {
            (Node::Pretype, Node::Pretype)
            (Node::Prim(p, s, xs), Node::Prim(q, t, ys)) => {
            (Node::Proj(p, i), Node::Proj(q, j)) if i == j => match self.conv_neutrals(p, q)? {
            (Node::Proof, Node::Proof) => Neutrals::Convert(None),
            (Node::Proofs(phi), Node::Proofs(psi)) => Ok(self.faces_are_one(phi, psi)),
            (Node::Record(r, ps), Node::Record(t, qs)) => {
            (Node::Sigma(xs), Node::Sigma(ys)) => {
            (Node::Tuple(parts), Some(Node::Record(rec, _))) => {
            (Node::Tuple(parts), Some(Node::Sigma(types))) => {
            (Node::Tuple(xs), Node::Tuple(ys)) => self.same_all(&xs, &ys),
            (Node::Universe(l), Node::Universe(k)) | (Node::Unit(l), Node::Unit(k)) => Ok(l == k),
            (Node::Var(i), Node::Var(j)) => i == j,
            (Node::Var(x), Node::Var(y)) if x == y => {
            (self.node(v.value).clone(), self.node(v.ty).clone())
            )
            ) => Ok(false),
            ) => self.conv_types(a, b),
            ) => {
            ) => {
            ) => {
            ) => {
            ),
            ),
            ),
            ),
            ),
            );
            );
            ..
            ..e.clone()
            .any(|c| !self.cons[c.0 as usize].dims.is_empty());
            .bodies
            .cloned()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .cons
            .copied()
            .copied()
            .copied()
            .filter(|s| **s != member)
            .filter(|s| **s == e.sort || e.siblings.iter().any(|(t, _)| t == *s))
            .filter_map(|s| {
            .find(|(id, _)| *id == leaf.clause)
            .flat_map(|e| match e {
            .flat_map(|s| &self.data[s.0 as usize].cons)
            .flat_map(|s| self.data[s.0 as usize].cons.iter().copied())
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .last()
            .map(|&con| {
            .map(|(_, f)| f.clone())
            .map(|(face, value)| {
            .map(|_| self.generic("y", nothing).0)
            .map(|f| f.0)
            .map(|hint| {
            .map(|ours| std::mem::replace(&mut self.alive, ours));
            .map(|ty| (self.generic("_", nothing).0, ty))
            .map(|ty| (self.generic("_", ty).0, ty))
            .params
            .params
            .shelved
            .zip(args.iter().copied())
            .zip(earlier.iter().copied())
            .zip(ps.iter().copied())
            .zip(ps.iter().copied())
            // "an `Id T a b` has T's level" (9.5)
            // "No is given only if it fails whatever ?m is solved by" (16.2).
            // (`ANTT_MODEL_STATES=1 cargo test` runs every test of the crate with each clause stated.)
            // (A binder's own variable can stand in the map: `lam` abstracts a variable of Δ. Beneath
            // (a stated clause costs steps of its own: see `states` below)
            // (a test that compiles a function which it made by hand)
            // (The kernel compares boundaries extensionally; the model's are written in one order.)
            // (the model's walk does not say where it ended: the whole value, and no head)
            // 2.3: `pathcon` only where each dimension IS a dimension variable of Δ
            // `Y.no_confusion ps R (c ā) (c b̄) e : (… → R) → R` (9.6): the model does not spell that type, and knows
            // A body is outside the match: to what is elaborated there, a local `elim` say, the
            // A function from or into a pretype is at a pretype (15.1).
            // a record's value, its fields named by the declared type of the place
            // a row for each face that can hold here
            // A type that is stuck on a variable is a Kan type (15.1).
            // a × type stands at the join of its fields' levels
            // an extension type stands where its family does
            // match's own binders are of Γ⁺ (section 12).
            // P = λ y. the later fields as ONE type, at s̄ before d and y at d
            // the binder it is bound, and is not replaced.)
            // The families at fresh dimensions; the boundaries face by face, in order, each value under its face.
            // the path's fields are named by the records that the field's declared type runs through
            // Two stuck eliminators convert only if their motives, methods and spines do (1.2).
            // what it gives: so that a stuck one at an extension type R meets R's boundary
            // What the model does not compute stands for itself, by its print.
            // η: two elements of a subtype convert if they do beneath
            // η: two elements of an extension type convert if they do at fresh dimensions
            [] => Ok(false),
            [one] => {
            _ => false,
            _ => match self.blocked(a).or(self.blocked(b)) {
            _ => match self.blocked(ty) {
            _ => match self.type_of_neutral(ty)?.map(|u| self.node(u).clone()) {
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => Ok(self.put(Node::App(f, a))),
            _ => panic!("a cofibration is a face or a variable"),
            _ => panic!("a disjunction is handed over disjunct by disjunct (14.9)"),
            _ => panic!("a recursive field's type ends in a data type"),
            _ => Place::Other {
            _ => self.conv_neutral_or_not(a, b),
            _ => self.conv_neutral_or_not(a, b),
            _ => self.conv_neutral_or_not(a, b),
            _ => self.put(Node::J {
            _ => self.put(Node::Proj(p, k)),
            _ => Term::Var(x),
            _ => v,
            _ if self.blocked(ty).is_some() => {
            against: reading.against,
            alive: Vec::new(),
            along_the_spine: parts,
            arena: Vec::new(),
            args.push(m.probe(at));
            args.push(y_value);
            assert!(
            assert_eq!(
            at = *p;
            at.push(y_value);
            at_the_head,
            below: match paths_in_the_signature && decl.signature.len() > 1 {
            below: Open::Open,
            binders.push(y);
            binders.push(z);
            blanks: Vec::new(),
            bodies: Vec::new(),
            boundary: Vec::new(),
            clause: reading.clause,
            con,
            con: c,
            cons,
            cons: Vec::new(),
            cons: Vec::new(),
            copies: Segment { entries },
            covers: Vec::new(),
            data: Vec::new(),
            decl.signature = sorts.to_vec();
            Derived::Ap(c) => Prim::Ap(c),
            Derived::Below => Prim::Below(level),
            Derived::NoConfusion | Derived::NoConfusionAt(_) => Prim::NoConfusion(level),
            Derived::RecBelow => Prim::RecBelow(level),
            dims,
            dims.iter().copied().zip(fresh.iter().copied()).collect(),
            dims.push(j);
            dims: self.cons[c.0 as usize].dims.len(),
            dims: Vec::new(),
            dims: xs,
            Err(_) => self.halted = stopped_before,
            Err(_) => self.put(Node::Con(con, fields)),
            f
            f = self.app_value(f, *a)?;
            faces,
            faces,
            faces: rows,
            faces: Vec::new(),
            faces: Vec::new(),
            family,
            family,
            family: self.subst(family, &map)?,
            fields,
            fields,
            fields.extend(dims.into_iter().map(|value| Typed { value, ty }));
            fields.push((x, ty));
            fields.push(j_value);
            fields.push(z_value);
            fields: Tele { of, len },
            for (face, value) in faces {
            for (face, value, _) in declared_faces {
            for _ in 0..tele.len() {
            for index in path.into_iter().rev() {
            for j in later {
            for k in 0..len {
            for t in ts {
            for x in m.face_names(face) {
            format!("({head} {})", args.join(" "))
            format!("{name}#{}", x.0)
            fresh,
            fuel: match std::env::var_os("ANTT_MODEL_STATES") {
            halted: None,
            head = f;
            Hint::Below => "H".to_owned(),
            Hint::Binder(clo) => self.vars[clo.var.0 as usize].name.clone(),
            Hint::Coherence => "α".to_owned(),
            Hint::Component(f) => {
            Hint::Component(f) if f.rec == NO_DECLARATION => format!("c{}", f.index),
            Hint::Eliminator => "elim".to_owned(),
            Hint::Equation => "q".to_owned(),
            Hint::Field(c, k) => {
            Hint::Index(s, k) => {
            Hint::Like(x) | Hint::Hypothesis(x) => format!("{}'", self.vars[x.0 as usize].name),
            Hint::Nothing => plain.to_owned(),
            Hint::Pattern(at, ..) => self
            if !answer? {
            if !depended_on {
            if !dims.iter().all(|r| of_delta(self, r)) {
            if !self.conv(xs[k], ys[k], ty)? {
            if !self.face_is_bottom(face) {
            if !self.same(*x, *y)? {
            if args.is_empty() {
            if dims.is_empty() {
            if let Node::Sub { faces, .. } = self.node(ty).clone()
            if let Some(member) = self.end_of(self.vars[tele[k].0 as usize].ty, e.sort) {
            if let Some(member) = self.end_of(self.vars[tele[k].0 as usize].ty, own) {
            if self.ends_in(self.vars[tele[k].0 as usize].ty, own) {
            if self.face_is_top(face) {
            if self.find_in(v.value, v.ty, at, at_ty, &mut path)? {
            implicit,
            in_type_zero: decl.level == 0,
            indices,
            indices,
            indices,
            indices: decl.indices.len(),
            left_out: Vec::new(),
            let (at, at_ty) = (self.var_value(x), self.vars[x.0 as usize].ty);
            let (end, q) = (m.probe(ty), m.probe(ty));
            let (j, j_value) = self.generic(&name, interval);
            let (ps, motive) = (m.eval_all(&head.ps)?, m.eval_term(&head.motive)?);
            let (ty, motive) = (m.eval_term(&ty)?, m.eval_term(&motive)?);
            let (ty, value) = (self.var(y), self.var(y));
            let (x, x_value) = self.generic("_", ty);
            let (y, y_value) = self.generic("y", ty_d);
            let (y, y_value) = self.generic(&name, ty);
            let (z, z_value) = self.generic(&name, ty);
            let answer = self.restrict(more).and_then(|()| f(self));
            let args: Vec<String> = args.iter().map(|a| self.show_term(a)).collect();
            let at = m.data_value(head.sort, ps, args.clone());
            let base = m.params_of_data(head.sort, &ps);
            let base = self.params_of_data(s, &ps);
            let before = self.restricted.clone();
            let decl = &mut self.data[s.0 as usize];
            let depended_on = later
            let dims = fields.split_off(tele.len());
            let dom = self.vars[var.0 as usize].ty;
            let dom = self.vars[var.0 as usize].ty;
            let earlier: Vec<Val> = (0..k).map(|i| self.proj_value(p, i)).collect();
            let face = self.face_under(face, &map);
            let face = self.face_under(face, &map);
            let family = self.lam_value(y, tail_ty);
            let info = &self.cons[c.0 as usize];
            let info = &self.cons[c.0 as usize];
            let info = &self.cons[con.0 as usize];
            let info = &self.cons[con.0 as usize];
            let later = d + 1..n;
            let map: Vec<(VarId, Val)> = xs.into_iter().zip(dims.iter().copied()).collect();
            let map: Vec<(VarId, Val)> = xs.into_iter().zip(dims.iter().copied()).collect();
            let more = self.as_a_substitution(&disjunct);
            let moved = self.tr_value(ty_d, s[d], family, c[d], earlier[d], tail)?;
            let mut args = Vec::new();
            let mut at = s[..d].to_vec();
            let mut faces = Vec::new();
            let mut fields = self.typed_along(&tele, &base, &fields)?;
            let mut named = Vec::new();
            let mut path = Vec::new();
            let mut ty = self.vars[x.0 as usize].ty;
            let name = self.vars[i.0 as usize].name.clone();
            let name = self.vars[tele[k].0 as usize].name.clone();
            let name = self.vars[y.0 as usize].name.clone();
            let of_delta =
            let one = later.len() == 1;
            let print = format!("(the image of {})", m.show(v));
            let rest: Vec<(VarId, Val)> =
            let tail = if one {
            let tail_ty = if one {
            let tele = m.data[head.sort.0 as usize].indices.clone();
            let tele = self.cons[con.0 as usize].fields.clone();
            let ty = self.entry_type(&tele, &base, &args)?;
            let ty = self.entry_type(&tele, &base, &fields)?;
            let ty = self.entry_type(&tele, &base, &fields[..k])?;
            let ty = self.entry_type(tele, base, &values[..k])?;
            let ty = self.entry_type(tele, base, &vs[..k])?;
            let ty = self.entry_type(tele, base, &xs[..k])?;
            let ty = self.forced(ty)?;
            let ty = self.interval();
            let ty = self.tele_type(tele, &values)?;
            let ty_d = self.entry_type(&tele, &base, &s[..d])?;
            let value = Typed {
            level,
            level,
            level: head.motive_level,
            level: head.motive_level,
            levels: lv.to_vec(),
            live: reading.lambda,
            m.app_all(motive, &[end, q])
            m.app_all(motive, &args)
            map.push((*i, j_value));
            match entry {
            match t {
            methods,
            methods,
            motive,
            motive: head.motive.clone(),
            motive: self.eval_term(&head.motive)?,
            name.clone()
            name: name.to_owned(),
            name: name.to_owned(),
            name: name.to_owned(),
            name: name.to_owned(),
            names: reading.names,
            no_confusion: if paths_in_the_signature {
            Node::App(f, _)
            Node::App(f, _) => self.blocked(*f),
            Node::App(f, a) => any(&[*f, *a]),
            Node::App(f, a) => match self.type_of_neutral(f)? {
            Node::App(f, a) => Term::App(self.read_back(*f), vec![self.read_back(*a)]),
            Node::App(f, a) => {
            Node::App(f, a) => {
            Node::App(f, a) => {
            Node::Cof(face) => face,
            Node::Cof(face) => Term::Cof(*face),
            Node::Cof(face) => {
            Node::Cof(face) | Node::Proofs(face) => named(*face),
            Node::Cofibrations => Term::Cofibrations,
            Node::Cofibrations => {
            Node::Con(..) => base,
            Node::Con(_, fields)
            Node::Con(c, fields) => Term::Con(*c, self.read_back_all(fields)),
            Node::Con(c, fields) => {
            Node::Con(c, fields) => {
            Node::Data(_, _, indices) => at_the_end(self, indices, part),
            Node::Data(_, ps, is) => any(ps) || any(is),
            Node::Data(prelude::ID, ps, _) => return self.sort(ps[0]),
            Node::Data(s, ..) => SortOf::Kan(self.data[s.0 as usize].level),
            Node::Data(s, ..) if self.data[sort.0 as usize].signature.contains(s) => Some(*s),
            Node::Data(s, ps, _) => match (self.node(a).clone(), self.node(b).clone()) {
            Node::Data(s, ps, is) => {
            Node::Data(s, ps, is) => {
            Node::Data(s, ps, is) => {
            Node::Data(sort, ps, is) => {
            Node::Dim(end) => Term::Dim(*end),
            Node::Elim(e) => self.blocked(e.scrutinee),
            Node::Elim(e) => Term::Elim {
            Node::Elim(e) => {
            Node::Elim(e) => {
            Node::Elim(e) => {
            Node::Elim(e) => {
            Node::Ext {
            Node::Ext {
            Node::Ext { dims, .. } => TypeHead::Ext { dims: dims.len() },
            Node::Ext { dims, family, .. } => {
            Node::Ext { dims, family, .. } => {
            Node::Ext { family, faces, .. } => {
            Node::ExtApp(e, dims) => self.mentions(*e, xs) || any(dims),
            Node::ExtApp(e, dims) => Term::ExtApp(self.read_back(*e), self.read_back_all(dims)),
            Node::ExtApp(e, dims) => {
            Node::ExtApp(e, rs) => match self.type_of_neutral(e)? {
            Node::ExtLam(_, body) | Node::InS(body) | Node::OutS(body) => self.mentions(*body, xs),
            Node::ExtLam(dims, body) => Term::ExtLam(dims.clone(), self.read_back(*body)),
            Node::ExtLam(dims, body) => {
            Node::InS(v) => Term::InS(self.read_back(*v)),
            Node::InS(v) => {
            Node::Interval => Ok(self.one_dimension(a, b)),
            Node::Interval => Term::Interval,
            Node::Interval | Node::Cofibrations | Node::Proofs(_) => TypeHead::Former,
            Node::J {
            Node::J {
            Node::J {
            Node::J { motive, b, q, .. } => {
            Node::J { q, .. } => self.blocked(*q),
            Node::Lam(_, body) => self.mentions(*body, xs),
            Node::Lam(x, body) => self.subst(body, &[(x, a)]),
            Node::Lam(x, body) => Term::Lam(*x, self.read_back(*body)),
            Node::Lam(x, body) => {
            Node::Lam(x, body) => {
            Node::Meta(m) => return self.halt(Halt::Waits(m)),
            Node::Meta(m) => return self.halt(Halt::Waits(m)),
            Node::Meta(m) => self.halt(Halt::Waits(m)),
            Node::Meta(m) => Some(*m),
            Node::Meta(m) => Term::Meta(*m),
            Node::Opaque(_) => Some(None),
            Node::Opaque(name) => Term::Named(name.clone()),
            Node::OutS(x) => match self.type_of_neutral(x)? {
            Node::OutS(x) => Term::OutS(self.read_back(*x)),
            Node::OutS(x) => {
            Node::Pi { dom, cod, .. } => any(&[*dom, *cod]),
            Node::Pi { dom, var, cod } => TypeHead::Pi {
            Node::Pi { dom, var, cod } => {
            Node::Pi { dom, var, cod } => {
            Node::Pi { dom, var, cod } => {
            Node::Pi { dom, var, cod, .. } => {
            Node::Pi { dom, var, cod, .. } => {
            Node::Pi { dom, var, cod, .. } => {
            Node::Pi { dom, var, cod, .. } => {
            Node::Pretype
            Node::Pretype => Term::Pretype,
            Node::Pretype | Node::Sub { .. } => TypeHead::Subtype,
            Node::Prim(prim, s, args) => {
            Node::Prim(prim, s, args) => {
            Node::Prim(prim, s, args) if args.len() == self.arity(*prim, *s) => match prim {
            Node::Prim(prim, s, args) if args.len() == self.arity(prim, s) => {
            Node::Prim(prim, s, ref args) if args.len() < self.arity(prim, s) => {
            Node::Proj(p, _) => self.inert_spine(p, parts, projections_only)?,
            Node::Proj(p, _) => self.mentions(*p, xs),
            Node::Proj(p, _) | Node::ExtApp(p, _) | Node::OutS(p) => self.blocked(*p),
            Node::Proj(p, k) => match self.type_of_neutral(p)? {
            Node::Proj(p, k) => Term::Proj(self.read_back(*p), *k),
            Node::Proj(p, k) => {
            Node::Proj(p, k) => {
            Node::Proof => Term::Proof,
            Node::Proofs(_) => Some(self.put(Node::Proof)),
            Node::Proofs(_) => Term::Proof,
            Node::Proofs(face) => Term::Proofs(*face),
            Node::Proofs(face) => {
            Node::Record(r, _) => Some((*r, self.records[r.0 as usize].fields.len())),
            Node::Record(r, _) => SortOf::Kan(self.records[r.0 as usize].level),
            Node::Record(r, ps) => Term::Record(*r, self.read_back_all(ps)),
            Node::Record(r, ps) => {
            Node::Record(r, ps) => {
            Node::Record(r, ps) => {
            Node::Record(r, ps) => {
            Node::Record(rec, ps) => {
            Node::Sigma(fields) => fields.iter().any(|(_, ty)| self.mentions(*ty, xs)),
            Node::Sigma(fields) => Some((NO_DECLARATION, fields.len())),
            Node::Sigma(fields) => Term::Sigma(
            Node::Sigma(fields) => TypeHead::Record {
            Node::Sigma(fields) => {
            Node::Sigma(fields) => {
            Node::Sigma(fields) => {
            Node::Sigma(types) => {
            Node::Sub { ty, .. } => {
            Node::Sub { ty, faces } => Term::Sub(
            Node::Sub { ty, faces } => {
            Node::Sub { ty, faces } => {
            Node::Tuple(fields) => fields[k],
            Node::Tuple(fields) => Term::Tuple(self.read_back_all(fields)),
            Node::Tuple(fields) => {
            Node::Tuple(fields) => {
            Node::Unit(_) => Some(self.put(Node::Tuple(Vec::new()))),
            Node::Unit(_) => TypeHead::Record {
            Node::Unit(_) | Node::Proofs(_) => Ok(true),
            Node::Unit(l) => SortOf::Kan(l),
            Node::Unit(l) => Term::Unit(*l),
            Node::Universe(_)
            Node::Universe(_)
            Node::Universe(_) => self.conv_types(a, b),
            Node::Universe(_) => TypeHead::Universe,
            Node::Universe(l) => SortOf::Kan(l + 1),
            Node::Universe(l) => Term::Universe(*l),
            Node::Var(x) => map.iter().find(|(y, _)| *y == x).map_or(v, |(_, to)| *to),
            Node::Var(x) => self.face_of_a_variable(x),
            Node::Var(x) => Some(self.vars[x.0 as usize].ty),
            Node::Var(x) => Term::Var(*x),
            Node::Var(x) => xs.contains(x),
            Node::Var(x) if self.alive.contains(&x) => Some(Some(x)),
            nodes: Nodes {
            None => (0..self.data[s.0 as usize].indices.len() + more).fold(body.clone(), |t, _| {
            None => Ok((found, None)),
            None => Ok(Rc::new(Term::Body(leaf.clause))),
            None => Ok(self.put(Node::Unit(e.level))),
            None => Rc::new(Term::Named("the function".into())),
            None => Stopped::internal(Fault::NothingStopped),
            numbered: false,
            Ok((found, its_type)) => {
            Ok(m.put(Node::Opaque(print.into())))
            Ok(value) => value,
            opaque: Vec::new(),
            out.push(self.walk(vs[k], Some(ty))?);
            out.push(Typed {
            owed_face_checks: 0,
            panic!("a constructor's telescope is its fields'")
            panic!("no extension type")
            params,
            params,
            path.push(*k);
            path_constructors,
            paths_in_the_signature,
            Prim::Ap(c) => d.params.len() + 3 * self.cons[c.0 as usize].fields.len(),
            Prim::Ap(c) => {
            Prim::Below(_) => d.params.len() + sorts + d.indices.len() + 1,
            Prim::Below(level) | Prim::BelowValue(level) => {
            Prim::NoConfusion(_) => d.params.len() + 4,
            Prim::NoConfusion(_) => {
            Prim::RecBelow(_) | Prim::BelowValue(_) => {
            Prim::RecBelow(level) => {
            probes: 0,
            projections_only,
            ps,
            ps: head.ps.clone(),
            ps: ps.to_vec(),
            ps: self.eval_all(&head.ps)?,
            questions: Vec::new(),
            Rc::new(Term::App(f, args))
            reading_opaque: false,
            records: Vec::new(),
            refused_call: None,
            restricted: Vec::new(),
            rests_on,
            return Err(Stop::made_by_the_implementation());
            return Ok(element);
            return Ok(false);
            return Ok(None);
            return Ok(self.put(Node::Con(c, args)));
            return Ok(self.put(Node::Elim(Rc::new(e))));
            return Ok(self.put(Node::Prim(prim, s, args)));
            return Ok(Some(self.sigma_field(&fields, &earlier)?));
            return Ok(term);
            return Ok(term);
            return Ok(true);
            return Ok(true);
            return Ok(true);
            return Ok(true);
            return Ok(v);
            return Ok(ValueHead::PathCon { con, fields });
            return opaque(self);
            return opaque(self);
            return Place::Field(k, named);
            return self.app_all(*h, &spine);
            return self.eqs_type(*con, ps, target_fields, scrutinee_fields, earlier);
            return self.halt(Halt::Limit);
            return self.halt(Halt::NoWitness(value, before, client));
            return self.halt(Halt::Waits(m));
            return self.halt(Halt::Waits(m));
            return self.halt(Halt::Waits(m));
            return self.sigma_field(&fields, earlier);
            return self.subst(body, &map);
            return self.subst(v, &rest);
            return self.tele_type(tele, earlier);
            return Some(e.clone());
            return Waited::Stands;
            return;
            rho: Rho::new(puts),
            said_outside: None,
            scrutinee,
            scrutinee,
            scrutinee_fields,
            second_run: false,
            self.alive = inner;
            self.halted = before;
            self.let_in(x, ty, value, body)
            self.mentions(
            self.restricted = before;
            self.unbound(&term).is_empty() && self.unbound(&ty).is_empty(),
            self.unsought.set(true);
            shelved: Vec::new(),
            siblings,
            siblings,
            siblings.push((*s, self.eval_term(p)?));
            siblings: head.siblings.clone(),
            sigma
            signature: decl.signature.clone(),
            signature: vec![SortId(self.data.len() as u32)],
            silent: Vec::new(),
            Silent::Met(failed) => failed.into_parts().0.name().to_owned(),
            Silent::TooLong(_) => "TooLong".to_owned(),
            sketch: false,
            Some((_, term)) => term.clone(),
            Some(e) => self.app_all(e.motive, args),
            Some(f) => Rc::new(Term::Var(f.0)),
            Some(f) => {
            Some(Halt::Limit) => Stopped::limit(Steps),
            Some(Halt::NoWitness(value, before, client)) => Stopped::internal(Fault::NoWitness {
            Some(Halt::Outside) => Stopped::refused_outside(),
            Some(Halt::Waits(m)) => Some(m),
            Some(Halt::Waits(m)) => Stopped::waits_on(m),
            Some(ty) => Ok((found, Some(self.walk(ty, None)?))),
            sort,
            sort: head.sort,
            sort: head.sort,
            sort: member,
            spine.push(a);
            spine.reverse();
            states: std::env::var_os("ANTT_MODEL_STATES").is_some(),
            stood_for: 0,
            Subject::Type(ty) => (ty, None),
            Subject::Type(ty) => (ty, None),
            Subject::Value(t) => (t.value, Some(t.ty)),
            Subject::Value(t) => (t.value, Some(t.ty)),
            target,
            target_fields,
            TeleOf::Eqs { .. } => unreachable!("tele_type answers for Eqs itself"),
            TeleOf::Fields { con, ps, .. } => {
            TeleOf::Indices { sort, ps, .. } => (
            TeleOf::Parameters { sort, .. } => {
            TeleOf::Record(ty) => {
            term = self.app_value(term, fields[k])?;
            term = self.app_value(term, fields[k])?;
            Term::App(f, args) => applied(self.show_term(f), args),
            Term::App(f, args) => {
            Term::Ascribe(_, t) => self.eval_term(t)?,
            Term::Ascribe(ty, t) => format!("(the {} {})", self.show_term(ty), self.show_term(t)),
            Term::Body(_) => {
            Term::Body(c) => format!("body{}", c.0),
            Term::Cof(face) => format!("({})", self.show_face(*face)),
            Term::Cof(face) => self.put(Node::Cof(*face)),
            Term::Cofibrations => "𝔽".to_owned(),
            Term::Cofibrations => self.put(Node::Cofibrations),
            Term::Con(c, fields) => applied(self.cons[c.0 as usize].name.clone(), fields),
            Term::Con(c, fields) => {
            Term::Data(s, args) => applied(self.data[s.0 as usize].name.clone(), args),
            Term::Data(s, args) => {
            Term::Derived(s, prim) => self.prim_value(*prim, *s, Vec::new())?,
            Term::Derived(s, prim) => {
            Term::Dim(end) => self.put(Node::Dim(*end)),
            Term::Dim(end) => u8::from(*end).to_string(),
            Term::Elim {
            Term::Elim {
            Term::Ext(dims, family, faces) => {
            Term::Ext(dims, family, faces) => {
            Term::ExtApp(e, dims) => {
            Term::ExtApp(e, dims) => {
            Term::ExtLam(dims, body) => format!("(⟨{}⟩ {})", names(dims), self.show_term(body)),
            Term::ExtLam(dims, body) => {
            Term::InS(t) => format!("(in_s {})", self.show_term(t)),
            Term::InS(t) => {
            Term::Interval => "𝕀".to_owned(),
            Term::Interval => self.put(Node::Interval),
            Term::J(JForm::J, parts) => applied("J".to_owned(), parts),
            Term::J(JForm::JPrime, parts) => applied("J'".to_owned(), parts),
            Term::J(solved, parts) => {
            Term::Lam(x, body) => format!("(λ {}. {})", name(x), self.show_term(body)),
            Term::Lam(x, body) => {
            Term::Meta(m) => format!("?{}", m.0),
            Term::Meta(m) => self.put(Node::Meta(*m)),
            Term::Named(name) => name.to_string(),
            Term::Named(name) => self.put(Node::Opaque(name.clone())),
            Term::OutS(t) => format!("(out_s {})", self.show_term(t)),
            Term::OutS(t) => {
            Term::Pi(x, dom, cod) => {
            Term::Pi(x, dom, cod) => {
            Term::Pretype => "Pre".to_owned(),
            Term::Pretype => self.put(Node::Pretype),
            Term::Proj(p, k) => format!("{}.{k}", self.show_term(p)),
            Term::Proj(p, k) => {
            Term::Proof => "*".to_owned(),
            Term::Proof => self.put(Node::Proof),
            Term::Proofs(face) => format!("[ {} ]", self.show_face(*face)),
            Term::Proofs(face) => self.put(Node::Proofs(*face)),
            Term::Record(r, ps) => applied(self.records[r.0 as usize].name.clone(), ps),
            Term::Record(r, ps) => {
            Term::Refl => "refl".to_owned(),
            Term::Refl => self.put(Node::Con(prelude::REFL, Vec::new())),
            Term::Sigma(fields) => {
            Term::Sigma(fields) => {
            Term::Sub(ty, faces) => {
            Term::Sub(ty, faces) => {
            Term::Tuple(fields) => {
            Term::Tuple(fields) => {
            Term::Unit(l) => format!("Unit {{{l}}}"),
            Term::Unit(l) => self.put(Node::Unit(*l)),
            Term::Universe(l) => format!("Type{l}"),
            Term::Universe(l) => self.put(Node::Universe(*l)),
            Term::Var(x) => name(x),
            Term::Var(x) => self.var_value(*x),
            tests_leaves: std::env::var_os("ANTT_MODEL_STATES").is_some(),
            ty = *cod;
            ty = self.put(Node::Ext {
            ty = self.put(Node::Pi { dom, var, cod: ty });
            ty = self.put(Node::Pi { dom, var, cod: ty });
            ty,
            ty: self.forced(v.ty)?,
            unsought: Cell::new(false),
            value: self.forced(v.value)?,
            values.push(x_value);
            vars: Vec::new(),
            words: Vec::new(),
            zone,
            {
            {
            | (Node::Cofibrations, Node::Cofibrations) => Ok(true),
            | (Node::Interval, Node::Interval)
            | Node::Cofibrations
            | Node::Cofibrations
            | Node::Cofibrations
            | Node::Dim(_)
            | Node::Dim(_)
            | Node::Interval
            | Node::Interval
            | Node::Interval
            | Node::Meta(_)
            | Node::Meta(_)
            | Node::Opaque(_) => false,
            | Node::Opaque(_) => v,
            | Node::Pretype
            | Node::Pretype
            | Node::Prim(_, _, fields) => any(fields),
            | Node::Proof
            | Node::Proof
            | Node::Proofs(_)
            | Node::Record(_, fields)
            | Node::Sub { .. } => SortOf::Pretype,
            | Node::Tuple(fields)
            | Node::Unit(_)
            | Node::Unit(_)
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
            }
            }
            }
            }
            }
            }
            }
            }
            } = self.node(ty).clone()
            } => any(&[*ty, *a, *motive, *base, *b, *q]),
            } => Term::Ext(
            } => Term::J(
            } => {
            } => {
            } => {
            } => {
            } else if (decl.signature.iter()).all(|s| self.data[s.0 as usize].indices.is_empty()) {
            } else {
            } else {
            } else {
            })
            })
            })
            })
            })
            }),
            }),
            }),
            });
            });
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            };
            };
            };
        !self.mentions(v, &Model::vars_of(seg))
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.arena[v.0 as usize]
        (
        (answer, self.owed_face_checks > before)
        (hints.iter())
        (info.dims, info.faces) = (dims, faces);
        (map.iter().filter(|(x, _)| !binders.contains(x)))
        (r, waited)
        (self.data[e.sort.0 as usize].signature.iter())
        (self.questions).push((question.clause, ty, question.over.len(), question.check));
        (self.said_outside, self.refused_call) = (said, call);
        (x, self.var_value(x))
        (x, self.var_value(x))
        (x, self.var_value(x))
        )
        );
        );
        // (6.2 asks of a value's type first: so a value lives before w only if its type does too)
        // (`ap_c` of a constructor with no field, at a type with no parameter, takes no argument)
        // (a path constructor's method is, under its fields, an element of an extension type: 14.2)
        // (a variable's type is kept as it was declared: the faces that are assumed are put through it here. A
        // (after a stop nothing that is built is used)
        // (the binders are never named, so their own types are never read)
        // (the binders' own types are never read)
        // a field, or a projection path on one
        // subtype's faces, unlike an extension type's, name the dimensions of the context.)
        // the × type of the later fields: each at fresh binders for those before it
        // {ℓ̄ κ}: the model's data types have no ℓ̄, so κ is the last, where there is one
        /// m̄.
        /// P.
        /// ps.
        /// The other sorts' motives, at a `mutual` signature.
        /// X.
        /// x.
        /// ē.
        /// κ.
        _above: (&[VarId], &crate::state::Trail<M>),
        _at: Span,
        _at: Span,
        _before: VarId,
        _demanded: Val,
        _face: Face,
        _found: Val,
        _goal: Val,
        _lv: &[u8],
        _ps: Vec<Rc<Term>>,
        _ty: Rc<Term>,
        _ty: Rc<Term>,
        a.max(b)
        a: Rc<Term>,
        a: Val,
        a: Val,
        args.push(self.con_at(c, fields)?);
        as_a_type: bool,
        assert!(
        assert!(self.a_check_is_made(), "asked only where a check is made");
        assert!(self.a_check_is_made(), "asked only where a check is made");
        assert!(self.a_check_is_made(), "asked only where a check is made");
        at: Val,
        at_the_end: &mut dyn FnMut(&mut Model, Vec<Val>, Val) -> Ask<Val>,
        at_ty: Val,
        b: Rc<Term>,
        b: Val,
        b: Val,
        base: &[(VarId, Val)],
        base: &[(VarId, Val)],
        base: Rc<Term>,
        base: Val,
        base: Val,
        before: VarId,
        binders.push(self.generic("x", at).0);
        body: Rc<Term>,
        body: Rc<Term>,
        c: ConId,
        check(self);
        client: Client,
        cod: Val,
        con
        con: ConId,
        debug_assert!(
        Declared {
        dims: Vec<VarId>,
        dom: Val,
        e: VarId,
        earlier: &[Val],
        else {
        Err(Stop::made_by_the_implementation())
        f: &mut dyn FnMut(&mut Model) -> Ask<bool>,
        face: Face,
        faces: Vec<(Face, Val)>,
        faces: Vec<(Face, Val)>,
        family: Val,
        FieldId { rec, index }
        fields: Vec<(VarId, bool)>,
        fields: Vec<Rc<Term>>,
        fields: Vec<VarId>,
        FieldSet::of((0..fields.len()).filter(|&k| self.mentions(v, &fields[k..=k])))
        fn all(m: &Model, ts: &[Rc<Term>], bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
        fn go(m: &Model, t: &Term, bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
        fn names(m: &Model, face: Face, bound: &mut Vec<VarId>, out: &mut Vec<VarId>) {
        for (face, value) in faces {
        for (face, value, _) in info.faces.clone() {
        for (s, p) in &head.siblings {
        for (x, y) in xs.iter().zip(ys) {
        for _ in earlier.len()..tele.len {
        for a in args {
        for d in 0..k {
        for disjunct in self.disjuncts(face).clone() {
        for entry in &seg.entries {
        for i in &declared_dims {
        for k in 0..fields.len() {
        for k in 0..fields.len() {
        for k in 0..tele.len() {
        for k in 0..values.len() {
        for k in 0..vs.len() {
        for k in 0..xs.len() {
        for s in sorts {
        for var in binders.into_iter().rev() {
        for var in binders.into_iter().rev() {
        for x in self.alive.clone() {
        for y in &tele {
        from: &Segment<M>,
        from: &Segment<M>,
        given: &[(SortId, Rc<Term>)],
        go(self, t, &mut Vec::new(), &mut out);
        head: &ElimHead<M>,
        head: &ElimHead<M>,
        head: &ElimHead<M>,
        if !dims.is_empty() {
        if !self.second_run {
        if !self.sketch || !matches!(self.halted, Some(Halt::Waits(_))) {
        if a == b {
        if a == b {
        if a == b {
        if args.is_empty() {
        if args.len() < self.arity(prim, s) {
        if before.is_some() || waited.is_some() {
        if dims.is_empty() {
        if dims.is_empty() {
        if info.dims.is_empty() {
        if let (Node::Con(con, mut fields), Node::Data(s, ps, _)) =
        if let Node::ExtLam(xs, body) = self.node(e).clone() {
        if let Node::InS(v) = *self.node(x) {
        if let Node::Sigma(fields) = self.node(pty).clone() {
        if let Node::Var(x) = self.node(at)
        if let Node::Var(z) = *self.node(head)
        if let Ok(ty) = ty(self)
        if let Some((r, len)) = fields {
        if let Some(inner) = inner {
        if let Some(m) = self.blocked(ty) {
        if let Some(m) = self.blocked(v.value).or(self.blocked(v.ty)) {
        if let Some(m) = self.blocked(value) {
        if let Some(ty) = self.type_of_neutral(e)?
        if let Some(ty) = self.type_of_neutral(x)? {
        if let Some(ty) = ty
        if let TeleOf::Eqs {
        if let TeleOf::Record(ty) = tele.of
        if map.iter().any(|(x, _)| *x == binder) {
        if member == e.sort {
        if self.conv_types(at_ty, ty)? && self.conv(v, at, ty)? {
        if self.fuel == 0 {
        if self.halted.is_some() {
        if self.halted.is_some() {
        if self.mentions(found, &Model::vars_of(from)) {
        if self.numbered {
        if tele.len - earlier.len() == 1 {
        if xs.len() != ys.len() {
        indices: Vec<Rc<Term>>,
        indices: Vec<Rc<Term>>,
        indices: Vec<Val>,
        indices: Vec<VarId>,
        let (a, b) = (self.forced(a)?, self.forced(b)?);
        let (a, b) = (self.forced(a)?, self.forced(b)?);
        let (a, b, ty) = (self.forced(a)?, self.forced(b)?, self.forced(ty)?);
        let (alive, restricted) = (self.alive.len(), self.restricted.clone());
        let (declared_dims, declared_faces) = {
        let (fields, implicit) = fields.into_iter().unzip();
        let (from, to) = (self.app_value(family, y_value)?, self.app_value(family, a)?);
        let (k, n) = (earlier.len(), tele.len());
        let (mut at, mut path) = (v, Vec::new());
        let (mut binders, mut args) = (Vec::new(), Vec::new());
        let (mut binders, mut fields, mut hypotheses) = (Vec::new(), Vec::new(), Vec::new());
        let (mut head, mut spine) = (v, Vec::new());
        let (mut parts, mut projections_only) = (Vec::new(), true);
        let (mut puts, mut entries) = (Vec::new(), Vec::new());
        let (mut values, mut fields) = (earlier.to_vec(), Vec::new());
        let (q, _) = self.generic("q", id);
        let (said, call) = (self.said_outside.take(), self.refused_call.take());
        let (sort, fields) = {
        let (sort, target, vars) = (info.sort, info.target.clone(), info.fields.clone());
        let (sort, tele) = {
        let (tele, target) = {
        let (ty, _) = question.closed(self)?;
        let (value, ty) = match of {
        let (value, ty) = match subject {
        let (vars, base) = self.tele_of(tele);
        let (x, _) = self.generic("_", dom);
        let (x, x_value) = self.generic("t", to);
        let (x, y) = (self.probe(ty), self.probe(ty));
        let (y, y_value) = self.generic("y", ty);
        let answer = checks(self);
        let any = |vs: &[Val]| vs.iter().any(|v| self.mentions(*v, xs));
        let applied = self.elim(head, methods, at, scrutinee);
        let applied = |head: String, args: &[Rc<Term>]| {
        let arrow = self.arrow(from, to);
        let at = self.put(Node::Data(sort, e.ps.clone(), args));
        let base = self.lam_value(x, x_value);
        let base = self.params_of_data(e.sort, &e.ps);
        let base = self.params_of_data(own, &e.ps);
        let base = self.params_of_data(own, &e.ps);
        let base = self.params_of_data(sort, &e.ps);
        let base = self.params_of_data(sort, ps);
        let base = self.params_of_data(sort, ps);
        let base = self.params_of_record(r, &ps);
        let before = self.halted.take();
        let before = self.halted.take();
        let before = self.owed_face_checks;
        let before = std::mem::replace(&mut self.reading_opaque, true);
        let binders: Vec<VarId> = (0..=indices)
        let both = self.walk(value, ty).and_then(|found| match ty {
        let con = ConId((self.cons.len() - 1) as u32);
        let cons = decl
        let d = &self.data[s.0 as usize];
        let decl = &self.data[s.0 as usize];
        let dims = fields.split_off(tele.len());
        let dims = fields.split_off(tele.len());
        let disjuncts = self.disjuncts(face).clone();
        let dom = self.vars[x.0 as usize].ty;
        let e = self.node_of(head, earlier, Vec::new(), Val(0))?;
        let each = |s: &SortId| match given.iter().find(|it| it.0 == *s) {
        let earlier = self.eval_all(earlier)?;
        let earlier: Vec<Val> = (0..k).map(|i| self.proj_value(p, i)).collect();
        let eliminator = (binders.iter().rev()).fold(applied, |t, y| Rc::new(Term::Lam(*y, t)));
        let face = self.forced_face(face);
        let faces = (faces.into_iter())
        let fields = match self.node(at_ty) {
        let fields = parts
        let fields = self.records[r.0 as usize].fields.clone();
        let fields = types
        let found = self.walk(value, ty)?;
        let fresh: Vec<Val> = dims.iter().map(|_| self.probe(interval)).collect();
        let fuel = std::mem::replace(&mut self.fuel, 1_000_000);
        let given = [&own[..], &head.siblings[..]].concat();
        let head = self.inert_spine(ty, &mut Vec::new(), &mut true)?;
        let head = self.inert_spine(value, &mut parts, &mut projections_only)?;
        let id = self.data_value(prelude::ID, vec![ty, a], vec![y_value]);
        let indices = self.data[head.sort.0 as usize].indices.len();
        let indices = self.data[sort.0 as usize].indices.clone();
        let info = &mut self.cons[con.0 as usize];
        let info = &self.cons[c.0 as usize];
        let info = &self.cons[con.0 as usize];
        let inner = self
        let interval = self.interval();
        let interval = self.interval();
        let interval = self.interval();
        let last = args.last().copied().unwrap_or(Val(0));
        let leaf = Leaf {
        let len = self.cons[c.0 as usize].fields.len();
        let level = lv.last().copied().unwrap_or(0);
        let map: Vec<(VarId, Val)> = (info.fields.iter().chain(&info.dims).copied())
        let map: Vec<(VarId, Val)> = fields
        let map: Vec<(VarId, Val)> = xs.into_iter().zip(dims.iter().copied()).collect();
        let motive = e.siblings.iter().find(|(s, _)| *s == member)?.1;
        let motive = self.lam_value(y, over_q);
        let moved = self.j_value(JForm::J, ty, a, motive, base, b, e);
        let mut args = self.subst_all(&target, &map)?;
        let mut at: Vec<Rc<Term>> = binders.iter().map(|y| Rc::new(Term::Var(*y))).collect();
        let mut c = t.to_vec();
        let mut dims = Vec::new();
        let mut map = base.clone();
        let mut map = base.to_vec();
        let mut map = base;
        let mut others = self.data[head.sort.0 as usize].signature.clone();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut rows = Vec::new();
        let mut siblings = Vec::new();
        let mut term = e.methods[position.expect("a constructor of the eliminator's type")];
        let mut ty = self.motive_at(e, own, &args)?;
        let mut ty = self.put(Node::Universe(e.level));
        let name = &self.vars[x.0 as usize].name;
        let name = match why {
        let name = self.name_for(hint, "x");
        let name = |x: &VarId| self.shown_name(*x);
        let named = |face: Face| self.face_names(face).iter().any(|x| xs.contains(x));
        let names = |xs: &[VarId]| xs.iter().map(name).collect::<Vec<_>>().join(" ");
        let Node::Con(c, mut fields) = self.node(e.scrutinee).clone() else {
        let Node::Con(c, mut fields) = self.node(v).clone() else {
        let Node::Ext {
        let Node::Record(r, ps) = self.node(pty).clone() else {
        let nothing = self.universe_value(0);
        let nothing = self.universe_value(0);
        let of = TeleOf::Fields {
        let opaque = |m: &mut Model| {
        let over_q = self.lam_value(q, arrow);
        let own = [(head.sort, head.motive.clone())];
        let own = self.cons[c.0 as usize].sort;
        let own = self.cons[c.0 as usize].sort;
        let params = self.data[s.0 as usize].params.len();
        let path_constructors =
        let paths_in_the_signature = (decl.signature.iter())
        let position = self.listed_cons(&e).iter().position(|d| *d == c);
        let position = self.listed_cons(e).iter().position(|d| *d == c);
        let prim = match which {
        let r = f(self);
        let r = f(self);
        let rests_on = crate::sem::rests_on(decl.indices.len(), |k, j| {
        let scrutinee = at.pop().expect("the scrutinee's binder is the last");
        let siblings = (self.data[e.sort.0 as usize].signature.iter())
        let signature = self.data[head.sort.0 as usize].signature.clone();
        let Some(mut term) = position.and_then(|k| e.methods.get(k).copied()) else {
        let sorts = d.signature.len();
        let stopped_before = self.halted;
        let target = self.subst_all(&target, &map)?;
        let tele = self.cons[c.0 as usize].fields.clone();
        let tele = self.cons[c.0 as usize].fields.clone();
        let tele = self.data[sort.0 as usize].indices.clone();
        let TeleOf::Fields { con, ps, .. } = &tele.fields.of else {
        let term = self.body(leaf);
        let ty = self.entry_type(&tele, &base, &s[..k])?;
        let ty = self.forced(ty)?;
        let ty = self.forced(ty)?;
        let ty = self.forced(ty)?;
        let ty = self.forced(ty)?;
        let ty = self.forced(ty)?;
        let ty = self.vars[tele[earlier.len()].0 as usize].ty;
        let ty_node = ty.map(|ty| self.node(ty).clone());
        let unit = Rc::new(Term::Unit(head.motive_level));
        let v = Typed {
        let value = self.eval_term(t)?;
        let value = self.forced(v.value)?;
        let waited = match self.halted {
        let x = self.new_var(&name, ty, Zone::Ours);
        let x = self.new_var(name, ty, Zone::Bound);
        let x = self.new_var(name, ty, Zone::Outer);
        level: u8,
        level: u8,
        level: u8,
        map.extend(tele.into_iter().zip(fields.iter().copied()));
        map.extend(tele.iter().copied().zip(earlier.iter().copied()));
        map.extend(vars.into_iter().zip(fields.iter().copied()));
        match &tele.of {
        match (self.node(a).clone(), self.node(b).clone()) {
        match (self.node(a).clone(), self.node(b).clone()) {
        match (self.node(r), self.node(s)) {
        match (self.node(v), ty.map(|ty| self.node(ty))) {
        match *self.node(f) {
        match *self.node(phi) {
        match both {
        match disjuncts.as_slice() {
        match hint {
        match prim {
        match prim {
        match self
        match self.con_at(con, fields.clone()) {
        match self.halted {
        match self.node(p) {
        match self.node(q) {
        match self.node(ty) {
        match self.node(ty).clone() {
        match self.node(ty).clone() {
        match self.node(v) {
        match self.node(v) {
        match self.opaque.get(of.0 as usize) {
        match self.turned_to(e, member) {
        match t {
        matches!(self.node(v), Node::Con(..))
        methods: Vec<Rc<Term>>,
        methods: Vec<Rc<Term>>,
        methods: Vec<Rc<Term>>,
        methods: Vec<Val>,
        Model {
        more: usize,
        motive: Rc<Term>,
        motive: Rc<Term>,
        motive: Val,
        motive: Val,
        motive_level: u8,
        name: &str,
        name: &str,
        name: &str,
        of: Subject<Val>,
        Ok(())
        Ok(())
        Ok(())
        Ok(big.max(small) == big)
        Ok(ConTele {
        Ok(Copied {
        Ok(ElimNode {
        Ok(ExtAt {
        Ok(f)
        Ok(false)
        Ok(found)
        Ok(head.is_some())
        Ok(head.map(|at_the_head| Neutral {
        Ok(match (self.node(a).clone(), self.node(b).clone()) {
        Ok(match self.node(ty).clone() {
        Ok(match self.node(ty).clone() {
        Ok(match self.node(ty).clone() {
        Ok(match self.node(v).clone() {
        Ok(match self.node(v).clone() {
        Ok(match self.node(v).clone() {
        Ok(match self.node(v).clone() {
        Ok(match t {
        Ok(matches!(self.conv_neutrals(a, b)?, Neutrals::Convert(_)))
        Ok(out)
        Ok(out)
        Ok(Rc::new(self.declared_facts(s)))
        Ok(Rc::new(Term::Derived(s, prim)))
        Ok(self.ascribe(ty, term))
        Ok(self.data_value(prelude::ID, vec![ty, s[k]], vec![c[k]]))
        Ok(self.face_under(face, rho.puts()))
        Ok(self.one_dimension(a, b))
        Ok(self.proj_value(v, f.index))
        Ok(self.put(Node::Con(c, args)))
        Ok(self.put(Node::ExtApp(e, dims.to_vec())))
        Ok(self.put(Node::OutS(x)))
        Ok(self.put(Node::Prim(prim, s, args)))
        Ok(self.put(Node::Sigma(fields)))
        Ok(self.read_back(v))
        Ok(Some(self.entry_type(&fields, &base, &earlier)?))
        Ok(true)
        Ok(true)
        Ok(true)
        Ok(ty)
        Ok(ty)
        Ok(ValueHead::Other)
        Ok(whole)
        others.retain(|s| *s != head.sort);
        out
        pairs.into_iter().fold(body, |body, (x, y)| {
        params: Vec<VarId>,
        params: Vec<VarId>,
        part: Val,
        parts: &mut Vec<Typed<Val>>,
        path: &mut Vec<FieldId>,
        projections_only: &mut bool,
        ps: &[Val],
        ps: Vec<Rc<Term>>,
        q: Rc<Term>,
        q: Val,
        q: Val,
        r
        Rc::new(match self.node(self.vars[x.0 as usize].ty) {
        Rc::new(match self.node(v) {
        Rc::new(Term::App(Rc::new(Term::Lam(e, body)), vec![eliminator]))
        Rc::new(Term::App(Rc::new(Term::Lam(x, body)), vec![value]))
        Rc::new(Term::Ascribe(ty, t))
        Rc::new(Term::Con(c, fields))
        Rc::new(Term::Data(prelude::ID, vec![ty, a, b]))
        Rc::new(Term::Elim {
        Rc::new(Term::Ext(dims.to_vec(), family, faces))
        Rc::new(Term::ExtApp(e, dims))
        Rc::new(Term::ExtLam(dims.to_vec(), body))
        Rc::new(Term::J(solved, [ty, a, motive, base, b, q]))
        Rc::new(Term::Lam(x, body))
        Rc::new(Term::Pi(x, dom, cod))
        Rc::new(Term::Pi(x, Rc::new(Term::Interval), cod))
        Rc::new(Term::Proj(t, f.index))
        Rc::new(Term::Proj(t, n))
        Rc::new(Term::Refl)
        Rc::new(Term::Sigma(fields))
        Rc::new(Term::Sigma(parts))
        Rc::new(Term::Tuple(fields))
        Rc::new(Term::Unit(lv))
        Rc::new(Term::Universe(lv))
        RecId((self.records.len() - 1) as u32)
        Rho::new(puts.to_vec())
        s: &[Val],
        scrutinee: Rc<Term>,
        scrutinee: Rc<Term>,
        scrutinee: Val,
        seg.entries
        self.alive.push(x);
        self.alive.truncate(alive);
        self.app_value(f, arg)
        self.app_value(moved, t)
        self.arena.push(node);
        self.con_value(c, fields.to_vec())
        self.con_value(prelude::REFL, Vec::new())
        self.cons.push(ConInfo {
        self.conv(a, b, ty)
        self.conv(x, y, ty)
        self.conv_types(a, b)
        self.data.push(DataDecl {
        self.data[s.0 as usize]
        self.data[sort.0 as usize].below = Open::ClosedByShape(by);
        self.data[sort.0 as usize].below = Open::ClosedByShape(ClosedBy::PathConstructor);
        self.data[sort.0 as usize].cons.push(con);
        self.data_value(prelude::ID, vec![ty, a], vec![b])
        self.data_value(s, ps.to_vec(), indices.to_vec())
        self.declared(self.cons[c.0 as usize].sort, at)
        self.end_of(ty, sort).is_some()
        self.entry_type(&vars, &base, earlier)
        self.ext_app_value(e, dims)
        self.ext_app_value(term, &dims)
        self.ext_app_value(term, &dims)
        self.forced(value)
        self.fuel -= 1;
        self.fuel = fuel;
        self.generic("probe", ty).1
        self.halt(Halt::Outside)
        self.halted = before;
        self.halted = None;
        self.halted = None;
        self.halted.get_or_insert(halt);
        self.hold_the_level("an eliminator's motive", head.motive_level, |m| {
        self.hold_the_level("J's motive", motive_level, |m| {
        self.hold_the_level("J's type", ty_level, |m| m.eval_term(&ty));
        self.hold_the_level("the type of an Id", level, |_| Ok(ty));
        self.hold_the_level("the type of an Id", level, |m| m.eval_term(&ty));
        self.method_type_value(&e, c)
        self.owed_face_checks += 1;
        self.padded(&others, given, 2, Rc::new(Term::Tuple(Vec::new())))
        self.padded(&signature, &given, 1, unit)
        self.pi_value(x, cod)
        self.probes += 1;
        self.put(Node::Cof(face))
        self.put(Node::Cofibrations)
        self.put(Node::Data(sort, ps, indices))
        self.put(Node::Dim(one))
        self.put(Node::Ext {
        self.put(Node::ExtLam(dims, body))
        self.put(Node::Interval)
        self.put(Node::Lam(x, body))
        self.put(Node::Meta(m))
        self.put(Node::Pi { dom, var: x, cod })
        self.put(Node::Pretype)
        self.put(Node::Proofs(face))
        self.put(Node::Record(rec, ps))
        self.put(Node::Sigma(fields))
        self.put(Node::Sub { ty, faces })
        self.put(Node::Tuple(fields))
        self.put(Node::Universe(level))
        self.put(Node::Var(x))
        self.reading_opaque = before;
        self.records.push(RecDecl {
        self.records[r.0 as usize]
        self.restricted = restricted;
        self.said_outside.get_or_insert(why);
        self.second_run
        self.show_term(&self.read_back(v))
        self.silent.push((check, clause, name));
        self.states
        self.states || self.tests_leaves
        self.stood_for += 1;
        self.subst(c.body, &[(c.var, arg)])
        self.subst(fields[earlier.len()].1, &map)
        self.subst(ty, &map)
        self.subst(v, map)
        self.subst(v, rho.puts())
        self.subst(v, sigma)
        self.tests_leaves
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tick()?;
        self.tuple_value(fields.to_vec())
        self.typed_along(&indices, &base, &target)
        self.vars.push(VarInfo {
        self.words.push(word.to_owned());
        siblings: Vec<(SortId, Rc<Term>)>,
        solved: JForm,
        solved: JForm,
        solved: JForm,
        Some(ElimNode {
        sort: SortId,
        sort: SortId,
        SortId((self.data.len() - 1) as u32)
        sorts.iter().map(each).collect()
        sorts: &[SortId],
        Span((self.words.len() - 1) as u32)
        subject: Subject<Val>,
        t: &[Val],
        target: Vec<Val>,
        tele: &[VarId],
        tele: &[VarId],
        term
        ts.iter().map(|t| self.eval_term(t)).collect()
        ty: Rc<Term>,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        ty_level: u8,
        unreachable!("the model's texts have no record's pattern")
        v: Val,
        v: Val,
        Val((self.arena.len() - 1) as u32)
        values: &[Val],
        var: VarId,
        VarId((self.vars.len() - 1) as u32)
        vs.iter().map(|v| self.read_back(*v)).collect()
        vs.iter().map(|v| self.subst(*v, map)).collect()
        Waited::Owed
        while let Node::App(f, a) = *self.node(head) {
        while let Node::Pi { cod, .. } = self.node(ty) {
        while let Node::Proj(p, k) = self.node(at) {
        whole: Rc<Term>,
        xs: &[Val],
        yes: bool,
        ys: &[Val],
        {
        {
        {
        {
        {
        {
        {
        {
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
        }
        } = &tele.of
        } = self.node(ty).clone()
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }))
        });
        });
        });
        });
        });
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[cfg(test)]
    ) -> Ask<()> {
    ) -> Ask<bool> {
    ) -> Ask<bool> {
    ) -> Ask<bool> {
    ) -> Ask<ElimNode> {
    ) -> Ask<Option<Option<VarId>>> {
    ) -> Ask<Rc<Term>> {
    ) -> Ask<Val> {
    ) -> Ask<Val> {
    ) -> Ask<Val> {
    ) -> Ask<Vec<Typed<Val>>> {
    ) -> ConId {
    ) -> Rc<Term> {
    ) -> Rc<Term> {
    ) -> Rc<Term> {
    ) -> Rc<Term> {
    ) -> RecId {
    ) -> SortId {
    ) -> Val {
    ) -> Vec<Rc<Term>> {
    ) -> Waited {
    /// "every level is read from the types in hand; none is guessed"): the surface text and the
    /// (14.2): the boundary is made of the methods ALREADY GIVEN and of the method's own hypotheses. A
    /// (19.4).
    /// (19.7), and a step is counted.
    /// (2.11: "No rule treats *waits* as *none*").
    /// (9.6), and 7.2's L. It has η, as every record type has.
    /// ([`Sem::stands_for_what_is_owed`]). The model hands the term itself back: it has no metavariable to solve later.
    /// (A proof's binder is never named: at one this is `*`.)
    /// (as itself where one field is left), by `Prim.tr`, and C_k is its projection. (The real
    /// (As the trait's own, it panics where no check is made: so that the crate's tests hold that contract.)
    /// **Every level that is handed to a builder is held to the type that it is the level of** (9.5:
    /// 0 (`false`) or 1 (`true`).
    /// 0 or 1.
    /// 0 or 1.
    /// 17.5's tie (4), on every test of the crate: the model's walk is run beside each answer of "lives
    /// 2.3's complete finder, below one candidate: whether `v : ty` IS `at`, or a projection path on
    /// 2.3b: the head of `v`, if `v` is a neutral whose head is a live variable of Δ (`Some`) or an assumed constant, which an
    /// 9.6's `Eqs_Φc(s̄ ; t̄)`, the type of its next equation at values for the earlier ones (matches §7,
    /// [`crate::rec::serve`]. It says besides whether `f` waited, and on what; a wait there is forgotten
    /// [`Model::reading_opaque`] set meanwhile.
    /// `(x : A) → B`.
    /// `(x : dom) → cod`, x a generic variable over which `cod` stands.
    /// `(ī : 𝕀) → A [ φₖ ↦ uₖ ]`.
    /// `(ī : 𝕀) → A [ φₖ ↦ uₖ ]`: the family and each face with its value stand over the dimensions.
    /// `(ī : 𝕀) → family [ face ↦ value … ]`, ī generic variables at 𝕀 over which the rest stands.
    /// `*`, the proof.
    /// `*`.
    /// `[φ]`.
    /// `[φ]`.
    /// `[φ]`.
    /// `A [ φₖ ↦ uₖ ]`.
    /// `dom → cod`.
    /// `e @ r̄`.
    /// `e @ r̄`. At a `⟨ī⟩ t` it computes; **at a neutral it is the boundary's value where a face of e's type holds
    /// `e` is read for its sort, ps, motives and level, and at a path constructor for the methods that it
    /// `elim_X ps P m̄ ē x`.
    /// `Prim.tr A a P b e t : P a`, for `e : Id A a b` and `t : P b`: from `Id`'s index end to its
    /// `refl`.
    /// `t.k`.
    /// `the A t`.
    /// `the ty term`; the contract's first half is held.
    /// `ty [ face ↦ value … ]`.
    /// `Type ℓ`.
    /// `Type ℓ`.
    /// `Unit {ℓ}`.
    /// `Unit {ℓ}`: the record type with no field, at a level (9.5's padding; what `Below` computes to at
    /// `Vec`, and is not recursive.
    /// `Y.ap_c ps ā b̄ q̄`; at `refl̄` it is `refl`.
    /// `Y.below ps P F ȳ y`; at `c z̄` it is the record that lists, for each recursive field z in
    /// `Y.Below ps P ȳ y`; at `c z̄` it is the record type that lists, for each recursive field z in
    /// `Y.no_confusion {κ} ps R s t e`; at `(c ā , c ā , refl)` it is `λ k. k refl̄ refl`. (The level
    /// `Y.rec_below ps P F ȳ y`, which is `F ȳ y (Y.below ps P F ȳ y)`.
    /// `λ x. body`, x a generic variable over which `body` stands.
    /// `λ x. t`.
    /// `λ ȳ x'. elim_X ps P m̄ ȳ x'`.
    /// `⟨ī⟩ body`.
    /// `⟨ī⟩ t`.
    /// `⟨ī⟩ t`.
    /// A binder's name, by its hint; `plain` where there is none.
    /// A binder's own, a declaration's generic variable, or a variable that a judgment made for
    /// A cofibration as a value: to be put for a cofibration variable ([`Model::instance`]).
    /// A cofibration as a value: what is put for a cofibration variable.
    /// A cofibration's value as a face.
    /// A cofibration.
    /// A constructor applied to its fields.
    /// A constructor applied. **A path constructor computes where a declared face holds:** `loop 0` IS `base`.
    /// A constructor at fields; a path constructor at its fields and then its dimensions.
    /// a constructor with no recursive field, which must keep `Below`'s own universe: 3.3).
    /// A cubical subtype `A [ φₖ ↦ uₖ ]`: a pretype.
    /// A data type applied: only a read-back makes one.
    /// A data type at parameters and indices.
    /// A derived definition (9.6) with the arguments that it has so far: fewer than it takes, or all
    /// A derived definition (9.6).
    /// A derived definition at arguments: it computes by 9.6's equations where it has all its
    /// A generic variable, for a declaration's parameter, index or field, or for a binder.
    /// A J or a J' that is stuck on its equation.
    /// A metavariable, as a type or as a value: every judgment that must look at it waits.
    /// A metavariable.
    /// A neutral `e @ r̄`: no face of e's type holds at r̄.
    /// A neutral application.
    /// A neutral element of a subtype, taken as one of A: no face of its type holds.
    /// A neutral projection.
    /// A new span of text, at which this word stands.
    /// A path constructor's dimensions, bound after its fields; none at a point constructor.
    /// A record type applied: only a read-back makes one.
    /// A record type at parameters.
    /// A record type with no declaration: a × type, `(x : A) × B x`, of any number of fields, each
    /// A record type with no declaration: only a read-back makes one.
    /// A record's value.
    /// A record's value.
    /// A substitution beneath binders: they are bound there, and are not replaced.
    /// A term's print, for a test. Every application is in brackets, so that it can be read alone.
    /// A value at an instance of OUTER variables: σ on Γ (Law 2). **A variable of Γ whose own TYPE names what σ
    /// A value's print, for a test.
    /// A variable as a value.
    /// A variable of Γ.
    /// A variable's name as a print has it.
    /// A variable.
    /// afterward, as the elaborator's second instance is dropped, and any other stop stays.
    /// along the spine is put into `parts`, each part with its type, in the spine's order. The outer `None`: `v` is no such
    /// An application.
    /// An element of a subtype as one of the type beneath: what went in comes out; a neutral is the boundary's value
    /// An element of a subtype, made of one of A. (The surface text writes neither this nor the next.)
    /// An eliminator that is stuck on its scrutinee.
    /// An eliminator's node from its head, as values.
    /// An empty model: no declaration, no variable. [`prelude::Prelude::new`] gives one with a table.
    /// and of 11.3's second passing-over: the model has neither path constructors nor `mutual`.
    /// and the declared facts alone.
    /// and the earlier fields.
    /// arguments and the one that it looks at has a head; otherwise it stands as it is.
    /// asked of the DECLARED type:** at `Vec (Vec A m) n` the field `x : A` has a type that ends in
    /// At a `mutual` signature: the motives of the other sorts that have one ([`ElimHead::siblings`]),
    /// at r̄**, which is why the model must know a neutral's type.
    /// before", and a disagreement is a panic. Where the walk stops (it waits, or the fuel is out)
    /// binders Λ has; and which check asks.
    /// Both compute at `refl` (9.1).
    /// bound after its fields; each face, with its value, stands over the fields and the dimensions. A
    /// bound over w̄ again: by Π if `as_a_type`, by λ otherwise.
    /// can then be told apart.
    /// computes at `refl`.
    /// constructor, `… → (ī : 𝕀) → P ū (c z̄ ī) [ φₖ ↦ the image of the face's value ]` ([`Model::image`]).
    /// Declares a constructor: its fields are generic variables (with whether each is implicit),
    /// Declares a data type: its parameters and its index variables are generic variables, each
    /// Declares a record type, with η: its fields are generic variables, typed over its parameters
    /// definitions name each moved tail, `Y.tail_c_d`; that name unfolds to this.) "Depends" is, in
    /// depends has acted: then the whole tail after d is moved along e_d into s̄'s types, as one tuple
    /// Every operation that answers through `Ask` begins here: after the first stop it stops again
    /// face's kind is read off its value (14.1): an earlier constructor applied is a neighbor's; a
    /// field followed by its hypothesis (9.4's second row).
    /// For each of `sorts` what is `given`, or `body` under a λ for each of its indices and `more`.
    /// for the earlier entries.
    /// forgotten and counted ([`Sem::a_face_check_waits`]).
    /// Fresh dimensions for these binders: the substitution, and the dimensions.
    /// function into one. `None`: the type is of no such form.
    /// Goes under a recursive field's own binders w̄ (none, but at an infinitary field), and there
    /// hands `at_the_end` the indices v̄ of the field's type and the part `z w̄`. What comes back is
    /// has neither `no_confusion` nor `Below` (18.6, D2).
    /// has so far; c is a constructor of X or of a listed sort.
    /// How many arguments a derived definition takes before it can compute.
    /// How many steps of evaluation and conversion are left before the limit is met.
    /// How often [`Sem::probe_stack`] was asked.
    /// How often a term was stood for because a face check on which its type rests is owed
    /// in the signature's order. A sort that is neither X nor listed has `λ ȳ y'. Unit {level}`.
    /// Into a subtype.
    /// into too. **An emitted definition has none:** the model evaluates a term that names a binder
    /// is kept for the print alone; the model's data types have no level parameter.)
    /// it is known, at generic parameters: it is read only for which record it is.
    /// it too. (It matters at a cubical subtype alone, whose element is its boundary's value where a face holds.)
    /// it.
    /// Its declared faces, each with its value, over the fields and the dimensions, and its kind (14.1).
    /// itself.
    /// J or J', with its six arguments: T, a, the motive, the base, b, q.
    /// left as it is.
    /// level 3, which nothing above it binds").
    /// Made by `fresh` or `copy`: of Δ, as far as the model knows.
    /// Makes the constructor that was declared last a PATH constructor: `dims` are generic variables at 𝕀,
    /// method is not given yet) is opaque.
    /// method, at the images of its own recursive fields; anything else (a composite, a constructor whose
    /// model keeps as nodes of their own; an argument under a head whose type the model does not know.
    /// model's values drop levels, so without this no test could see a wrong one. A wrong level is a
    /// neutral: a head of Γ, an extension application, what comes out of a subtype; a stuck J or derived definition, which the
    /// nothing is told, and the stop is forgotten.
    /// occurrence binds, each once, in the order in which they are met; an ascription's type is looked
    /// of them and stuck.
    /// Of Γ.
    /// One disjunct (14.9: a disjunction is the crate's to visit): the context is restricted to it until the
    /// opaque node stands for (`None`), under applications, projections and eliminators alone. What conversion compares
    /// order, `P z` and `Y.Below ps P z`.
    /// order, `Y.rec_below ps P F z` and `Y.below ps P F z`. No rule emits it.
    /// Out of one.
    /// over the same.
    /// panic. The check costs the match no step, and is passed over once the match has stopped or
    /// parameter end. It is `J A a (λ y q. P y → P a) (λ t. t) b e t`, as Prim.antt defines it, and so
    /// recursive field z, bare or applied, goes to its hypothesis; an earlier constructor applied goes to its
    /// recursive field, bare or applied, a hypothesis's; anything else is told as a composite. Such a shape
    /// replaces keeps the type that it was declared at:** σ is to put a fresh variable, at the type's instance, for
    /// Runs `f` as on an instance of its own (19.7, 19.8): with no stop behind it, and, inside a body,
    /// Runs `f` under each disjunct of a face in turn, the context restricted to it; all must say yes.
    /// Says of a declared data type that its shape has no `Below` (18.6, D2), for a test of `NoBelow`
    /// Says of data types that are declared, and have no constructor yet, that they are one `mutual`
    /// scope ends. `false`: it cannot hold under what is assumed already, and nothing is assumed.
    /// signature's declared order.
    /// signature, in this order. They share their parameters.
    /// Something by its name alone: what was opaque.
    /// Something outside the match refused: a body, or a call in one.
    /// Stops the match because something outside it refused (a body that does not check).
    /// that what such a part named is named no more. A stuck J, eliminator or derived definition is
    /// The binders of the matches whose bodies are being read, outermost first.
    /// The body of a clause that the test gave no body.
    /// The clause's body as [`Sem::body`] reads it, over the reading's names, with
    /// The clauses' bodies; a clause with none gets [`Term::Body`].
    /// The constructors whose methods an eliminator takes: X's and the listed sorts', in the
    /// The element of a type that has one, written by η (17.4, rule 2): a record of such elements, a
    /// The eliminator computes at a constructor: the method, applied to the fields, each recursive
    /// The face checks that are owed so.
    /// The faces that are assumed, as one substitution ([`Sem::assume`]); it ends with the scope.
    /// The faces that have been made ([`cube`]).
    /// The field of a record type at a position.
    /// The functions that are being defined, each as 13.6's opaque variable: a variable of Γ at the declared
    /// The metavariable on which a value is stuck, if it is stuck on one: down the spine to the head
    /// The methods of X's and the listed sorts' constructors, in the signature's declared order.
    /// The model has no `let` and no eliminator that is not applied: it states the same function by a β-redex at
    /// The model has no `let`: it states the same term by a β-redex.
    /// the model, "the declared type mentions".
    /// The motive of a sort of the signature, at indices and an element: `Unit {κ}` where it has none.
    /// The one pretype.
    /// The parameters are not kept: a constructor's value is read at its type.
    /// The position.
    /// The pretype.
    /// The questions that [`Sem::to_confirm`] was handed, in order: the clause; `Π Λ. Id …`, closed over all of Λ; how many
    /// The record.
    /// The refusal of a call in a body, if one was refused.
    /// The same eliminator at another sort of the signature: nothing, if that sort has no motive.
    /// the same up to the names of binders, with no η.
    /// The sort of X's signature in which a field's declared type ends, if it ends in one.
    /// The sorts of its signature, itself among them.
    /// The type of a neutral. `None`: the model does not know it (an opaque head).
    /// The type of a × type's next field, at values for the earlier ones.
    /// The type of c's method (14.2): `(z̄ with each hypothesis after its field) → P ū (c z̄)`; at a path
    /// The type of field k of `p : pty`, the earlier fields being p's own projections.
    /// The type of the motive that an eliminator has for `sort`, a sort of its signature: `(ȳ : Ξ) → X ps ȳ → Type κ`.
    /// The types of a declared telescope's variables, one at a time: entry k at `base` and at values
    /// The variables of zone `Ours` that are in scope, in the order in which they were made.
    /// The variables that a term names which are the crate's own binders, and which no λ, Π or × ABOVE the
    /// The witness's walk, as far as a model needs one (17.4): the value, or the type, rebuilt by its
    /// The word that stands at each span that [`Model::span`] made: a binder is named after it.
    /// The × type of these types, none of which depends on another.
    /// They convert, at this type, if the model knows it.
    /// Two lists of values along one declared telescope.
    /// Two values whose type the model does not know (an argument of a stuck derived definition):
    /// type, by the function's place in its block ([`Sem::the_function`]). A test that sets `states` fills it.
    /// type, with the element written by η for every part at a type with one element (rule 2), so
    /// typed over the earlier ones. Its constructors follow by [`Model::declare_con`].
    /// typed over the type's parameters and the earlier fields; `target` is its target's indices,
    /// Values with their types along a declared telescope.
    /// What [`Sem::seeking`] answers.
    /// What [`Sem::silent`] was told, in order: the check, the clause, and the name of what was met (`TooLong` where Λ was).
    /// What [`Sem::states_clauses`] answers: whether each clause is stated (section 13).
    /// What [`Sem::tests_leaves`] answers: whether 20.7's test is made at each leaf.
    /// What a declared target holds at a place (3.6, 19.5). `ty` is the place's declared type, as far as
    /// What the eliminator makes of a declared face's value, in the type of a path constructor's method
    /// What the model does not compute: a derived definition, a body that no test gave, by its print.
    /// where a face of its type holds.
    /// where the type is a pretype.
    /// Whether [`Model::show`] writes each variable's number after its name: two variables of one name
    /// Whether [`Sem::seeking`] has answered `false`: the note without which there is no second run
    /// Whether `v` mentions one of `xs`: a look at a spelling, for 6.4's fast yes, the witness's W1
    /// Whether a body is being read by [`Sem::read_opaque`]: a call in it is then that variable applied.
    /// Whether a field's type ends in X, after its own binders: the field is recursive (11.2). **It is
    /// Whether a hole is written in the declaration's text (16.6 (b)): then a face check that waits is
    /// Whether either check of a clause is on ([`Sem::states_clauses`], [`Sem::tests_leaves`]).
    /// Whether two dimensions are one: both in normal form, so 0, 1 or a variable.
    /// whose scope has ended without a murmur, and the real judge refuses it ("names the variable at
    /// Why a body was refused outside the match, if one was ([`Stopped::refused_outside`]).
    /// with its binder and its type over the earlier binders. It is also what `Below` computes to
    /// with the match's own binders as Δ again. That is how a test's body calls
    /// §6.7): `Id I_k[s̄] s_k C_k`. C_k is t_k, until an earlier field d on which some later field's type
    /// κ: read for that padding alone.
    /// 𝔽.
    /// 𝔽.
    /// 𝔽.
    /// 𝕀.
    /// 𝕀.
    /// 𝕀.
    alive: Vec<VarId>,
    Ap(ConId),
    App(Rc<Term>, Vec<Rc<Term>>),
    App(Val, Val),
    arena: Vec<Node>,
    Ascribe(Rc<Term>, Rc<Term>),
    Ask, Check, Client, ClosedBy, ConDecl, ConTele, Copied, Declared, Derived, Dom, ElimHead,
    Below(u8),
    below: Open,
    BelowValue(u8),
    Body(ClauseId),
    body: Val,
    Bound,
    Cof(Face),
    Cof(Face),
    Cofibrations,
    Cofibrations,
    Con(ConId, Vec<Rc<Term>>),
    Con(ConId, Vec<Val>),
    cons: Vec<ConId>,
    cons: Vec<ConInfo>,
    Convert(Option<Val>),
    Data(SortId, Vec<Rc<Term>>),
    Data(SortId, Vec<Val>, Vec<Val>),
    data: Vec<DataDecl>,
    Derived(SortId, Prim),
    Differ,
    Dim(bool),
    Dim(bool),
    dims: Vec<VarId>,
    Elim {
    Elim(Rc<ElimNode>),
    Ext {
    Ext(Vec<VarId>, Rc<Term>, Vec<(Face, Rc<Term>)>),
    ExtApp(Rc<Term>, Vec<Rc<Term>>),
    ExtApp(Val, Vec<Val>),
    ExtAt, FaceKind, FieldDecl, FieldSet, Hint, JForm, Leaf, Neutral, Open, Place, Question,
    ExtLam(Vec<VarId>, Rc<Term>),
    ExtLam(Vec<VarId>, Val),
    faces: Vec<(Face, Val, FaceKind<M>)>,
    faces: Vec<cube::Disjuncts>,
    fields: Vec<VarId>,
    fields: Vec<VarId>,
    fn a_check_is_made(&self) -> bool {
    fn a_face_check_waits(
    fn apart(&mut self, check: impl FnOnce(&mut Self)) {
    fn app(&mut self, f: Rc<Term>, args: Vec<Rc<Term>>) -> Rc<Term> {
    fn app_all(&mut self, mut f: Val, args: &[Val]) -> Ask<Val> {
    fn app_value(&mut self, f: Val, a: Val) -> Ask<Val> {
    fn apply(&mut self, f: Val, arg: Val) -> Ask<Val> {
    fn arity(&self, prim: Prim, s: SortId) -> usize {
    fn ascribe(&mut self, ty: Rc<Term>, t: Rc<Term>) -> Rc<Term> {
    fn assume(&mut self, face: Face) -> Ask<bool> {
    fn bind(&mut self, puts: &[(VarId, Val)]) -> Rho<M> {
    fn blocked(&self, v: Val) -> Option<MetaId> {
    fn body(&mut self, leaf: Leaf<M>) -> Ask<Rc<Term>> {
    fn but_for(map: &[(VarId, Val)], binders: &[VarId]) -> Vec<(VarId, Val)> {
    fn con(&mut self, c: ConId, _lv: &[u8], _ps: &[Val], fields: &[Val]) -> Val {
    fn con_at(&mut self, c: ConId, args: Vec<Val>) -> Ask<Val> {
    fn con_target(&mut self, tele: &ConTele<M>, fields: &[Val]) -> Ask<Vec<Typed<Val>>> {
    fn con_tele(&mut self, c: ConId, lv: &[u8], ps: &[Val]) -> Ask<ConTele<M>> {
    fn con_tm(
    fn conv(&mut self, a: Val, b: Val, ty: Val) -> Ask<bool> {
    fn conv_along(
    fn conv_neutral_or_not(&mut self, a: Val, b: Val) -> Ask<bool> {
    fn conv_neutrals(&mut self, a: Val, b: Val) -> Ask<Neutrals> {
    fn conv_types(&mut self, a: Val, b: Val) -> Ask<bool> {
    fn converts_plainly(&mut self, a: Val, b: Val, ty: Val) -> Ask<bool> {
    fn copy(&mut self, seg: &Segment<M>) -> Ask<Copied<M>> {
    fn data_type(&mut self, s: SortId, _lv: &[u8], ps: &[Val], indices: &[Val]) -> Val {
    fn declared(&mut self, s: SortId, _at: Span) -> Ask<Rc<Declared<M>>> {
    fn declared_by(&mut self, c: ConId, at: Span) -> Ask<Rc<Declared<M>>> {
    fn declared_facts(&self, s: SortId) -> Declared<M> {
    fn derived(&mut self, s: SortId, which: Derived<M>, lv: &[u8], _at: Span) -> Ask<Rc<Term>> {
    fn dims_equal(&mut self, a: Val, b: Val) -> Ask<bool> {
    fn elim(
    fn elim_value(&mut self, e: ElimNode) -> Ask<Val> {
    fn end_of(&self, mut ty: Val, sort: SortId) -> Option<SortId> {
    fn ends_in(&self, ty: Val, sort: SortId) -> bool {
    fn entry_type(&mut self, tele: &[VarId], base: &[(VarId, Val)], earlier: &[Val]) -> Ask<Val> {
    fn eqs_type(
    fn eval(&mut self, t: &Rc<Term>) -> Ask<Val> {
    fn eval_all(&mut self, ts: &[Rc<Term>]) -> Ask<Vec<Val>> {
    fn eval_term(&mut self, t: &Term) -> Ask<Val> {
    fn ext(&mut self, dims: &[VarId], family: Rc<Term>, faces: Vec<(Face, Rc<Term>)>) -> Rc<Term> {
    fn ext_app(&mut self, e: Rc<Term>, dims: Vec<Rc<Term>>) -> Rc<Term> {
    fn ext_app_value(&mut self, e: Val, dims: &[Val]) -> Ask<Val> {
    fn ext_apply(&mut self, e: Val, dims: &[Val]) -> Ask<Val> {
    fn ext_at_plainly(&mut self, ty: Val, dims: &[Val], _key: Key) -> Ask<ExtAt<M>> {
    fn ext_lam(&mut self, dims: &[VarId], body: Rc<Term>) -> Rc<Term> {
    fn face_of(&mut self, phi: Val) -> Face {
    fn field_type_at(&mut self, pty: Val, p: Val, k: usize) -> Ask<Option<Val>> {
    fn fields_rest_on(&mut self, _: <M as Types>::Record) -> Vec<crate::sem::FieldRests> {
    fn find_in(
    fn first_stop(&mut self) -> Stopped<M> {
    fn fresh(&mut self, ty: Val, hint: Hint<M>) -> (VarId, Val) {
    fn fresh_dims(&mut self, hints: &[Hint<M>]) -> Vec<(VarId, Val)> {
    fn fresh_for(&mut self, dims: &[VarId]) -> (Vec<(VarId, Val)>, Vec<Val>) {
    fn halt<R>(&mut self, halt: Halt) -> Ask<R> {
    fn here(&self) {}
    fn hold_the_level(&mut self, what: &str, level: u8, ty: impl FnOnce(&mut Model) -> Ask<Val>) {
    fn id(&mut self, level: u8, ty: Rc<Term>, a: Rc<Term>, b: Rc<Term>) -> Rc<Term> {
    fn id_type(&mut self, level: u8, ty: Val, a: Val, b: Val) -> Val {
    fn image(&mut self, e: &ElimNode, hypotheses: &[(VarId, Val)], v: Val) -> Ask<Val> {
    fn inert_spine(
    fn inst(&mut self, c: Clo, arg: Val) -> Ask<Val> {
    fn is_refl(&self, v: Val) -> bool {
    fn j(
    fn j_value(
    fn lam(&mut self, x: VarId, body: Rc<Term>) -> Rc<Term> {
    fn let_eliminator(
    fn let_in(&mut self, x: VarId, _ty: Rc<Term>, value: Rc<Term>, body: Rc<Term>) -> Rc<Term> {
    fn listed_cons(&self, e: &ElimNode) -> Vec<ConId> {
    fn lives_before_answered(
    fn lv_absorbs(&mut self, big: u8, small: u8) -> Ask<bool> {
    fn lv_join(&mut self, a: u8, b: u8) -> u8 {
    fn mentions(&self, v: Val, xs: &[VarId]) -> bool {
    fn method_type(&mut self, c: ConId, head: &ElimHead<M>, earlier: &[Rc<Term>]) -> Ask<Val> {
    fn method_type_value(&mut self, e: &ElimNode, c: ConId) -> Ask<Val> {
    fn motive_at(&mut self, e: &ElimNode, member: SortId, args: &[Val]) -> Ask<Val> {
    fn motive_type_value(&mut self, e: &ElimNode, sort: SortId) -> Ask<Val> {
    fn motives(&mut self, head: &ElimHead<M>) -> Vec<Rc<Term>> {
    fn name_for(&self, hint: Hint<M>, plain: &str) -> String {
    fn names_among(&self, v: Val, fields: &[VarId]) -> FieldSet {
    fn neutral_plainly(&mut self, v: Typed<Val>, _key: Key) -> Ask<Option<Neutral<M>>> {
    fn new_var(&mut self, name: &str, ty: Val, zone: Zone) -> VarId {
    fn node(&self, v: Val) -> &Node {
    fn node_of(
    fn one_dimension(&self, r: Val, s: Val) -> bool {
    fn one_element_plainly(&mut self, ty: Val) -> Ask<bool> {
    fn out_value(&mut self, x: Val) -> Ask<Val> {
    fn over_a_field(
    fn padded(
    fn params_of_data(&self, s: SortId, ps: &[Val]) -> Vec<(VarId, Val)> {
    fn params_of_record(&self, r: RecId, ps: &[Val]) -> Vec<(VarId, Val)> {
    fn pi(&mut self, x: VarId, dom: Rc<Term>, cod: Rc<Term>) -> Rc<Term> {
    fn pi_dim(&mut self, x: VarId, cod: Rc<Term>) -> Rc<Term> {
    fn place_of(&self, v: Val, ty: Option<Val>, fields: &[VarId]) -> Place<M> {
    fn prim_value(&mut self, prim: Prim, s: SortId, args: Vec<Val>) -> Ask<Val> {
    fn probe(&mut self, ty: Val) -> Val {
    fn probe_stack(&mut self) {
    fn product(&mut self, parts: Vec<Rc<Term>>) -> Rc<Term> {
    fn proj(&mut self, t: Rc<Term>, f: FieldId) -> Rc<Term> {
    fn proj_nth(&mut self, t: Rc<Term>, n: usize) -> Rc<Term> {
    fn proj_value(&mut self, p: Val, k: usize) -> Val {
    fn project(&mut self, v: Val, f: FieldId) -> Ask<Val> {
    fn put(&mut self, node: Node) -> Val {
    fn quote(&mut self, v: Val) -> Ask<Rc<Term>> {
    fn read_back(&self, v: Val) -> Rc<Term> {
    fn read_back_all(&self, vs: &[Val]) -> Vec<Rc<Term>> {
    fn read_opaque(&mut self, reading: Reading<M>) -> Ask<Rc<Term>> {
    fn refl(&mut self) -> Rc<Term> {
    fn refl_at(&mut self, _ty: Val, _a: Val) -> Val {
    fn renamed(&mut self, pairs: Vec<(VarId, VarId)>, body: Rc<Term>) -> Rc<Term> {
    fn same(&mut self, a: Val, b: Val) -> Ask<bool> {
    fn same_all(&mut self, xs: &[Val], ys: &[Val]) -> Ask<bool> {
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
    fn seeking(&self) -> bool {
    fn shared(&mut self, term: Rc<Term>, ty: Rc<Term>) -> Ask<Rc<Term>> {
    fn shown_name(&self, x: VarId) -> String {
    fn sigma(&mut self, parts: Vec<(VarId, Rc<Term>)>) -> Rc<Term> {
    fn sigma_field(&mut self, fields: &[(VarId, Val)], earlier: &[Val]) -> Ask<Val> {
    fn silent(&mut self, check: Check, clause: ClauseId, why: Silent<Failed<M, ()>>) {
    fn sort(&mut self, ty: Val) -> Ask<SortOf<u8>> {
    fn stands_for_what_is_owed(
    fn states_clauses(&self) -> bool {
    fn steps_beside(&mut self, head: &ElimHead<M>, given: &[(SortId, Rc<Term>)]) -> Vec<Rc<Term>> {
    fn subst(&mut self, v: Val, map: &[(VarId, Val)]) -> Ask<Val> {
    fn subst_all(&mut self, vs: &[Val], map: &[(VarId, Val)]) -> Ask<Vec<Val>> {
    fn subst_beneath(&mut self, binder: VarId, v: Val, map: &[(VarId, Val)]) -> Ask<Val> {
    fn surely_free_of(&mut self, v: Val, seg: &Segment<M>, _key: Key) -> bool {
    fn tele_of(&self, tele: &Tele<M>) -> (Vec<VarId>, Vec<(VarId, Val)>) {
    fn tele_rest(&mut self, tele: &Tele<M>, earlier: &[Val]) -> Ask<Val> {
    fn tele_type(&mut self, tele: &Tele<M>, earlier: &[Val]) -> Ask<Val> {
    fn tests_leaves(&self) -> bool {
    fn the_element(&mut self, ty: Val) -> Ask<Option<Val>> {
    fn the_faces_of_a_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
    fn the_function(&mut self, of: FunctionId) -> Rc<Term> {
    fn tick(&mut self) -> Ask<()> {
    fn to_confirm(&mut self, question: Question<M>, _if_not: Option<Failed<M, ()>>) -> Ask<()> {
    fn tr_value(&mut self, ty: Val, a: Val, family: Val, b: Val, e: Val, t: Val) -> Ask<Val> {
    fn tuple(&mut self, _ty: Val, fields: &[Val]) -> Val {
    fn tuple_tm(&mut self, fields: Vec<Rc<Term>>) -> Rc<Term> {
    fn turned_to(&self, e: &ElimNode, member: SortId) -> Option<ElimNode> {
    fn type_head_plainly(&mut self, ty: Val, _key: Key) -> Ask<TypeHead<M>> {
    fn type_is_inert_plainly(&mut self, ty: Val, _key: Key) -> Ask<bool> {
    fn type_of_neutral(&mut self, v: Val) -> Ask<Option<Val>> {
    fn typed_along(
    fn types_convert_plainly(&mut self, a: Val, b: Val) -> Ask<bool> {
    fn under(&mut self, v: Val, rho: &Rho<M>) -> Ask<Val> {
    fn under_each_disjunct(
    fn under_face(&mut self, face: Face, rho: &Rho<M>) -> Ask<Face> {
    fn unit(&mut self, lv: u8) -> Rc<Term> {
    fn universe(&mut self, lv: u8) -> Rc<Term> {
    fn value_head_plainly(&mut self, v: Typed<Val>, _key: Key) -> Ask<ValueHead<M>> {
    fn var(&mut self, x: VarId) -> Rc<Term> {
    fn vars_of(seg: &Segment<M>) -> Vec<VarId> {
    fn walk(&mut self, v: Val, ty: Option<Val>) -> Ask<Val> {
    fn walk_along(&mut self, tele: &[VarId], base: &[(VarId, Val)], vs: &[Val]) -> Ask<Vec<Val>> {
    fn witness_plainly(
    halted: Option<Halt>,
    implicit: Vec<bool>,
    indices: Vec<Val>,
    indices: Vec<VarId>,
    InS(Rc<Term>),
    InS(Val),
    Interval,
    Interval,
    J {
    J(JForm, [Rc<Term>; 6]),
    Lam(VarId, Rc<Term>),
    Lam(VarId, Val),
    level: u8,
    level: u8,
    level: u8,
    Limit,
    Meta(MetaId),
    Meta(MetaId),
    methods: Vec<Val>,
    motive: Val,
    name: String,
    name: String,
    name: String,
    name: String,
    Named(Rc<str>),
    NoConfusion(u8),
    NoWitness(Typed<Val>, VarId, Client),
    Opaque(Rc<str>),
    Ours,
    Outer,
    OutS(Rc<Term>),
    OutS(Val),
    Outside,
    params: Vec<VarId>,
    params: Vec<VarId>,
    Pi {
    Pi(VarId, Rc<Term>, Rc<Term>),
    Pretype,
    Pretype,
    Prim(Prim, SortId, Vec<Val>),
    Proj(Rc<Term>, usize),
    Proj(Val, usize),
    Proof,
    Proof,
    Proofs(Face),
    Proofs(Face),
    ps: Vec<Val>,
    pub bodies: Vec<(ClauseId, BodyOf)>,
    pub fn arrow(&mut self, dom: Val, cod: Val) -> Val {
    pub fn aside<R>(&mut self, f: impl FnOnce(&mut Model) -> R) -> (R, Option<MetaId>) {
    pub fn close_below(&mut self, sort: SortId, by: ClosedBy) {
    pub fn cofibrations(&mut self) -> Val {
    pub fn con_value(&mut self, con: ConId, fields: Vec<Val>) -> Val {
    pub fn data_value(&mut self, sort: SortId, ps: Vec<Val>, indices: Vec<Val>) -> Val {
    pub fn declare_con(
    pub fn declare_data(
    pub fn declare_faces(&mut self, con: ConId, dims: Vec<VarId>, faces: Vec<(Face, Val)>) {
    pub fn declare_record(
    pub fn declare_together(&mut self, sorts: &[SortId]) {
    pub fn end(&mut self, one: bool) -> Val {
    pub fn ext_lam_value(&mut self, dims: Vec<VarId>, body: Val) -> Val {
    pub fn ext_value(&mut self, dims: Vec<VarId>, family: Val, faces: Vec<(Face, Val)>) -> Val {
    pub fn face_value(&mut self, face: Face) -> Val {
    pub fn field(&self, rec: RecId, index: usize) -> FieldId {
    pub fn generic(&mut self, name: &str, ty: Val) -> (VarId, Val) {
    pub fn instance(&mut self, v: Val, sigma: &[(VarId, Val)]) -> Ask<Val> {
    pub fn interval(&mut self) -> Val {
    pub fn lam_value(&mut self, x: VarId, body: Val) -> Val {
    pub fn meta(&mut self, m: MetaId) -> Val {
    pub fn new() -> Model {
    pub fn outer(&mut self, name: &str, ty: Val) -> (VarId, Val) {
    pub fn pi_value(&mut self, x: VarId, cod: Val) -> Val {
    pub fn pretype(&mut self) -> Val {
    pub fn proofs(&mut self, face: Face) -> Val {
    pub fn record_value(&mut self, rec: RecId, ps: Vec<Val>) -> Val {
    pub fn refuse_outside<R>(&mut self, why: String) -> Ask<R> {
    pub fn show(&self, v: Val) -> String {
    pub fn show_term(&self, t: &Term) -> String {
    pub fn sigma_value(&mut self, types: Vec<Val>) -> Val {
    pub fn span(&mut self, word: &str) -> Span {
    pub fn sub_value(&mut self, ty: Val, faces: Vec<(Face, Val)>) -> Val {
    pub fn tuple_value(&mut self, fields: Vec<Val>) -> Val {
    pub fn unbound(&self, t: &Term) -> Vec<VarId> {
    pub fn universe_value(&mut self, level: u8) -> Val {
    pub fn var_value(&mut self, x: VarId) -> Val {
    pub fuel: u64,
    pub index: usize,
    pub numbered: bool,
    pub opaque: Vec<(VarId, Val)>,
    pub owed_face_checks: u32,
    pub probes: u32,
    pub questions: Vec<(ClauseId, Rc<Term>, usize, Check)>,
    pub reading_opaque: bool,
    pub rec: RecId,
    pub refused_call: Option<Failed<M, ()>>,
    pub said_outside: Option<String>,
    pub second_run: bool,
    pub silent: Vec<(Check, ClauseId, String)>,
    pub sketch: bool,
    pub states: bool,
    pub stood_for: u32,
    pub tests_leaves: bool,
    pub unsought: Cell<bool>,
    Reading, Recursive, Rho, SegEntry, Segment, Sem, Silent, SortOf, Subject, Tele, TeleOf,
    RecBelow(u8),
    Record(RecId, Vec<Rc<Term>>),
    Record(RecId, Vec<Val>),
    records: Vec<RecDecl>,
    Refl,
    restricted: Vec<(VarId, Val)>,
    scrutinee: Val,
    shelved: Vec<Vec<VarId>>,
    siblings: Vec<(SortId, Val)>,
    Sigma(Vec<(VarId, Rc<Term>)>),
    Sigma(Vec<(VarId, Val)>),
    signature: Vec<SortId>,
    sort: SortId,
    sort: SortId,
    Sub {
    Sub(Rc<Term>, Vec<(Face, Rc<Term>)>),
    target: Vec<Val>,
    Tuple(Vec<Rc<Term>>),
    Tuple(Vec<Val>),
    ty: Val,
    type At = Span;
    type Clo = Clo;
    type Cof = Face;
    type Con = ConId;
    type Field = FieldId;
    type Here = ();
    type Kernel = ();
    type Limit = Steps;
    type Lv = u8;
    type Meta = MetaId;
    type Record = RecId;
    type Sort = SortId;
    type T = M;
    type Tm = Rc<Term>;
    type V = Val;
    type Var = VarId;
    TypeHead, Typed, Types, ValueHead, Waited,
    Unit(u8),
    Unit(u8),
    Universe(u8),
    Universe(u8),
    Var(VarId),
    Var(VarId),
    var: VarId,
    vars: Vec<VarInfo>,
    Waits(MetaId),
    words: Vec<String>,
    zone: Zone,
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
    }
    },
    },
    },
    },
    },
#[cfg(test)]
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Debug)]
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// Building: variables, declarations, values
// Conversion: type-directed, with η at records, at the unit type and at functions
// Copyright 2026 Anthropic PBC
// Declared facts (2.8, 19.5): the one place where a declaration's own terms are read
// Evaluation: substitution that keeps normal forms
// SPDX-License-Identifier: Apache-2.0
// Stops
// Terms: read-back, evaluation, print
// The interface
//!
//!
//!
//!
//!
//! ([`Prim`]), so a test can ask of an emitted term that each clause holds by `refl`.
//! **Dimensions** ([`cube`]): 𝕀 with 0, 1 and variables; faces, 𝔽 and `[φ]`; a context restricted to a face;
//! **How a value is held.** A [`Val`] is a position in the model's arena of nodes, each in normal form.
//! **What it has not:** a type checker ([`Sem::debug_check`] is as provided). A stuck
//! **What it has.** Typed terms over variables of Γ ([`Model::outer`]) and of Δ ([`Sem::fresh`]); data
//! [`prelude`] has ℕ, Bool, ⊥, Vec, Fin, Le and Id); record types with η, the unit type ⊤ among them;
//! `A [ φ ↦ u ]`, with what goes in and comes out, which the surface text does not write.
//! `no_confusion` at one constructor on both sides has no type that the model knows, so what it is
//! A binder's variable has a number of its own, used once; a binder is only ever opened at a fresh
//! A small model of [`Sem`], with no kernel: so that every module of this crate can be tested alone.
//! and one pretype; metavariables that block. Conversion is type-directed, on normal forms. Values
//! applied to is compared with no η.
//! can be put for OUTER variables ([`Model::instance`]), so that a test can hold a derivation at an
//! declared face's value where the face holds, and the eliminator at them (14.2). **No Kan operation:**
//! eliminators, which compute at a constructor; universes,
//! extension types, with their boundary met at a neutral too; path constructors, which compute to a
//! field is opaque, and of the kind Composite, at which section 14 only ever refuses. **Cubical subtypes**
//! no `coe`, no `hcom`, no `V`; a declared face whose value is none of a constructor applied or a recursive
//! open text against one at an instance (Law 2). Stops are sticky (19.7); a limit is a count of
//! steps ([`Model::fuel`]). A term ([`Term`]) is a plain tree, which the model's own tests can print.
//! The derived definitions (`no_confusion`, `ap_c`, `Below`, `rec_below`) compute by 9.6's equations
//! types with parameters and indices from a table that is easy to add to ([`Model::declare_data`];
//! variable or at an argument, so substitution needs no renaming.
//! Π types with η, λ and neutral applications (`g a`); J and J', which compute at `refl`, and
/// A declared constructor.
/// A declared data type.
/// A declared record type.
/// A derived definition of a data type (9.6), as the model computes it.
/// A field of a declared record type, by its position.
/// A metavariable.
/// A node of the arena: a normal form.
/// A span of text: a number that a test chooses.
/// A value under one binder.
/// A value: a position in the arena.
/// A variable, of any zone. (The order is that in which they were made.)
/// An emitted term: a plain tree.
/// How a test gives a clause its body: from the leaf, a term.
/// The model's family of types: a marker.
/// The model's one limit.
/// The model.
/// The parts of a stuck eliminator: `elim_X ps P m̄ ē x`.
/// The record of a [`FieldId`] of a record type that has no declaration (what `Below` computes to).
/// What stopped the match first.
/// What the comparison of two neutrals gives.
/// Where a variable comes from.
enum Halt {
enum Neutrals {
enum Node {
enum Zone {
impl Model {
impl Model {
impl Model {
impl Model {
impl Model {
impl Model {
impl Sem for Model {
impl Types for M {
mod fixtures;
mod tests;
pub const NO_DECLARATION: RecId = RecId(u32::MAX);
pub enum Prim {
pub enum Term {
pub mod cube;
pub mod prelude;
pub mod print;
pub mod read;
pub struct Clo {
pub struct ConId(u32);
pub struct FieldId {
pub struct M;
pub struct MetaId(pub u32);
pub struct Model {
pub struct RecId(u32);
pub struct SortId(u32);
pub struct Span(pub u32);
pub struct Steps;
pub struct Val(u32);
pub struct VarId(u32);
pub type BodyOf = Rc<dyn Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>>>;
pub use cube::Face;
struct ConInfo {
struct DataDecl {
struct ElimNode {
struct RecDecl {
struct VarInfo {
use crate::judge::Key;
use crate::sem::Bound;
use crate::sem::{
use crate::state::{Label, Nodes};
use crate::stop::{Stop, Stopped};
use crate::text::{ClauseId, Form, FunctionId};
use crate::why::{Failed, Fault};
use std::cell::Cell;
use std::rc::Rc;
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
}
}
}
}
}
}
};
