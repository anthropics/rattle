




































































                                (ix as usize <= size).then(|| b.var(ix)).ok_or(UNBOUND),
                                *it,
                                *slot = *it;
                                .chain(faces.iter().map(|&k| nodes[k as usize].tm)),
                                .into_iter()
                                lists[row] = b.list(all).0;
                                TERM | R | PHI,
                            );
                            *it = leaf(
                            ..self.reference(*it, [outer, k, count, l], kids, own)?
                            .ok_or(LITERAL),
                            0
                            [family.tm]
                            _ => 0,
                            _ => new.push((i, found)),
                            _ if !keyed || found.node.places == 0 => {}
                            CON => *row = found,
                            CON => crate::reads::LITERAL,
                            ELIM => crate::reads::MARKS,
                            if g.terms.list(List(lists[row])) != all || cfg!(antt_plain_way) {
                            if let Some(slot) = vars.get_mut(ix as usize) {
                            key,
                            let (n, inner) = terms.lams(Tm(body));
                            let row = all.iter().fold(0, |h, &l| step(h, l)) as usize % SEEN;
                            lists[row]
                            ops.extend([n + 1, inner.0]);
                            part(&nodes[ks[0] as usize], 0),
                            part(&nodes[ks[0] as usize], 1),
                            return Err(CUT);
                            || proof && exact && terms.mask(Tm(body)) & 1 == 1 =>
                            }
                            }
                        % SEEN];
                        (*op, head) = (nodes[head.len as usize].tm, &nodes[head.at as usize]);
                        (it.places, it.why, it.tm) = (0, SCOPE, 0);
                        );
                        );
                        *it,
                        .inspect(|sort| named.push((i, sort.0 | crate::reads::LITERAL)));
                        .sort_of(of)
                        // (a declaration's flag goes by its own text: whatever it names may read symbols)
                        0
                        0
                        [] => 0,
                        [l] if tag == TYPE => l,
                        _ => 1,
                        _ => b.node(tag, 0, ops),
                        _ => n == if tag == VIN { 6 } else { 5 },
                        _ => PHI | N,
                        _ => r.u32()?,
                        _ => {}
                        _ if ops[from..].contains(&0)
                        b.node(APP, 0, ops)
                        BOX => n >= 4 && n % 3 == 1,
                        COFSYM => 0,
                        continue;
                        depth += 1;
                        doms: self.tele(doms, depth)?,
                        EXTAPP => n >= 2,
                        Field::Ext(self.root(ty, T, depth - 1, 0)?)
                        found = Seen {
                        found.node.at = it.at;
                        HCOM | CAP => n >= 4 && n % 2 == 0,
                        I0 | I1 => R | N,
                        indices: self.terms(indices, depth + doms.len())?,
                        ITYPE | COFTYPE => D,
                        key[1] as u32 ^ (key[1] >> 31) as u32,
                        kid(r)?;
                        kids.push(Self::level_at(self.told, b, r)?.map_or(u32::MAX, |l| l.0));
                        kids.truncate(it.at as usize);
                        LAM | ILAM | CLAM | LAMP => {
                        let (family, faces) = (
                        LET => 3,
                        let faces = &kids[faces.at as usize..][..faces.len as usize];
                        let met = match tag {
                        let Node::Pi(_, a) = g.terms.node(ty) else {
                        match tag {
                        named.push((i, found.item | met));
                        names.push(Self::name_at(self.told, b, r)?);
                        None => {
                        o.outer == outer && matches!(tag, DATATY | ELIM | PATHCON | CON)
                        ops.extend(
                        ops.extend(ks.iter().filter_map(|&k| inside(k)).map(|x| x.tm));
                        PI => 2,
                        PRF => N,
                        r.u32()?
                        RECTY | REC | PROJ | CON | EXT => ops.push(it.n),
                        ref all => {
                        ref all if all.contains(&u32::MAX) => u32::MAX,
                        return Err(CUT);
                        self.flags |= SYM;
                        self.meter.tick(1);
                        Some(&nodes[k as usize]).map(|x| if x.tag == BIND { part(x, 0) } else { x })
                        Some(near) => *it = *near,
                        sort.and_then(|d| literal(b, of, payload, g.sym(d.0)))
                        sort: *sort,
                        SPEC => b.app(Tm(ops[0]), words_as(&ops[1..])).0,
                        SPEC => n >= 1,
                        step(outer, k << 6 | u32::from(tag)),
                        SYS => n % 2 == 0,
                        TCOE => n >= 4,
                        TERM,
                        ty = a;
                        TYPE => 1,
                        u64::from(count) << 32 | u64::from(l),
                        u64::from(tag) | u64::from(k.min(1 << 24)) << 7 | u64::from(outer) << 32,
                        whole &= *op != 0;
                        {
                        }
                        }
                        }
                        }
                        }
                        };
                        };
                        };
                    &kids[it.at as usize..][..it.len as usize],
                    &nodes[i as usize],
                    &RawField::Ext(ty) => {
                    (0, _) => numbers(r, 1),
                    (it.at, it.len) = (r.back(i)?, r.back(i)?);
                    (it.own, it.why) = (f.own.max(x.own), f.why.max(x.why));
                    (self.whole, self.need) = (self.whole | its.whole(), self.need.max(def.levels));
                    ) as usize
                    );
                    *it = found.node;
                    *it = leaf(
                    *it = leaf(*it, K, (def.levels <= arity).then_some(ty).ok_or(SCOPE));
                    *it = leaf(*it, places, Ok(Tm(t)));
                    ..it
                    .get(k as usize)
                    .map(|c| (c.fields.len() as u32, c.dims > 0)),
                    // a proof variable may stand nowhere: the mask tells, or else the walk
                    // its child is what stands inside the whole run of binders
                    0
                    0
                    0
                    [nodes[i as usize].at, nodes[i as usize].len],
                    ];
                    _ => &kids[it.at as usize..][..it.len as usize],
                    _ => tele(r).and_then(|()| numbers(r, 1)).and_then(|()| run(r)),
                    _ if tag == TYPE => 0,
                    _ if todo[bit(i).0] & bit(i).1 == 0 => &[],
                    APP => &pair[..],
                    bound,
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    count
                    derived: OnceLock::new(),
                    either(parts(T), parts(K))
                    for _ in 0..if tag == CON { 0 } else { count } {
                    for _ in 0..r.u32()? {
                    for _ in 0..r.u32()? {
                    for op in ops[1..].iter_mut().rev() {
                    if found.scope > arity {
                    if keyed && found.key == key && found.node.places != 0 && !cfg!(antt_plain_way)
                    if tag != CON {
                    if tag != TYPE && own.is_none() {
                    if tag == EXT {
                    if whole && head.tm != 0 {
                    it.n = b.labels(&names).0;
                    it.n = if run { inside.n + 1 } else { 1 };
                    it.n = if spine & !full { f.n + 1 } else { 1 };
                    it.n = Self::name_at(self.told, b, r)?.0;
                    it.n as u8,
                    it.places = term((f.places & T != 0) & (x.places & N != 0));
                    it.room = if spine & full { it.room } else { f.room };
                    it.tag = LIT;
                    it.tag,
                    kid(r)?;
                    kids.push(if run { kids[inside.at as usize] } else { k });
                    let (_, k) = (Self::name_at(self.told, b, r)?, r.back(i)?);
                    let (Decl::Def(def), its) = (&g.item(id).decl, &g.item(id).mentions) else {
                    let (f, x) = (&nodes[it.at as usize], &nodes[it.len as usize]);
                    let (family, faces) = (part(raw(0), 0), part(raw(0), 1));
                    let (mut head, mut whole) = (&it, true);
                    let (of, payload) = (extension(r.bytes()?).ok_or(CUT)?, r.bytes()?);
                    let (spine, full) = (f.tag == APP, f.n >= f.room);
                    let body = ks.last().and_then(|&k| inside(k)).map_or(0, |x| x.tm);
                    let count = match tag {
                    let counted = match tag {
                    let def_of = |it: u32| matches!(g.item(it & !MARKS).decl, Decl::Def(_));
                    let doms = r.list(|r| r.text().and_then(|_| root(r)))?;
                    let exact = terms.flags(Tm(body)) & FUZZY == 0;
                    let from = ops.len();
                    let id = g.standing(0, r.u32()?).ok_or(CUT)?.0;
                    let inside = nodes[k as usize];
                    let inside = |k: u32| {
                    let ix = r.u32()?;
                    let k = if matches!(tag, DATATY | ELIM | PATHCON | CON) {
                    let key = [
                    let keyed = own.is_none() && k < 1 << 24;
                    let ks = &kids[it.at as usize..][..it.len as usize];
                    let l = match kids[it.at as usize..] {
                    let listed = |it: u32| if its.whole() && def_of(it) { LISTED } else { 0 };
                    let mut found = *row;
                    let mut names = Vec::new();
                    let mut ty = def.ty;
                    let n = r.u32()?;
                    let ops = &mut spine[..=it.n as usize];
                    let outer = if tag == TYPE { 0 } else { r.u32()? };
                    let own = own.filter(|o| {
                    let parts = |place| (1..n).step_by(2).all(|k| at(k, place));
                    let places = match tag {
                    let proof = tag == LAMP || tag == PI && nodes[ks[0] as usize].tag == PRFTYPE;
                    let row = &mut seen[step(
                    let run = inside.tag == EXT;
                    let sort = g
                    let t = b.node(tag, 0, &[]);
                    let tube = |k| at(k, PHI) && bound(k + 1, T) && (width == 2 || at(k + 2, T));
                    let width = if tag == BOX { 3 } else { 2 };
                    match tag {
                    match tag {
                    match tag {
                    match vars.get(ix as usize).filter(|x| x.tm != 0) {
                    named.extend(its.own().iter().map(|&it| (i | listed(it), it)));
                    named.push((i, id));
                    None => g.sym(id),
                    numbers(r, 1 + u64::from(!matches!(tag, DEF | RECORDTY)))?;
                    numbers(r, 1).and_then(|()| run(r))?;
                    Ok(RawField::Rec(doms, r.u32()?, r.list(&mut root)?))
                    ops[0] = head.tm;
                    places,
                    r.list(field)?;
                    r.list(|r| Loader::level_at(told, b, r))?;
                    r.texts().and_then(|_| run(r))
                    rank: [(rank >> 64) as u64, rank as u64],
                    RawField::Rec(doms, sort, indices) => Field::Rec {
                    self.cube |= matches!(tag, ITYPE | COFTYPE);
                    self.cube |= proof && !exact;
                    self.flags |= sort.map_or(0, |_| SYM);
                    self.need = self.need.max(found.scope);
                    self.root(m, T, depth, k + 1)?,
                    self.root(p, PHI, depth, k + 1)?,
                    Self::name_at(self.told, b, r)?;
                    Some(_) => self.flags,
                    spine.resize(spine.len().max(it.n as usize + 1), 0);
                    tele(r)?;
                    term((4..n).step_by(width).all(tube))
                    term(all(0, T))
                    term(family.places & faces.places & T != 0 && faces.tag == SYS)
                    tm: t.0,
                    VAR | TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM | LIT => &[],
                    want(counted, CUT.0).map(|()| n)?
                    want(g.terms.closed(ty), CUT.0)?;
                    want_node(todo, it.at, f, it.n == 1);
                    want_node(todo, it.len, x, true);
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
                    } else {
                    } else {
                    } else {
                    } else {
                    });
                    },
                    };
                    };
                    };
                    };
                    };
                    };
                    };
                && (listed || at == x.0)
                && (under.is_empty() || todo[bit(at).0] & bit(at).1 != 0)
                &[first],
                (0, _) => Ok(RawField::Ext(root(r)?)),
                (1, _) => {
                (it.n, it.len) = ((sym | if scope > 0 { LEVEL } else { 0 }).into(), len as u32);
                (own.max(raw(k).own), why.max(raw(k).why))
                (r.u32()?, r.list(&mut root)?, r.texts()?, r.list(&mut root)?);
                ),
                );
                ..Buffers::default()
                ..found
                ..Raw::default()
                .0
                .as_chunks()
                .boundary
                .collect::<Res<_>>()?;
                .extend((at == told.levels.len()).then_some(level));
                .iter()
                .map(face)
                .tick_steps(copied.saturating_sub(MAX_ARGS) as u64);
                [a, face]
                [Body::Axiom, Body::Sealed, Body::Late][usize::from(kind) / 2],
                ])
                _ => 0,
                _ => 0,
                _ => Class::Term,
                _ => Err(CUT),
                _ => return Err(CUT),
                _ => return Err(CUT),
                _ => T,
                _ => tag >= COFEQ,
                _ if it.places == 0 => 0,
                APP => it.n as usize,
                APP => {
                APP => {
                at: kids.len() as u32,
                below.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
                boundary,
                boundary,
                Class::Cof => place & (PHI | N) != 0,
                Class::Dim => place & (R | N) != 0,
                Class::Proof => false,
                Class::Term => place & TERM != 0,
                COE | FCOE => term(ends() && bound(2, T) && at(3, T)),
                COE | FCOE | VTY => 4,
                COE | FCOE | VTY => numbers(r, 4)?,
                COFAND | COFOR if all(0, PHI) => PHI | N,
                COFEQ if ends() => PHI | N,
                CON => numbers(r, 2).and_then(|()| run(r))?,
                CON if it.places == 0 => 0,
                d.cons
                d.first_con.0,
                d.levels,
                Decl::Symbol(Symbol {
                DEF | RECORDTY | DATATY | ELIM | PATHCON => {
                dims,
                dims: c.dims,
                Err(why) => Raw { why, ..it },
                EXT => ops.len(),
                EXT => {
                EXT if raw(0).tag == EXTBODY => {
                EXTAPP => term(at(0, T) && all(1, R)),
                EXTAPP | SYS | TCOE | HCOM | VIN | VPROJ | BOX | CAP | SPEC => run(r)?,
                EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => {
                false => walked.map_err(|_| No(why(0)))?,
                fields,
                fields.push(match f {
                fields: fields.into(),
                HCOM | CAP | BOX if ends() && at(2, T) && at(3, T) => {
                if part % 16 == 3 {
                indices,
                indices,
                indices: self.tele(s, np)?,
                INS | OUTS => false,
                it.places = if tag == COFSYM { PHI | N } else { TERM };
                it.room = (d.params.len() + d.sorts.len() + d.cons.len()) as u32;
                ITYPE | COFTYPE | I0 | I1 | COFTOP | COFBOT | PRF => {
                ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => {}
                kids.extend(&ops[..len]);
                kids.push(k);
                kids.push(k);
                LAM | BIND | ILAM | CLAM | EXT | EXTLAM => name(r).and_then(|()| numbers(r, 1))?,
                LAM | ILAM | CLAM | EXTLAM | PROJ | INS | OUTS | CON | RECTY | REC => {
                LAMP => term(at(0, PHI) && at(1, T)),
                let (it, pair) = (
                LET => either(at(0, K) && all(1, T), at(0, K) && at(1, T) && at(2, K)),
                let [a, face, term] = [0, 1, 2].map(|k| self.buf.kids[whole.at as usize + k]);
                let below = match it.tag {
                let field = |r: &mut Reader| match (r.u8()?, r.text()?) {
                let indices = d.sorts[k as usize].indices.len() as u32;
                let k = r.back(i)?;
                let k = r.back(i)?;
                let kind = (r.texts()?, r.rank()?, r.u8()?).2;
                let kind = (run(r)?, r.texts()?, r.u8()?).2;
                let more = a >> 7;
                let sym = match own {
                LET | PI => name(r).and_then(|()| numbers(r, 2 + u64::from(tag == LET)))?,
                LET | PI | LAM | BIND | ILAM | CLAM | EXTLAM => {
                levels as u32 ^ (levels >> 31) as u32,
                lists: take(&mut self.lists),
                LIT => _ = (r.bytes()?, r.bytes()?),
                LIT => {
                node: nodes[i as usize],
                Node::And(..) | Node::Or(..) | Node::PrfSort(_) => PHI,
                Node::App(..) if k > 0 => N,
                Node::App(..) if place == S => [S, T][k.min(1)],
                Node::Box(..) if k >= 4 && k % 3 == 1 => PHI,
                Node::Coe(_) | Node::FCoe(_) | Node::TCoe(..) if k < 2 => R,
                Node::CofSort => Class::Cof,
                Node::Eq(..) => R,
                Node::ExtApp(..) if k > 0 => R,
                Node::HCom(..) | Node::Cap(..) if k >= 4 && k % 2 == 0 => PHI,
                Node::HCom(..) | Node::Cap(..) | Node::Box(..) if k < 2 => R,
                Node::Interval => Class::Dim,
                Node::Lam(Binder::Proof(_), _) if k == 0 => PHI,
                Node::PrfSort(_) => Class::Proof,
                Node::Sub(..) if k == 1 => PHI,
                Node::Sys(_) if k % 2 == 0 => PHI,
                Node::TCoe(..) if k == 2 => S,
                Node::V(_) | Node::VIn(_) | Node::VProj(_) if k == 0 => R,
                nodes[i].places = 0;
                numbers(r, 1 + u64::from(kind == 0))?
                numbers(r, 1)?;
                numbers(r, 2 + u64::from(kind == 2))?
                Ok(())
                Ok([
                Ok(t) => Raw {
                Ok(u64::from(a & 127) | u64::from(b * more) << 7)
                ops(d.levels + 1, [id, k, l, it.room, indices])
                outer,
                pen: take(&mut self.pen),
                PI => either(all(0, T), at(0, D) && at(1, K)),
                PRFTYPE if at(0, PHI) => D,
                PRFTYPE | COFAND | COFOR | LAMP | SUBTY | SYS => (0..n).any(|k| raw(k).tag == VAR),
                PRFTYPE | INS | OUTS => 1,
                PROJ => numbers(r, 1).and_then(|()| name(r))?,
                PROJ => {
                r.list(tele)?;
                r.list(|r| numbers(r, 2))?;
                r.list(|r| {
                r.texts()?;
                RECTY | REC => _ = r.list(|r| name(r).and_then(|()| numbers(r, 1)))?,
                RECTY | REC => {
                return Some(b.mk(Node::Nat(digit(payload))));
                return want(shift < 126 || b < 4, CUT.0).map(|()| v);
                return want(shift < 63 || b < 2, CUT.0).map(|()| v);
                room: MAX_ARGS as u32,
                scope = needs.unwrap_or(0);
                seen: take(&mut self.seen),
                self.0 = &self.0[1 + usize::from(more)..];
                self.buf.scope.clear();
                self.closed([(first, K)], levels)?[0],
                self.g.terms.level_scope(l) <= arity,
                self.opening = Some([face, term]);
                self.push(class);
                self.walk(g, meter, c, T)?;
                self.walk(g, meter, face, PHI)?;
                self.walk(g, meter, part, T)?;
                self.window.map(|w| w & g.terms.mask(t) & !DEEP)
                sort,
                sort: c.sort,
                SPEC if raw(0).tag == DATATY && all(0, T) => S,
                STATED => {
                step(outer, k << 6 | tag),
                SUBTY => 3,
                SUBTY => either(false, at(0, K) && at(1, PHI) && at(2, T)),
                SUBTY => numbers(r, 3)?,
                SYS if (0..n).step_by(2).all(|k| at(k, PHI)) => {
                tag => {
                tag,
                TCOE => term(ends() && bound(2, S) && all(3, T)),
                tele(r)?;
                THE => term(at(0, K) && at(1, T)),
                THE | APP | COFEQ | COFAND | COFOR | LAMP | EXTBODY | STATED => numbers(r, 2)?,
                THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
                true => self.faces = self.faces.and(walked),
                TYPE => _ = Loader::level_at(told, b, r)?,
                TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM => b.node(
                TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM | CON => {
                unreachable!()
                VAR => {
                VAR | COFSYM | PRFTYPE | INS | OUTS => numbers(r, 1)?,
                vars: take(&mut self.vars),
                VTY | VIN | VPROJ => term(at(0, R) && all(1, T)),
                want_node(todo, k, &nodes[k as usize], true);
                want_node(todo, k, &nodes[k as usize], true);
                WHY[usize::from(SCOPE)],
                |k: usize, place: u8| raw(k).tag == BIND && part(raw(k), 0).places & place != 0;
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }),
                });
                })?;
                },
                };
                };
                };
            (
            ((body == Body::Late).then(Box::default), Default::default());
            (0..c.dims).for_each(|_| self.buf.scope.push(Class::Dim));
            (0..n).for_each(|_| self.push(class));
            (_, _, Some(Decl::Data(d))) => con(
            (_, None) => Err(UNKNOWN),
            (_, Some(_), _) => Err(SIGNATURE),
            (COFSYM, _, Some(Decl::Symbol(_))) => ops(0, [id]),
            (CON | PATHCON, Some(o), _) => con(o.cons.get(k as usize).copied(), o.first, o.levels),
            (CON, Some(shape)) if shape == (count, false) => ops(count, [first + k]),
            (DATATY | ELIM, _, Some(Decl::Data(d))) if k as usize >= d.sorts.len() => Err(UNKNOWN),
            (DATATY, _, Some(Decl::Data(d))) => ops(d.levels, [id, k, l]),
            (DATATY, Some(o), _) if k < o.sorts => ops(o.levels, [id, k, l]),
            (DEF, _, Some(Decl::Def(d))) => ops(d.levels, [id, l]),
            (defs || nodes[at as usize].tag != DEF)
            (ELIM, _, Some(Decl::Data(d))) => {
            (it.own, it.why) = (0..n).fold((it.own, it.why), |(own, why), k| {
            (own.is_none() && tag != TYPE).then(|| &g.item(id).decl),
            (PATHCON, Some((_, true))) => ops(takes, [first + k, l]),
            (RECORDTY, _, Some(Decl::Record(d))) => ops(d.levels, [id, l]),
            (self.buf.scope.bound.len()..depth).for_each(|_| self.buf.scope.push(Class::Term));
            (self.buf.scope.bound.len()..terms).for_each(|_| self.buf.scope.push(Class::Term));
            (self.universe(r)?, self.buf.nodes.len(), Vec::new());
            (ty, Body::Defined(body))
            (TYPE, ..) => ops(1, [l]),
            )
            )
            ));
            ),
            );
            *it = Raw {
            *self = Buffers {
            *t = self.root(k, place, 0, 0)?;
            ..
            ..
            ..
            ..64 => self.window.map(|w| w & g.terms.mask(t)),
            ..Own::default()
            .all(|c| known(c.sort) && c.fields.iter().all(field));
            .bound
            .collect()
            .copied()
            .for_each(|&k| want_node(todo, k, &nodes[k as usize], true));
            .iter()
            .iter()
            .last()
            .map(|(&k, d)| self.root(k, T, d, 0))
            .map(|()| l)
            .unwrap_or((Class::Term, 0, u32::MAX / 2));
            // (these copy what other nodes may copy too)
            // a bound position: a `Bind` must stand there
            // one byte or two, told apart without a branch
            // Variables of other classes than terms: bound here, or asked for.
            0
            0 => numbers(r, 1).and_then(|()| r.text().map(drop))?,
            0 | UNBOUND if own > 0 => WHY[usize::from(SIGNATURE)],
            1 => {
            1..=5 | 9 | 17..=20 => numbers(r, u64::from(part != 5))?,
            2 | 3 => {
            4 | 9 => numbers(r, 1)?,
            5 => {
            6 | 7 => r.text().and_then(|_| numbers(r, u64::from(part) - 5))?,
            8 => numbers(r, 1)?,
            [a, b, ..] if a & b < 128 => {
            _ => 1,
            _ => 1,
            _ => [first; 2],
            _ => [list.into(), u64::MAX],
            _ => Class::Dim,
            _ => Err(ARITY),
            _ => Err(SYMBOL),
            _ => return Err(CUT),
            _ => self.long(),
            _ => WHY[usize::from(why)],
            _ => {}
            _ if g.terms.far(t).is_some_and(|far| far.iter().all(is_term)) => {
            _ if loose <= terms => [0; 2],
            _ if own.is_none() => 0,
            _ if tag == TYPE => 0,
            all.push(Con {
            body,
            Box::default()
            buf,
            cofs | u64::from(matches!(class, Class::Cof | Class::Proof)),
            CON | PATHCON => k.saturating_add(2),
            cons: &shapes,
            cons: all.into(),
            cube: false,
            decl,
            DEF | COFSYM => 0,
            derived: OnceLock::new(),
            derived: OnceLock::new(),
            dims | u64::from(matches!(class, Class::Dim | Class::Proof)),
            Entry::Occupied(_) => {}
            Entry::Occupied(it) if *it.get() == key => return None,
            Entry::Vacant(it) => return Some((it.insert(key), 0).1),
            Err(why) => it.why = why,
            face,
            faces: Ok(()),
            fields,
            first: first_con.0,
            first_con,
            flags: 0,
            flags: self.flags,
            for &[face, part] in faces {
            for &c in fields {
            for _ in 0..count {
            for f in &c.fields {
            for i in (0..=root).rev() {
            g,
            gift,
            holds: false,
            id: id.0,
            if b < 128 {
            if b < 128 {
            if made == 0 {
            if payload.len() <= 8 && digit(payload) < SMALL {
            if std::mem::replace(&mut last, k) != k {
            it.len = kids.len() as u32 - it.at;
            it.own <= own,
            it.places = match tag {
            item: id,
            key: [0; 2],
            kids,
            kids,
            kids,
            labels,
            let (len, window) = (self.bound.len(), self.window);
            let (len, window) = (self.bound.len(), self.window);
            let (mut depth, mut fields) = (np, Vec::new());
            let (n, ends) = (ks.len(), || at(0, R) && at(1, R));
            let (nodes, [it, ..]) = nodes.split_at_mut(i as usize) else {
            let (outer, k, tag) = ((a >> 32) as u32, a as u32 >> 7, a as u32 & 63);
            let (sort, indices, dims, boundary) =
            let [a, levels] = found.key;
            let [bound] = self.closed([(first, PHI)], 0)?;
            let [ty, body] = self.closed([(first, K), (self.root_number(r)?, T)], levels)?;
            let all = |from: usize, place: u8| (from..ks.len()).all(|k| at(k, place));
            let at = x.0 % LISTED;
            let at = |k: usize, place: u8| raw(k).places & place != 0;
            let b = self.u8()?;
            let b = self.u8()?;
            let bound =
            let boundary = c
            let c = chars.next().filter(|_| chars.next().is_none())?;
            let copied = match it.tag {
            let count = match tag {
            let depth = terms + c.dims as usize;
            let digit = |c: &[u8]| c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b));
            let digits = Vec::from_iter(payload.chunks(4).map(|c| digit(c) as u32));
            let face = |&[p, m]: &[u32; 2]| {
            let fields = r.list(|r| match (r.u8()?, r.text()?) {
            let indices = self.terms(&c.indices, depth)?;
            let it = nodes[i];
            let ks = &kids[it.at as usize..];
            let last = || self.buf.scope.bound.iter().rev().take(64).rev();
            let leaf = |it: Raw, places: u8, t: Result<Tm, u8>| match t {
            let level = Self::level(b, r)?;
            let made = match it.tag {
            let met = catch_unwind(AssertUnwindSafe(work));
            let mut chars = str::from_utf8(payload).ok()?.chars();
            let mut kid = |r: &mut Reader| {
            let mut name = |r: &mut Reader| Loader::name_at(told, b, r).map(drop);
            let name = b.name(r.text()?.as_bytes());
            let of = |class| last().fold(0, |w, x| w << 1 | u64::from(x.0 == class));
            let ok = match self.bound[self.bound.len() - 1 - ix as usize].0 {
            let part = |x: &Raw, k: usize| &nodes[kids[x.at as usize + k] as usize];
            let part = |x: &Raw, k: usize| &nodes[kids[x.at as usize + k] as usize];
            let place = match node {
            let raw = |k: usize| &nodes[ks[k] as usize];
            let row = step(
            let s = b.name(payload);
            let tag = r.u8()?;
            let tag = r.u8()?;
            let terms = np + fields.len();
            let walked = self.buf.scope.walk(self.g, self.meter, t, place);
            levels,
            levels,
            levels: arity,
            levels: arity,
            limit(Limit::Rows)
            limit(Limit::Rows)
            lists,
            match own > 0 && place == T {
            match tag {
            mentions,
            met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Rows))
            meter,
            meter.tick_steps(price * fields.len() as u64);
            meter.tick_steps(price);
            meter.tick_steps(u64::from(n) + price * faces.len() as u64);
            named,
            named,
            names.iter().all(|&n| seen.insert(n)),
            native,
            need: 0,
            new,
            new,
            node: it,
            Node::Lam(Binder::Cof, _) => Class::Cof,
            Node::Lam(Binder::Proof(_), _) => Class::Proof,
            Node::Lam(Binder::Term, _) | Node::Let(..) | Node::RecTy(..) => Class::Term,
            Node::Pi(a, _) => match g.terms.node(a) {
            nodes,
            nodes,
            nodes,
            nodes[i].tm = made;
            None => g.standing(table, outer).ok_or(CUT)?.0,
            Ok((_, ops, _)) if tag == CON => (it.n, it.places) = (ops[0], TERM),
            Ok((_, ops, len)) => {
            Ok((takes, ..)) if takes != count => it.why = LEVELS,
            Ok((takes, std::array::from_fn(|k| all[k % N]), N))
            Ok(_) if large => it.why = LARGE,
            Ok(RawCon {
            Ok(Sort {
            opening: None,
            ops,
            ops.clear();
            order,
            outer,
            outer,
            outer: outer.into(),
            own,
            params,
            params,
            pen,
            pen,
            r.texts()?,
            r.uint()?
            rank: [(rank >> 64) as u64, rank as u64],
            RECORDTY => 2,
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(self.item(
            return want(ok, "IllSorted");
            scope,
            seen,
            seen,
            seen[row as usize % SEEN] = Seen {
            self.bound.truncate(len);
            self.bound.truncate(len);
            self.buf.scope.bound.truncate(depth);
            self.buf.scope.bound.truncate(terms);
            self.buf.scope.bound.truncate(terms);
            self.buf.scope.window = [of(Class::Dim), of(Class::Cof)];
            self.cube |= match tag {
            self.flags |= SYM;
            self.meter
            self.meter.reset();
            self.named(&[], [whole; 2])
            self.pass(&mut Reader(self.start.0), arity, own)?;
            self.told.met = self.start.1;
            self.under(g, meter, class, n, c, place)?;
            self.walk(g, meter, family, T)?;
            self.window = window;
            self.window = window;
            Self::level(&mut self.g.terms.build(&mut self.buf.pen), r)?,
            shape,
            Some(b.mk(Node::Big(&digits)))
            Some(b.mk_flagged(Node::Char(c), sym))
            Some(b.mk_flagged(Node::Str(s), sym))
            Some(own) => own.id,
            sorts,
            sorts: sorts.len() as u32,
            spine,
            start: (&[], [0; 2]),
            str::from_utf8(payload).ok()?;
            SUBTY if body == Body::Sealed => {
            tag,
            todo,
            todo,
            todo,
            todo.fill(0);
            told,
            told.levels
            told.met[0] += 1;
            told.met[1] += 1;
            told.names.extend((at == told.names.len()).then_some(name));
            ty,
            under.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
            universe,
            universe,
            v |= u128::from(b & 127) << shift;
            v |= u64::from(b & 127) << shift;
            vars,
            want(
            want(boundary.len().is_multiple_of(2), CUT.0)?;
            want(levels == 0, "InvalidSeal")?;
            whole: false,
            WHY[usize::from(if own == 0 { UNKNOWN } else { SIGNATURE })],
            WHY[usize::from(SIGNATURE)],
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            });
            });
            })?;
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
        &mut self,
        &mut self,
        &self,
        (0..n).for_each(|_| self.push(class));
        (0..n).map(|_| one(self)).collect()
        (tele.iter().zip(depth..))
        ) {
        );
        )?;
        )?;
        *self.buf = buf;
        // (128 bytes a row, while the tables grow; the ids of lists have 32 bits)
        // (a body that comes later may read symbols, and all others are to look the same)
        // (as the line of a `tcoe`, an application takes no dimension; this bit is free in every key)
        // (each takes a byte; lengths are kept, and up to three added, in 32 bits)
        // (in a constructor's face the grammar of boundary terms speaks first)
        // (of a seal, not what it hides)
        // (zeros that are not touched take no memory)
        [outer, k, count, l]: [u32; 4],
        [self.names.len(), self.levels.len()]
        ];
        _ => None,
        all.dedup();
        all.into()
        all.sort_unstable();
        arity: u32,
        assert!(full(&mut || l.nodes(&mut Reader(&frame), None)));
        assert!(full(&mut || Reader(&frame).texts().map(drop)));
        assert_eq!(Reader(&frame[..1 << 10]).texts(), Err(CUT));
        b"char" => Some(Extension::Char),
        b"nat" => Some(Extension::Nat),
        b"string" => Some(Extension::String),
        b.hold();
        b.hold();
        buf.scope.clear();
        buf.scope.room = (bytes / 128).clamp(1 << 16, 1 << 31) as usize;
        buf: &'a mut Buffers,
        buf: &mut Buffers,
        bytes: u64,
        class: Class,
        drop(b);
        Err(CUT)
        Err(CUT)
        Extension::Char => {
        Extension::Nat => {
        Extension::Nat if payload.last() == Some(&0) => None,
        Extension::String => {
        fn ops<const N: usize>(takes: u32, all: [u32; N]) -> Result<(u32, [u32; 5], usize), u8> {
        for (c, k) in cons.iter().zip(0..) {
        for (i, found) in new.drain(..).filter(|x| nodes[x.0 as usize].tm != 0) {
        for (k, (c, n)) in g.terms.kids(t).enumerate() {
        for (t, (k, place)) in all.iter_mut().zip(roots) {
        for _ in 0..if matches!(part, 0 | 6..=8) {
        for i in 0..count {
        for i in order.iter().map(|&i| i as usize) {
        for shift in (0..128).step_by(7) {
        for shift in (0..64).step_by(7) {
        frame[..5].copy_from_slice(&[128, 128, 128, 128, 4]);
        frame[4] = 8;
        g: &'a Globals,
        g: &Globals,
        i.checked_sub(self.u32()?).filter(|&k| k < i).ok_or(CUT)
        if at == told.met[0] {
        if at == told.met[1] {
        if count >= LISTED {
        if key == [0; 2] && g.terms.flags(t) & DIM == 0 && !cfg!(antt_plain_way) {
        if kind == 3 {
        if let Node::Ext(n, family, faces) = node {
        if let Node::RecTy(_, fields) = node {
        if let Node::Var(ix) = node {
        if let Some(&root) = under.iter().max() {
        if n.min(self.0.len() as u64) >> 30 != 0 {
        if self.cube || it.tag == VAR || cfg!(antt_plain_way) {
        if self.need > arity || own.is_some() {
        if self.nodes.capacity().max(self.scope.again.capacity()) > 1 << 14 {
        it.own = match tag {
        Item {
        kids.clear();
        kids: &mut Grown<u32>,
        ks.iter().map(|&k| self.root(k, T, depth, 0)).collect()
        let (&it, rest) = self.0.split_first().ok_or(CUT)?;
        let ((arity, universe), count, mut roots) =
        let (_, list, terms) = self
        let (_, list, terms) = self.bound.last().copied().unwrap_or((Class::Term, 0, 0));
        let (arity, l) = (
        let (b, count) = (&mut g.terms.build(pen), r.below(r.0.len())?);
        let (g, size) = (self.g, r.0.len());
        let (g, tag) = (self.g, it.tag);
        let (gift, (native, face, shape)) =
        let (it, rest) = self.0.split_at_checked(n).ok_or(CUT)?;
        let (len, window) = (self.bound.len(), self.window);
        let (levels, rank, kind, first) = (r.texts()?, r.rank()?, r.u8()?, self.root_number(r)?);
        let (levels, universe) = self.universe(r)?;
        let (mut all, mut last) = ([Tm(0); N], roots[0].0);
        let (mut buf, mut told, mut meter) = Default::default();
        let (n, pairs) = (r.uint()?, r.list(|r| Ok((r.u32()?, r.uint()?)))?);
        let (names, roots): (Vec<_>, Vec<_>) = params.iter().chain(&fields).copied().unzip();
        let (node, loose) = (g.terms.node(t), g.terms.loose(t));
        let (params, fields) = (self.tele(&roots[..np], 0)?, self.tele(&roots[np..], np)?);
        let (params, fields) = (tele()?, tele()?);
        let (terms, b) = (&self.g.terms, &mut self.g.terms.build(pen));
        let (ty, body) = if kind == 0 {
        let (universe, np) = (universe?, params.len());
        let [dims, cofs] = self.window.map(|w| w << 1);
        let at = r.u32()? as usize;
        let at = r.u32()? as usize;
        let bit = |k: u32| (k as usize / 64, 1u64 << (k % 64));
        let bits = |(k, &word): (u32, &u64)| Bits(word).map(move |bit| 64 * k + bit);
        let Buffers {
        let Buffers {
        let Buffers {
        let class = match node {
        let con = |shape: Option<(u32, bool)>, first: u32, takes: u32| match (tag, shape) {
        let cons = r.list(|r| {
        let data = Data {
        let def = Def {
        let either = |t: bool, k: bool| term(t) | if k { K | D } else { 0 };
        let field = |f: &RawField| !matches!(*f, RawField::Rec(_, sort, _) if !known(sort));
        let first_con = self.g.new_cons(DataId(id.0), &shapes);
        let found = match (
        let fresh = self.lists.len() as u32 + 1;
        let full = |work: &mut dyn FnMut() -> Res| {
        let g = Globals::new(1 << 16);
        let id = match own {
        let is_term = |&ix: &u32| self.bound[self.bound.len() - 1 - ix as usize].0 == Class::Term;
        let it = self.buf.nodes[k as usize];
        let k = self.u32()?;
        let key = match loose {
        let known = |sort: u32| (sort as usize) < sorts.len();
        let labels = b.labels(&names[params.len()..]);
        let large = l == u32::MAX;
        let levels = kids.drain(it.at as usize..).filter(|_| !large);
        let line = if place == S { DEEP } else { 0 };
        let list = *self.lists.entry((list, class as u8)).or_insert(fresh);
        let mentions = self.kept(ty, !ty.is_empty());
        let mut all = Vec::from_iter(named.iter().filter(reached).map(|x| x.1));
        let mut all = Vec::new();
        let mut b = self.g.terms.build(&mut self.buf.pen);
        let mut buf = std::mem::take(self.buf);
        let mut frame = vec![0; (1 << 31) + 8];
        let mut l = Loader::new(&g, &mut buf, &mut told, &mut meter, 0);
        let mut root = |r: &mut Reader| r.below(count).inspect(|&k| roots.push(k));
        let mut scope = 0;
        let mut seen = Set::default();
        let mut tele = || r.list(|r| Ok((r.text()?, self.root_number(r)?)));
        let mut v = 0;
        let mut v = 0;
        let n = self.uint()?;
        let n = usize::try_from(self.uint()?).map_err(|_| CUT)?;
        let names = Vec::from_iter(names.iter().map(|s| b.name(s.as_bytes())));
        let needs = levels.map(|l| g.terms.level_scope(Level(l))).max();
        let np = params.len();
        let own = Own {
        let own = own.map(|outer| Own {
        let params = r.list(|r| r.text().and_then(|_| root(r)))?;
        let params = self.tele(&params, 0)?;
        let part = r.u8()?;
        let parts = match whole.tag {
        let reached = |x: &&(u32, u32)| {
        let read = self.read(r, &mut buf, arity, own);
        let record = Record {
        let rest = if rest {
        let scoped = |l| {
        let shapes = Vec::from_iter(cons.iter().map(|c| (c.fields.len() as u32, c.dims > 0)));
        let small = n <= MAX_WRITTEN && pairs.iter().all(|x| x.1 <= MAX_WRITTEN && x.0 < u32::MAX);
        let Some(price) = self.price(t, [key[0] | line, key[1]]) else {
        let sort = |s: &RawTele| {
        let sorted = cons
        let sorts = r.list(|r| r.list(|r| r.text().and_then(|_| root(r))))?;
        let sorts: Box<[Sort]> = sorts.iter().map(sort).collect::<Res<_>>()?;
        let t = Tm(it.tm);
        let table = match tag {
        let term = |ok: bool| if ok { TERM } else { 0 };
        let terms = if class == Class::Term { terms + 1 } else { 0 };
        let universe = universe?;
        let walked = self.walk(g, meter, t, place);
        let whole = self.buf.nodes[first as usize];
        let whole = under.is_empty() || self.buf.nodes.len() > 512 || self.whole;
        let why = |why| match why {
        limit(Limit::Bytes)
        lists.resize(SEEN, 0);
        Loader {
        match *self.0 {
        match found {
        match part % 16 {
        match part {
        match self.first.entry(t) {
        Mentions::new(&self.named(under, [whole; 2]), &rest, whole)
        meter.probe();
        meter.tick_steps(price);
        meter: &'a mut Meter,
        meter: &mut Meter,
        mut it: Raw,
        n: u32,
        named.clear();
        new.clear();
        nodes.resize(count as usize, Raw::default());
        Ok(())
        Ok(())
        Ok(())
        Ok((arity, l.ok_or(No(WHY[usize::from(LARGE)])).and_then(scoped)))
        Ok(all)
        Ok(it)
        Ok(it)
        Ok(Seen {
        Ok(self.item(outer, &[], Decl::Data(Box::new(data))))
        Ok(self.item(outer, &[], Decl::Record(Box::new(record))))
        Ok(self.item(outer, &parts, Decl::Def(def)))
        Ok(self.list(|r| r.text().map(drop))?.len() as u32)
        Ok(small.then(|| b.level(n, pairs)))
        Ok(t)
        one_more(self.again.len(), self.room, self.again.try_reserve(1));
        one_more(self.lists.len(), self.room, self.lists.try_reserve(1));
        order.clear();
        order.extend((0..).zip(&*todo).flat_map(bits));
        own: Option<&Own>,
        own: Option<&Own>,
        place: u8,
        r.below(self.buf.nodes.len())
        r: &mut Reader<'b>,
        read
        roots
        seen.resize(SEEN, Seen::default());
        self.0 = rest;
        self.0 = rest;
        self.again.clear();
        self.again.insert((t, key)).then_some(1)
        self.bound.clear();
        self.bound.push((class, list, terms));
        self.bound.truncate(len);
        self.build(roots);
        self.build_under(&roots, arity, Some(&own))?;
        self.build_under(&roots, levels, None)?;
        self.build_under(&roots.map(|x| x.0), arity, None)?;
        self.cube |= cons.iter().any(|c| c.dims > 0);
        self.first.clear();
        self.flags |= self.g.terms.flags(t);
        self.flags |= SYM;
        self.holds = kind == 5;
        self.lists.clear();
        self.named(under, [true, false])
        self.nodes(r, None)?;
        self.nodes(r, None)?;
        self.nodes(r, Some(outer))?;
        self.pass(r, u32::MAX, own.as_ref())
        self.start = (r.0, self.told.met);
        self.take(n)
        self.window = [
        self.window = window;
        str::from_utf8(self.bytes()?).map_err(|_| CUT)
        t: Tm,
        todo.clear();
        todo.resize(count as usize / 64 + 1, 0);
        told.levels[..told.met[1]].get(at).copied().ok_or(CUT)
        told.met = told.len();
        told.names[..told.met[0]].get(at).copied().ok_or(CUT)
        told: &'a mut Told,
        u32::try_from(self.uint()?).map_err(|_| CUT)
        vars.resize(64, Raw::default());
        walked
        want(
        want(
        want((k as usize) < n, CUT.0).map(|()| k)
        want(it.places & place != 0, why(it.why))?;
        want(kind <= 5, CUT.0)?;
        want(pairs.iter().all(|x| x.1 <= 1 << 62) && n <= 1 << 62, CUT.0)?;
        want(self.g.terms.loose(t) as usize <= depth, why(UNBOUND))?;
        want(sorted && !sorts.is_empty(), WHY[usize::from(SIGNATURE)])?;
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &mut *self.buf;
        } = &mut *self.buf;
        } = buf;
        } else {
        } else {
        } else {
        } {
        })
        });
        })?;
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
    "ConstructorArity",
    "ExpectedCofibration",
    "IllSorted",
    "InvalidLiteral",
    "InvalidSignature",
    "LevelArity",
    "LevelScope",
    "LevelTooLarge",
    "UnboundVariable",
    "UnknownData",
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[test]
    ) -> Res {
    ) -> Res {
    ) -> Res<Seen> {
    ) -> Self {
    /// 0, or 1 if it names a sort of its own declaration, or 2 + the last own constructor that it names
    /// `id`: the place in the table that the item is to have.
    /// `ty`: the nodes that make a definition's interface.
    /// a bit for each node that is more than the head of an application or the inside of an extension type
    /// A child of node `i`.
    /// a node is the type of a definition that lists the definitions which it names
    /// A number below `n`.
    /// a variable may be of another class than terms, or be asked to
    /// Builds the roots and what they need, of the nodes that may stand somewhere.
    /// Builds the roots under so many level parameters. The nodes are read again if that, or `own`, tells more of them.
    /// class, the id of the list up to here, and how many term variables stand after the last one of another class
    /// Closed terms, each at its place. Each has a walk of its own, under the whole limit.
    /// constructor at `count` fields, the node as far as the name tells.
    /// data declaration that follows.
    /// each node that names an item, with the item
    /// Each variable has the class that its place asks for. All else was asked when the term was built.
    /// First walks are linear in the term, so only the others are charged. None: it has been walked under these classes.
    /// how many arguments a node with this head may have
    /// how many level parameters the nodes need in scope
    /// How many names there are.
    /// how many of each stand before the place that is being read
    /// how many rows `lists` and `again` may each have
    /// if it may stand nowhere for another reason than its class, that among `WHY`
    /// it is to hold the body of a seal
    /// lists of levels, by their hashes
    /// Node `k` as a root at this place, under the variables of `self.buf.scope` if it keeps them, `depth` in number.
    /// of a seal: its face and its term
    /// Reads a part's nodes, finds where each may stand, and builds some that have no children. `own`: the id of the
    /// tag, id and place on the wire; how many levels or fields, and the levels
    /// the classes under which each term was walked first, and those under which it was walked again
    /// The items that the nodes under these name; with none given, all nodes.
    /// The level names' number and the universe.
    /// The node of a reference or universe, whose operands take the place of its levels at the end of `kids`; of a
    /// the number of fields, and whether there are dimensions
    /// the operand that is no child; of an application, how many arguments its node has; of a reference, its flags
    /// the places at which it may stand
    /// the references whose nodes are to be built, each with its node
    /// What a large part needed is given back.
    /// What an item keeps of those, and of the `rest`. A small definition is walked when its definitions are asked for.
    /// where the nodes begin, and how much the door had been told there
    /// whether the variables in the terms of the faces have their classes: to be asked after the declaration's shape
    /// which of the last 64 variables are dimensions, and which cofibrations; a proof counts as both
    again: Set<(Tm, [u64; 2])>,
    at: u32,
    bound: Vec<(Class, u32, u32)>,
    boundary: Vec<u32>,
    Cof,
    cons: &'a [(u32, bool)],
    cube: bool,
    Dim,
    dims: u32,
    Ext(u32),
    fields: Vec<RawField>,
    first: Map<Tm, [u64; 2]>,
    first: u32,
    flags: u8,
    fn back(&mut self, i: u32) -> Res<u32> {
    fn build(&mut self, roots: &[u32]) {
    fn build_under(&mut self, roots: &[u32], arity: u32, own: Option<&Own>) -> Res {
    fn clear(&mut self) {
    fn item(&mut self, outer: u32, ty: &[u32], decl: Decl) -> Item {
    fn level(b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
    fn level_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
    fn long(&mut self) -> Res<u64> {
    fn name_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Name> {
    fn named(&mut self, under: &[u32], [defs, listed]: [bool; 2]) -> Box<[u32]> {
    fn no_count_passes_its_bits() {
    fn pass(&mut self, r: &mut Reader<'b>, arity: u32, own: Option<&Own>) -> Res {
    fn price(&mut self, t: Tm, key: [u64; 2]) -> Option<u64> {
    fn push(&mut self, class: Class) {
    fn rank(&mut self) -> Res<u128> {
    fn read(
    fn reference(
    fn root(&mut self, k: u32, place: u8, depth: usize, own: u32) -> Res<Tm> {
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
    fn tele(&mut self, tele: &[u32], depth: usize) -> Res<Tele> {
    fn terms(&mut self, ks: &[u32], depth: usize) -> Res<Tele> {
    fn under(
    fn universe(&mut self, r: &mut Reader) -> Res<(u32, Res<Level>)> {
    fn walk(&mut self, g: &Globals, meter: &mut Meter, t: Tm, place: u8) -> Res {
    id: u32,
    if rows >= room {
    indices: Vec<u32>,
    item: u32,
    key: [u64; 2],
    kids: Grown<u32>,
    len: u32,
    let b = &mut g.terms.build(pen);
    let numbers = |r: &mut Reader, n: u64| (0..n).try_for_each(|_| r.rank().map(drop));
    let run = |r: &mut Reader| r.uint().and_then(|n| numbers(r, n));
    let tele = |r: &mut Reader| r.list(|r| r.text().and_then(|_| numbers(r, 1))).map(drop);
    levels: u32,
    levels: Vec<Option<Level>>,
    lists: Map<(u32, u8), u32>,
    lists: Vec<u32>,
    match name {
    match x {
    met: [usize; 2],
    n: u32,
    named: Grown<(u32, u32)>,
    names: Vec<Name>,
    need: u32,
    new: Grown<(u32, Seen)>,
    node: Raw,
    nodes: Grown<Raw>,
    Ok(())
    ops: Grown<u32>,
    order: Grown<u32>,
    outer: u32,
    own: u32,
    places: u8,
    Proof,
    pub buf: &'a mut Buffers,
    pub faces: Res,
    pub fn below(&mut self, n: usize) -> Res<u32> {
    pub fn bytes(&mut self) -> Res<&'a [u8]> {
    pub fn closed<const N: usize>(&mut self, roots: [(u32, u8); N], arity: u32) -> Res<[Tm; N]> {
    pub fn data(&mut self, r: &mut Reader<'b>, outer: u32, id: ItemId) -> Res<Item> {
    pub fn def(&mut self, r: &mut Reader<'b>, outer: u32) -> Res<Item> {
    pub fn kept(&mut self, under: &[u32], rest: bool) -> Mentions {
    pub fn len(&self) -> [usize; 2] {
    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
    pub fn mentions(&mut self, under: &[u32]) -> Box<[u32]> {
    pub fn new(
    pub fn nodes(&mut self, r: &mut Reader<'b>, own: Option<u32>) -> Res {
    pub fn record(&mut self, r: &mut Reader<'b>, outer: u32) -> Res<Item> {
    pub fn root_number(&self, r: &mut Reader) -> Res<u32> {
    pub fn shrink(&mut self) {
    pub fn text(&mut self) -> Res<&'a str> {
    pub fn texts(&mut self) -> Res<u32> {
    pub fn u32(&mut self) -> Res<u32> {
    pub fn u8(&mut self) -> Res<u8> {
    pub fn uint(&mut self) -> Res<u64> {
    pub g: &'a Globals,
    pub holds: bool,
    pub meter: &'a mut Meter,
    pub opening: Option<[u32; 2]>,
    pub pen: Pen,
    pub told: &'a mut Told,
    Rec(RawTele, u32, Vec<u32>),
    reserved.unwrap_or_else(|_| limit(Limit::Memory))
    room: u32,
    room: usize,
    scope: Scope,
    scope: u32,
    seen: Vec<Seen>,
    sort: u32,
    sorts: u32,
    spine: Grown<u32>,
    start: (&'b [u8], [usize; 2]),
    tag: u8,
    Term,
    tm: u32,
    todo: Grown<u64>,
    todo[k as usize / 64] |= u64::from(wanted & (raw.tm == 0)) << (k % 64);
    told.met = met;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use super::*;
    vars: Vec<Raw>,
    while !r.0.is_empty() {
    whole: bool,
    why: u8,
    window: [u64; 2],
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(all(test, target_pointer_width = "64"))]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[inline(always)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The places at which text may stand (raw-terms.md, section 2).
//! From the bytes of a frame's part to terms and declarations: one pass reads the nodes and holds them to the grammar of
//! raw terms, one builds them.
/// A node of the frame. Its children (of a reference: its operands) lie in `Buffers::kids` from `at` on; those of an application are `at` and `len`.
/// A table with so many rows may get one more.
/// Node `k` is to be built, if it is `wanted` and has not been.
/// Set on such a node's number in `named`: the item is a definition that the type names, which the frame does not read.
/// Takes in the names and levels of the parts that are left, and nothing else. `met`: how many stood before them.
/// The bytes are no frame.
/// The classes of the variables in scope, and what has been walked under them.
/// The declaration that is being read, as its own boundaries may name it.
/// The literal, if it is canonical.
/// The node of a reference or universe, with the item that it names and the level parameters that it needs in scope.
/// The tag of a node that is a definition's declared type, past its first k binders.
/// What a door has been told. None: a level that is too large to write.
/// What is kept from part to part.
];
const ARITY: u8 = 2;
const D: u8 = 4;
const LARGE: u8 = 4;
const LEVELS: u8 = 6;
const LISTED: u32 = 1 << 31;
const LITERAL: u8 = 1;
const N: u8 = 8;
const PHI: u8 = 32;
const R: u8 = 16;
const S: u8 = 64;
const SCOPE: u8 = 5;
const SEEN: usize = 1 << 12;
const SIGNATURE: u8 = 9;
const STATED: u8 = 53;
const SYMBOL: u8 = 3;
const TERM: u8 = T | K | D | N;
const UNBOUND: u8 = 8;
const UNKNOWN: u8 = 7;
const WHY: [&str; 10] = [
enum Class {
enum RawField {
fn literal(b: &mut Builder, x: Extension, payload: &[u8], sym: u8) -> Option<Tm> {
fn one_more<E>(rows: usize, room: usize, reserved: Result<(), E>) {
fn want_node(todo: &mut [u64], k: u32, raw: &Raw, wanted: bool) {
impl Buffers {
impl Scope {
impl Told {
impl<'a, 'b> Loader<'a, 'b> {
impl<'a> Reader<'a> {
mod tests {
pub const CUT: No = No("");
pub const K: u8 = 2;
pub const T: u8 = 1;
pub fn extension(name: &[u8]) -> Option<Extension> {
pub fn skim(g: &Globals, pen: &mut Pen, told: &mut Told, met: [usize; 2], r: &mut Reader) -> Res {
pub struct Buffers {
pub struct Loader<'a, 'b> {
pub struct Reader<'a>(pub &'a [u8]);
pub struct Told {
struct Own<'a> {
struct Raw {
struct RawCon {
struct Scope {
struct Seen {
type RawTele = Vec<u32>;
use crate::close::Bits;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::level::MAX_WRITTEN;
use crate::limit::Grown;
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::raw::words_as;
use crate::reads::MARKS;
use crate::term::*;
use crate::term::tag::*;
use std::collections::hash_map::Entry;
use std::mem::take;
use std::sync::OnceLock;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
