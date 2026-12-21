


























































































































































































































































                            None
                            std::hint::spin_loop();
                        "arena is full: its {} has no room for more in the {entries} entries reserved",
                        (0..4).find_map(|_| {
                        bind(t, f)
                        crate::words::plain(table)
                        Err(std::sync::TryLockError::Poisoned(it)) => Some(it.into_inner()),
                        ext: l.ext,
                        f(t, 0)
                        it => it.ok(),
                        len,
                        len: atoms.len() as u32,
                        len: s.len() as u32,
                        n
                        names_no_older_term(t, c);
                        off,
                        off,
                        off,
                        rebuilt.insert((n, under), out);
                        var(self, n, i - under, under)?
                        work.extend([Next::Join(false), Next::Term(b), Next::Term(a)]);
                        work.extend([Next::Join(true), Next::Term(b), Next::Term(a)]);
                        })
                    "round {round}"
                    &mut finished
                    &mut stopped
                    &self.shared.cap,
                    &self.shared.cap,
                    &self.shared.cap,
                    &self.shared.cap,
                    &self.shared.cap,
                    &self.shared.cap,
                    (0..DEEP).fold(ts.add(Tm::Var(Ix(0))), |f, _| ts.add(Tm::App(f, type0)));
                    (table, entries)
                    );
                    *word |= bit;
                    .1
                    .expect("every remaining form is a stage-2 form")
                    .expect("Terms::rebuild: this node has no children");
                    .iter())
                    .shape(t)
                    // leftmost child on top, so children finish in order
                    0 => Tm::CofAnd(top, t),
                    1 => Tm::CofAnd(t, top),
                    2 => Tm::CofOr(top, t),
                    _ => done.push(atom(t)?),
                    _ => Tm::CofOr(t, top),
                    ArenaTable::LevelAtoms,
                    ArenaTable::Levels,
                    ArenaTable::LiteralBytes,
                    ArenaTable::Literals,
                    ArenaTable::NameBytes,
                    ArenaTable::Names,
                    assert!(said.contains(&part), "{said}");
                    at = b;
                    at = f;
                    by_recursion(&ts, t, strict, &expected),
                    crate::store::table::room_in_map(&mut rebuilt);
                    crate::store::table::room_in_set(&mut far);
                    cur = b;
                    done.push(join(and, a, b));
                    done.push(out);
                    entries: 8,
                    f(self.arg(args, k));
                    f(self.field(fs, k).1);
                    far.insert(t)
                    first
                    folded,
                    free.or_else(|| {
                    if binds_at(node, k) {
                    if c.0 >= t.0 {
                    if unshared_under.is_none() {
                    l.max(&Level::param(LevelParam(p), n))
                    let (a, b) = operands(seed);
                    let (a, b) = operands(seed);
                    let (word, bit) = (&mut near[k as usize / 64], 1u64 << (k % 64));
                    let a = by_recursion(ts, a, strict, log)?;
                    let a = done.pop().expect("the left operand's result");
                    let b = by_recursion(ts, b, strict, log)?;
                    let b = done.pop().expect("the right operand's result");
                    let first = (*word & bit) == 0;
                    let free = match rack.try_lock() {
                    let out = if i < under {
                    let part = format!(
                    let past = next.get(&on).copied().unwrap_or(on);
                    let said = crate::words::in_words(&full).to_string();
                    names.push(x);
                    next.insert(t, past);
                    no_such_final("level", id.0, self.readers.levels.len())
                    no_such_final("literal", id.0, self.readers.lits.len())
                    None => no_such_final("level", id.0, w.level_values.len()),
                    None => no_such_final("literal", id.0, w.lit_values.len()),
                    Ok(join(matches!(ts.get(t), Tm::CofAnd(..)), a, b, log))
                    rebuilt.insert((n, under), out);
                    return (id, false);
                    return (LitId(id), false);
                    return i;
                    return id;
                    return n;
                    return Name(id);
                    return Some((names, a, s));
                    self.push_children_under(n, under, &mut kids);
                    Some(l) => f(l),
                    Some(l) => f(l),
                    soon.unwrap_or_else(|| rack.lock().unwrap_or_else(PoisonError::into_inner));
                    stack.push(c)
                    t = past;
                    t,
                    table: ArenaTable::Args,
                    Tm::CofAnd(a, b) => {
                    Tm::CofOr(a, b) => {
                    ts.add(Tm::CofAnd(a, b))
                    ts.add(Tm::CofOr(a, b))
                    ts.add(Tm::Pi(x, type0, b))
                    ts.args(&[k[0], k[1], k[2], k[3], k[4], a, k[6], b]),
                    w.level_atoms.extend_from_slice(&atoms),
                    w.levels.push(Span32 {
                    w.lit_bytes.extend_from_slice(&l.bytes),
                    w.lits.push(LitRef {
                    w.name_bytes.extend_from_slice(s.as_bytes()),
                    w.names.push(Span32 {
                    work.extend(kids.drain(..).rev().map(|(c, under)| (c, under, None)));
                    work.push((n, under, Some(kids.len())));
                    x @ (Let(..) | The(..) | Pi(..) | Lam(..) | App(..) | IType | I0 | I1 | CofType
                    y,
                    | Bind(..) | ILam(..) | CLam(..) | LamP(..) | Ext(..) | ExtBody(..)
                    | Box(_) | Cap(_)),
                    | CofEq(..) | CofAnd(..) | CofOr(..) | CofTop | CofBot | PrfType(_) | Prf
                    | ExtLam(..) | ExtApp(_) | SubTy(..) | InS(_) | OutS(_) | Sys(_) | Coe(..)
                    | FCoe(..) | TCoe(_) | Spec(_) | HCom(_) | V(..) | VIn(_) | VProj(_)
                    |and, a, b| join(and, a, b, &made),
                    |t| atom(&ts, t, strict, &made),
                    }
                    }
                    }
                    }
                    }
                    } else {
                    } else {
                    })
                    }),
                    }),
                    }),
                    };
                    };
                 `Globals` exclusively drops the region)"
                 a bug in the term arena (a task's snapshot or scratch changed without \
                 entries in one of its term tables)"
                 guard before opening it again (if that guard was leaked, any call that takes the \
                 Terms::reset, or the driver's tables lost a level)"
                " (one it has not issued, another arena's, or one of a scratch region that has been dropped)"
                ", or to a scratch handle, which a final node cannot name (copy what it names first)"
                "Terms::level: this arena remembers {l:?} as {id:?}, which no longer denotes it: \
                "the node figure, whichever filled"
                "this arena's scratch region is open already, and there is one: drop the first \
                "this is a task's arena, where everything added is scratch already"
                && (0..l.len()).all(|k| self.level_arg_id(l, k) == self.level_arg_id(m, k))
                && shared.lit_ix.capacity() / 2 >= lits_cap
                && shared.name_ix.capacity() / 2 >= cap.interned
                &self.shared.cap,
                &self.shared.cap,
                &self.shared.cap,
                &ts,
                &ts,
                (
                (Con(c, _), Con(d, _)) => c == d,
                (DataTy(s, l), DataTy(t, m)) | (Elim(s, l), Elim(t, m)) => s == t && levels(l, m),
                (Def(..) | RecordTy(..) | DataTy(..) | Elim(..) | PathCon(..) | Con(..), _)
                (Def(d, l), Def(e, m)) => d == e && levels(l, m),
                (id, true)
                (LitId(id), true)
                (PathCon(c, l), PathCon(d, m)) => c == d && levels(l, m),
                (Proj(_, x), Proj(_, y)) => x == y,
                (RecordTy(r, l), RecordTy(s, m)) => r == s && levels(l, m),
                (RecTy(f), RecTy(g)) | (Rec(f), Rec(g)) => labels(f).eq(labels(g)),
                (self
                (w.args.extend_from_slice(&it.args), ArenaTable::Args),
                (w.fields.extend_from_slice(&it.fields), ArenaTable::Fields),
                (w.level_ix.insert(h, id)).expect(INDEX_FULL);
                (w.lit_ix.insert(h, id)).expect(INDEX_FULL);
                (w.name_ix.insert(h, id)).expect(INDEX_FULL);
                (w.nodes.extend_from_slice(&it.nodes), ArenaTable::Nodes),
                (x @ (Var(_) | Type(_) | Lit(_) | CofSym(_) | Meta(_)), y) => x == y,
                ) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
                ))
                );
                );
                );
                );
                );
                );
                );
                );
                *if folded.is_ok() {
                .collect()
                .collect();
                .collect();
                .count();
                .filter(|&n| !ts.children(TmId(n as u32)).is_empty())
                .into(),
                .map(|(k, t)| if binds_at(node, k) { bind(t) } else { c(t) })
                .map(|(k, t)| {
                .map(|ch| (ch.tm, raised(under, u32::from(ch.binder.is_some())))),
                .map(|k| (self.field(fs, k).0, kids[k]))
                .unwrap_or_else(|| no_such_scratch("argument list", a.start));
                .unwrap_or_else(|| no_such_scratch("argument list", a.start));
                .unwrap_or_else(|| no_such_scratch("field list", fs.start));
                .unwrap_or_else(|| no_such_scratch("level", id.0));
                .unwrap_or_else(|| no_such_scratch("level-argument list", ls.start));
                .unwrap_or_else(|| no_such_scratch("literal", id.0));
                .unwrap_or_else(|| no_such_scratch("name", n.0));
                .wrapping_add(1442695040888963407);
                .wrapping_mul(6364136223846793005)
                // (another hand may have come first)
                // (most turns are over long before a thread that went to sleep is awake again)
                // (these hold their children alone, and the names of variables)
                // (x … : Type 0) → v, v the nearest variable free in the whole
                // v Type 0 … Type 0
                0 => ts.add(Tm::CofTop),
                0 => ts.add(Tm::Type(ts.level(Level::constant(0)))),
                1 => ts.add(Tm::CofBot),
                1 => ts.add(Tm::I0),
                2 => ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(Tm::I1))),
                2 => ts.add(Tm::I1),
                3 => ts.add(Tm::IType),
                3 => ts.add(Tm::Var(Ix(0))),
                4 => ts.add(Tm::CofType),
                4 | 5 => {
                5 => ts.add(Tm::CofTop),
                6 => ts.add(Tm::CofBot),
                7 => ts.add(Tm::Prf),
                8 => ts.add(Tm::Meta(MetaId(0))),
                _ => atom(ts, t, strict, log),
                _ => return None,
                _ => seen(&self.readers.nodes, k, "term"),
                _ => ts.add(Tm::Var(Ix(var(next(u64::from(under) + 4) as u32, under)))),
                _ => unreachable!(),
                _ => {
                _ => {
                ArenaTable::Args,
                ArenaTable::Fields,
                ArenaTable::LevelArgs,
                assert!(w.name_ix.insert(hash_of("new"), left).is_ok());
                assert_eq!(
                assert_eq!(made, expected, "round {round}");
                assert_eq!(t.name(s).0 as usize, i, "{tag}");
                assert_eq!(ts.get(at), Tm::Var(Ix(1)));
                assert_eq!(ts.get(at), Tm::Var(Ix(DEEP + 1)));
                assert_eq!(w.level_values.len(), id as usize);
                assert_eq!(w.lit_values.len(), id as usize);
                assert_eq!(w.name_values.len(), id as usize);
                Backing::Driver(w) => written(&w.borrow().nodes, k, "term"),
                Box::leak(Box::new(crate::Globals::on(crate::StackBudget::UNLIMITED))).items(),
                Box::leak(Box::new(crate::Globals::on(crate::StackBudget::UNLIMITED))).items(),
                bytes: 0,
                bytes: 0,
                con: 1,
                continue;
                continue;
                continue;
                crate::StackBudget::UNLIMITED
                crate::StackBudget::UNLIMITED
                crate::store::Resource::TermArena(ArenaFull::Table { table, entries }) => {
                data: DataId(0),
                done.push(out);
                done.push(out);
                done.truncate(first);
                each(self)?;
                entries: 1 << 16,
                f(&level_of_atoms(self.shared_atoms(id)))
                f(&Lit { ext, bytes })
                f(a);
                f(a);
                f(a);
                f(b);
                f(b);
                f(b);
                f(c);
                f(c);
                f(d);
                f(t, self.get(t));
                false => 1 + next(u64::from((size - 1).min(3))) as u32,
                false => self.args_ok(it, false),
                false => self.fields_ok(it, false),
                for k in 0..args.len() {
                for k in 0..fs.len() {
                format!("c{}", c.con).into(),
                format!("s{}", c.data.0).into(),
                full.limit, cap.nodes as u64,
                i + by
                id
                if !self.readers.levels.covers(id.0 as usize + 1) {
                if !self.readers.lits.covers(id.0 as usize + 1) {
                if i < under + cutoff {
                if let Some(&id) = self.scratch.lit_ids.borrow().get(&l) {
                if let Some(&id) = w.level_ids.get(&l) {
                if let Some(&n) = self.scratch.name_ids.borrow().get(s) {
                if let Some(id) = in_turn.then(find).flatten() {
                if let Some(id) = in_turn.then(find).flatten() {
                if self.get(i) == Tm::Var(Ix(0)) && self.get(e) == end)
                if unshared_under.is_none() {
                let (a, b) = (bind(k[5]), bind(k[7]));
                let (ext, bytes) = self.shared_lit(id);
                let (made, expected) = (Log::default(), Log::default());
                let (x, type0) = (ts.name("x"), ts.add(Tm::Type(ts.level(Level::constant(0)))));
                let body = f(body, 1);
                let bytes = bytes.into();
                let first = done.len() - kids;
                let folded = ts.fold_cof(
                let group = (0..DEEP).fold(ts.add(Tm::Var(Ix(DEEP))), |b, _| {
                let id = LevelId(issued(self.scratch.levels.push(l.clone(), ids)));
                let id = LitId(issued(self.scratch.lits.push(l.clone(), ids)));
                let id = pushed(
                let id = pushed(
                let id = pushed(
                let ids = &self.ids.levels;
                let ids = &self.ids.lits;
                let ids = &self.ids.names;
                let l = bind(k[2]);
                let l = bind(k[2]);
                let l = bind(k[2]);
                let l = bind(k[5]);
                let l = bind(k[5]);
                let len = u32::try_from(l.bytes.len()).unwrap_or_else(|_| arena_full());
                let mut at = ts.shift(group, 0, 1);
                let mut at = ts.shift(spine, 0, 1);
                let mut rack =
                let n = Name(issued(self.scratch.names.push(s.clone(), ids)));
                let off = place(
                let off = pushed(
                let off = pushed(
                let off = w.name_bytes.extend_from_slice(b"new").expect("room") as u32;
                let out = self.rebuild(n, &done[first..]);
                let s: Arc<str> = s.into();
                let soon = (0..TRIES).find_map(|_| {
                let spine =
                let top = ts.add(Tm::CofTop);
                let ts = Terms::new();
                let w = w.borrow();
                let w = w.borrow();
                let wide = (0..9).fold(Level::constant(n), |l, p| {
                LevelId(id)
                limit,
                limit: 1 << 16,
                match w.level_values.get(id.0 as usize) {
                match w.lit_values.get(id.0 as usize) {
                n
                Name(id)
                Next::Join(and) => {
                Next::Term(t) => match self.get(t) {
                None => no_such_scratch("term", id.0),
                None => {
                Ok(true)
                other => panic!("{other:?}"),
                out.push(d);
                pen.replace(rack.take());
                raised.set(raised.get() + 1);
                resource: crate::store::Resource::TermArena(ArenaFull::Table {
                resource: Resource::TermArena(how),
                return (self.map_shape(t, &mut |_, _| next()))
                return false;
                self.add(Tm::Bind(x, body))
                self.each_child(t, &mut |c| {
                self.level_args_ok(ls, scratch)
                self.name_ok(x) && tm_ok(a)
                self.scratch.level_ids.borrow_mut().insert(l, id);
                self.scratch.lit_ids.borrow_mut().insert(l, id);
                self.scratch.name_ids.borrow_mut().insert(s, n);
                self.with_level(id, |held| *held == l),
                self.write(|w| w.args.extend_from_slice(ts)),
                self.write(|w| w.fields.extend_from_slice(fs)),
                self.write(|w| w.level_args.extend_from_slice(ls)),
                size_of::<(Name, TmId)>() + size_of::<LevelId>() + size_of::<TmId>(),
                Some(k) => {
                Some(t) => t,
                Some(Turn(rack, pen))
                std::panic::resume_unwind(Box::new(()))
                steps: 0,
                steps: 0,
                t
                t = ts.add(match (seed >> (k % 60)) % 4 {
                t = ts.add(Tm::Con(suc, ts.args(&[t])));
                table: ArenaTable::Nodes,
                tm => Ok(format!("{tm:?}")),
                Tm::CofAnd(a, b) | Tm::CofOr(a, b) => {
                Tm::CofBot if strict => Err(t),
                Tm::Def(..)
                Tm::Ext(x, b) => {
                Tm::ExtBody(a, s) if !names.is_empty() && matches!(self.get(s), Tm::Sys(_)) => {
                Tm::Sys(a) => a,
                Tm::Var(Ix(i)) => {
                tm_ok(a) && tm_ok(b)
                tm_ok(a) && tm_ok(b) && tm_ok(c) && tm_ok(d)
                true => drafted(it.start, it.len, to.args.len()),
                true => drafted(it.start, it.len, to.fields.len()),
                true => size.saturating_sub(n).max(1),
                ts.add(Tm::App(f, ts.add(Tm::Var(Ix(k % 3)))))
                ts.add(Tm::App(t, t));
                ts.add(Tm::Box(ts.args(&[k[0], k[1], k[2], k[3], k[4], l, k[6]])))
                ts.add(Tm::Cap(ts.args(&[k[0], k[1], k[2], k[3], k[4], l])))
                ts.add(Tm::Coe(k[0], k[1], l, k[3]))
                ts.add(Tm::FCoe(k[0], k[1], l, k[3]))
                ts.add(Tm::HCom(
                ts.add(Tm::TCoe(ts.args(&[k[0], k[1], l, k[3], k[4]])))
                ts.args(&[ty, ty, ty]);
                ts.fields(&[(f, t), (f, t), (f, t)]);
                ts.level(Level::constant(n));
                ts.level(wide);
                ts.level_args(&[l, l, l]);
                ts.name(&c.repeat(100));
                ts.name(&format!("n{n}"));
                ts.pathp(x, type0, group, spine);
                w.args.truncate(at.0[1] as usize);
                w.fields.truncate(at.0[2] as usize);
                w.level_ids.insert(l, LevelId(id));
                w.level_values.push(l.clone());
                w.lit_values.push(l.clone());
                w.name_values.push("new".into());
                w.name_values.push(s.into());
                w.names.push(Span32 { off, len: 3 }).expect("room");
                w.nodes.truncate(at.0[0] as usize);
                while let Some(&on) = next.get(&t) {
                while let Tm::App(f, _) = ts.get(at) {
                while let Tm::Pi(_, _, b) = ts.get(at) {
                work.extend((0..fs.len()).map(|k| (self.field(fs, k).1, raised(under, k as u32))));
                | (Proj(..) | RecTy(_) | Rec(_), _) => false,
                | Tm::DataTy(..)
                | Tm::Elim(..)
                | Tm::Lit(_) => done.push(n),
                | Tm::Meta(_)
                | Tm::PathCon(..)
                | Tm::RecordTy(..)
                | Tm::Type(_)
                |seed: &mut u64| (random(ts, seed, depth - 1), random(ts, seed, depth - 1));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } += 1;
                } else {
                })
                }),
                });
                });
                });
                });
                });
                },
             `ArenaCapacity` in `Limits::arena`, by `with_nodes(N)` or by the field that sizes \
             and the operands of cubical operations) has no room for more in the 8 entries \
             final run, to a scratch handle)"
             final run, to a scratch handle)"
             KERNEL BUG, please report it with this message"
             N, 65536: the command sizes every table of the arena from N (N reserves address \
             not the length this form takes",
             re-run with the `antt` command's `--arena-nodes N` set well above this session's \
             reserved for it, so what was being elaborated or checked is refused — \
             space, not memory). A library caller: a larger \
             this table"
            !self.adds_to_scratch(),
            !self.is_scratch() && self.region.get() == Region::Closed,
            "a scratch id is issued once"
            "a scratch id is issued once"
            "as a fresh arena over the same snapshot"
            "bdry_parts: not a boundary family"
            "close_block: blocks are of the driver's final tables, and its scratch region is open: a \
            "looking a shared level up mints nothing"
            "minted again, under an id never used before"
            "settle: the open segment starts below what is published"
            "Terms::add: a KERNEL BUG, please report it with this message"
            "Terms::add: {t:?} refers to a handle that names nothing in this arena{}, or its run has \
            "Terms::args: an argument refers to a handle that names nothing in this arena (or, in a \
            "Terms::fields: a field refers to a handle that names nothing in this arena (or, in a \
            "Terms::level_args: a level this arena has not issued"
            "Terms::reset on the driver arena (it would discard published blocks, not scratch)"
            "Terms::scratch: {}",
            "the driver numbers on from what it wrote"
            "the node is not the task's to see"
            "the open segment stays unpublished"
            "the operating system would not commit more memory to the session's term arena"
            "the premise: a scratch id, not the driver's"
            "the published id, not the dead scratch id"
            "the same run is issued again with other contents"
            "the session's term arena is full: its table of arguments (constructors' arguments \
            "this session has built as many terms as the checker can address (4294967295 \
            "Tm is {} bytes",
            "x"
            "{DRAFTED}"
            && let Some(id) = (self.shared.level_ix).find(h, self.levels_len() as u32, is_it)
            && s.args.is_empty()
            && s.fields.is_empty()
            && s.level_args.is_empty()
            && s.levels.is_empty()
            && s.lit_ids.borrow().is_empty()
            && s.lits.is_empty()
            && s.name_ids.borrow().is_empty()
            && s.names.is_empty()
            &root,
            &self.readers.level_atoms,
            &self.readers.name_bytes,
            &self.shared.cap,
            (
            ((1, 2), (2, 4))
            (*seed >> 33) % n
            (1..20).fold(ts.add(Tm::Var(Ix(0))), |f, k| {
            (added(&one, before), added(&other, theirs)),
            (ArenaTable::LevelAtoms, 256)
            (fs.iter()).all(|&(f, t)| self.name_ok(f) && self.run_entry_ok(t, scratch, finals)),
            (i1, i2)
            (it.nodes.iter_mut()).for_each(|t| *t = with_its_parts(*t, &|t| at.tm(t), runs));
            (late.level(Level::constant(41)), late.name("unsettled")),
            (ln, nm)
            (root.level(one.clone()), root.level(two_again.clone())),
            (self.arg_vec(a).into_iter().enumerate())
            (slots.checked_next_power_of_two()).map_or(usize::MAX, AtomicIndex::slots_for)
            (start.checked_sub(DRAFT)).is_some_and(|k| k as usize + len as usize <= of)
            (ts.nodes_written() - from.0, ts.run_entries() - from.1)
            (written.into_iter()).for_each(|(it, table)| _ = pushed(it, table, &self.shared.cap));
            )
            )
            )
            )
            )
            )
            ),
            ),
            );
            );
            *seed = seed
            *seed ^= *seed << 13;
            *seed ^= *seed << 17;
            *seed ^= *seed >> 7;
            ..roomy
            .checked_sub(DRAFT)
            .collect();
            .collect();
            .expect("a thread")
            .expect("the thread's assertions hold");
            .field("driver", &matches!(self.backing, Backing::Driver(_)))
            .field("final_nodes", &self.final_len())
            .field("region", &self.region.get())
            .field("scratch_nodes", &self.scratch.nodes.len())
            .finish()
            .join()
            .map(|(&b, s)| random_tree(ts, seed, s, under + b, var))
            .map(|k| match k == big {
            .map_or(handle, |k| self.0[table] + k)
            .spawn(|| {
            .stack_size(256 << 10)
            .term(&[], in_base),
            .term(&[], in_scratch),
            .to_string()
            .with_arena(ArenaCapacity::SMALL);
            // (a `Bind` node is itself the child; nothing is looked through)
            // (only the driver comes here, and it holds no scratch level: `level_ok` has refused one)
            // (φ, bind) pairs; a vin's is r, A, B, e, u, v; a vproj's r, A, B, e, t
            // a box's run is r, s, A, a then (φ, bind, u) triples; a cap's r, s, A, t then
            // a system's run is (φ, t) pairs; an hcom's is r, s, A, cap then (φ, tube) pairs
            // a tcoe's run is r, s, line, t, then the index tuple
            // an extension application's run is e, then n ≥ 1 dimensions
            // by recursion and the rest by the loop, so `t` is met by either
            // the cubical fragment: uniform shape
            // two rounds in three, at the bottom of fewer than fifty links: the first levels are read
            // two runs of three fit; the third would pass eight entries
            0 => &[0, 1],                    // Pi
            0 => ts.add(Tm::Pi(x, k[0], k[1])),
            1 => &[1],                       // Lam
            1 => ts.add(Tm::Lam(x, k[0])),
            10 => ts.add(Tm::CofAnd(k[0], k[1])),
            11 => ts.add(Tm::CofOr(k[0], k[1])),
            12 => &[0],                      // PrfType
            12 => ts.add(Tm::PrfType(k[0])),
            13 => ts.add(Tm::Bind(x, k[0])),
            13..=15 => &[1],                 // Bind ILam CLam
            14 => ts.add(Tm::ILam(x, k[0])),
            15 => ts.add(Tm::CLam(x, k[0])),
            16 => &[0, 1],                   // LamP
            16 => ts.add(Tm::LamP(k[0], k[1])),
            17 => &[1],                      // Ext
            17 => ts.add(Tm::Ext(x, k[0])),
            18 => &[0, 0],                   // ExtBody
            18 => ts.add(Tm::ExtBody(k[0], k[1])),
            19 => &[1],                      // ExtLam
            19 => ts.add(Tm::ExtLam(x, k[0])),
            2 => &[0, 0],                    // App
            2 => ts.add(Tm::App(k[0], k[1])),
            20 => &[0, 0],                   // ExtApp e r
            20 => ts.add(Tm::ExtApp(ts.args(&[k[0], k[1]]))),
            21 => &[0, 0, 0],                // SubTy
            21 => ts.add(Tm::SubTy(k[0], k[1], k[2])),
            22 => &[0],                      // InS
            22 => ts.add(Tm::InS(k[0])),
            23 => &[0],                      // OutS
            23 => ts.add(Tm::OutS(k[0])),
            24 => &[0, 0, 0, 0],             // Sys
            24 => ts.add(Tm::Sys(ts.args(k))),
            25 => {
            25 | 26 => &[0, 0, 1, 0],        // Coe FCoe
            26 => {
            27 => &[0, 0, 1, 0, 0],          // TCoe
            27 => {
            28 => &[0, 0, 0, 0, 0, 1, 0, 1], // HCom, two tubes
            28 => {
            29 => &[0, 0, 0, 0],             // V
            29 => ts.add(Tm::V(k[0], k[1], k[2], k[3])),
            3 => &[0, 0, 1],                 // Let
            3 => ts.add(Tm::Let(x, k[0], k[1], k[2])),
            30 => &[0, 0, 0, 0, 0, 0],       // VIn
            30 => ts.add(Tm::VIn(ts.args(k))),
            31 => &[0, 0, 0, 0, 0],          // VProj
            31 => ts.add(Tm::VProj(ts.args(k))),
            32 => &[0, 0, 0, 0, 0, 1, 0],    // Box, one side
            32 => {
            33 => &[0, 0, 0, 0, 0, 1],       // Cap, one tube
            33 => {
            4 => &[0, 0],                    // The
            4 => ts.add(Tm::The(k[0], k[1])),
            5 => &[0, 1, 2],                 // RecTy
            5 => ts.add(Tm::RecTy(ts.fields(&[(x, k[0]), (y, k[1]), (z, k[2])]))),
            6 => &[0, 0, 0],                 // Rec
            6 => ts.add(Tm::Rec(ts.fields(&[(x, k[0]), (y, k[1]), (z, k[2])]))),
            7 => &[0],                       // Proj
            7 => ts.add(Tm::Proj(k[0], y)),
            8 => &[0, 0, 0],                 // Con
            8 => ts.add(Tm::Con(c, ts.args(k))),
            9 => ts.add(Tm::CofEq(k[0], k[1])),
            9..=11 => &[0, 0],               // CofEq CofAnd CofOr
            [1 << 27, 1 << 33, 3 << 32]
            [large.nodes / 2, large.nodes, large.nodes / 2 * 3].map(room),
            ];
            _ => &[0, 0, 0, 0],              // Coe whose line is not written as a Bind node
            _ => c(b),
            _ => Err(()),
            _ => Err(()),
            _ => f(b, 0),
            _ => false,
            _ => None,
            _ => None,
            _ => read(&self.readers).covers(n),
            _ => return None,
            _ => return None,
            _ => seen(&self.readers.args, k, "argument"),
            _ => seen(&self.readers.fields, k, "field"),
            _ => seen(&self.readers.level_args, k, "level argument"),
            _ => self.readers.args.now(),
            _ => self.readers.args.slice(lo, hi).to_vec(),
            _ => self.readers.fields.now(),
            _ => self.readers.level_args.now(),
            _ => self.readers.levels.now(),
            _ => self.readers.lits.now(),
            _ => self.readers.names.now(),
            _ => self.readers.nodes.now(),
            _ => self.scratch.level_ids.borrow().get(&l).copied(),
            _ => ts.add(Tm::Coe(k[0], k[1], k[2], k[3])),
            _ => work.extend(
            _ => {
            _ => {
            _ => {
            again,
            again, published,
            ArenaCapacity::for_address_space(crate::address_space_limit())
            ArenaCapacity::for_address_space(Some(1usize << 46)),
            ArenaCapacity::for_this_process()
            ArenaCapacity::for_this_process(),
            ArenaCapacity::LARGE
            ArenaCapacity::LARGE,
            ArenaCapacity::SMALL
            ArenaCapacity::SMALL,
            ArenaCapacity::with_nodes(1 << 16),
            ArenaTable::Nodes,
            args,
            args,
            args: first(),
            args: s.args.reader().live(live),
            args: w_args,
            assert!(
            assert!(cap.reserved_bytes() <= quarter, "{quarter}: {cap:?}");
            assert!(larger.reserved_bytes() > quarter, "{quarter}: {cap:?}");
            assert!(ts.name(s).0 < f_name.0, "fixed names are pre-interned");
            assert_eq!(
            assert_eq!(&*t.name_str(x), "x", "{tag}");
            assert_eq!(&*t.name_str(y), "y", "{tag}");
            assert_eq!((full.bytes, full.steps), (0, 0));
            assert_eq!(cap.runs, cap.nodes, "{cap:?}");
            assert_eq!(hash(&ts, shifted), hash(&ts, expected), "round {round}");
            assert_eq!(hash(&ts, shifted), hash(&ts, t), "{childless:?}");
            assert_eq!(root.level(Level::constant(3)), l3);
            assert_eq!(t.arg_vec(ar), vec![ty, ty1, v], "{tag}");
            assert_eq!(t.arg_vec(sargs), vec![cof, v], "{tag}");
            assert_eq!(t.field(fs, 0), (x, ty), "{tag}");
            assert_eq!(t.field(fs, 1), (y, ty1), "{tag}");
            assert_eq!(t.final_lengths()[0], 7, "{tag}");
            assert_eq!(t.get(pi), Tm::Pi(y, ty, rec), "{tag}");
            assert_eq!(t.get(rec), Tm::RecTy(fs), "{tag}");
            assert_eq!(t.get(sys), Tm::Sys(sargs), "{tag}");
            assert_eq!(t.get(ty), Tm::Type(l0), "{tag}");
            assert_eq!(t.get(ty1), Tm::Type(l1), "{tag}");
            assert_eq!(t.get(v), Tm::Var(Ix(0)), "{tag}");
            assert_eq!(t.get_level(l0), Level::constant(0), "{tag}");
            assert_eq!(t.get_level(l1), Level::constant(1), "{tag}");
            assert_eq!(t.level(Level::constant(0)), l0, "{tag}");
            assert_eq!(t.level(Level::constant(1)), l1, "{tag}");
            assert_eq!(t.level_arg_id(la, 0), l1, "{tag}");
            assert_eq!(t.level_arg_id(la, 1), l0, "{tag}");
            assert_eq!(t.name("x"), x, "{tag}");
            assert_eq!(t.name("y"), y, "{tag}");
            assert_eq!(ts.get(ts.shift(v, 2, 3)), Tm::Var(Ix(raised)));
            assert_eq!(ts.len() - before, inner + raised.get(), "round {round}");
            assert_eq!(ts.level(Level::constant(3)), shared);
            assert_eq!(ts.level(Level::constant(9)), minted);
            assert_eq!(ts.shift(leaf, 1, 2), leaf, "{:?}", ts.get(leaf));
            assert_ne!(shifted, t, "{childless:?}");
            at
            at >= finals,
            AtomicIndex::with_capacity(lits_cap.checked_mul(4).ok_or(too_large)?)?;
            b.0 >= SCRATCH && b != a,
            backing: Backing::Driver(RefCell::new(writers)),
            backing: Backing::Task,
            Backing::Driver(_) | Backing::Hand(..) => self.write(|w| {
            Backing::Driver(_) | Backing::Hand(..) => self.write(|w| {
            Backing::Driver(_) | Backing::Hand(..) => self.write(|w| {
            Backing::Driver(w) => add(&mut w.borrow_mut()),
            Backing::Driver(w) => Arc::new(Mutex::new(Some(Box::new(w.into_inner())))),
            Backing::Driver(w) => n <= written(&w.borrow()).used(),
            Backing::Driver(w) => Some(w.borrow()),
            Backing::Driver(w) => w.borrow().args.slice(lo, hi).to_vec(),
            Backing::Driver(w) => w.borrow().args.used(),
            Backing::Driver(w) => w.borrow().fields.used(),
            Backing::Driver(w) => w.borrow().level_args.used(),
            Backing::Driver(w) => w.borrow().level_ids.get(&l).copied(),
            Backing::Driver(w) => w.borrow().levels.used(),
            Backing::Driver(w) => w.borrow().lits.used(),
            Backing::Driver(w) => w.borrow().names.used(),
            Backing::Driver(w) => w.borrow().nodes.used(),
            Backing::Driver(w) => written(&w.borrow().args, k, "argument"),
            Backing::Driver(w) => written(&w.borrow().fields, k, "field"),
            Backing::Driver(w) => written(&w.borrow().level_args, k, "level argument"),
            Backing::Driver(w) => {
            Backing::Driver(w) => {
            Backing::Hand(_, pen) => self.write_in_turn(pen, add),
            Backing::Hand(rack, pen) if pen.borrow().is_none() => {
            Backing::Hand(w, _) => w,
            Backing::Task => panic!("Terms: a driver operation on a task's arena"),
            Backing::Task => panic!("Terms::hand: of a task's arena"),
            Backing::Task => {
            Backing::Task => {
            Backing::Task => {
            binder: Some(x),
            Box::leak(Box::new(crate::Globals::on(crate::StackBudget::UNLIMITED))).items(),
            by_this_hand: Default::default(),
            by_this_hand: Default::default(),
            cap,
            con: 0,
            crate::StackBudget::UNLIMITED,
            crate::store::Resource::TermArena(ArenaFull::Table {
            crate::store::ResourceLimitExceeded {
            crate::words::in_words(&full).to_string(),
            crate::words::in_words(&ResourceLimitExceeded {
            cur = b;
            data: DataId(0),
            entries: entries as u64,
            fields,
            fields,
            fields: first(),
            fields: s.fields.reader().live(live),
            fields: w_fields,
            fit = ArenaCapacity::with_nodes(fit.nodes - fit.nodes / 64);
            for (i, s) in FIXED_NAMES.iter().enumerate() {
            for _ in 0..3 {
            for _ in 0..3 {
            for _ in 0..3 {
            for _ in 0..4 {
            for c in ["a", "b", "c"] {
            for k in 0..(if round % 3 == 0 { 0 } else { seed % 50 }) {
            for n in 0..14 {
            for n in 0..17 {
            for n in 0..17 {
            for strict in [false, true] {
            format!("d{}", d.0).into()
            format!("r{}", r.0).into()
            format!("s{}.{}", s.data.0, s.sort).into()
            fs.iter().all(|&(f, t)| self.name_ok(f) && held(t)),
            full,
            full.resource,
            ids: Arc::clone(&shared.scratch_ids),
            ids: Arc::clone(&shared.scratch_ids),
            if !like || these.len() != those.len() {
            if a == b {
            if first {
            if let Some(&out) = rebuilt.get(&(n, under)) {
            if let Some(kids) = expanded {
            if scratch {
            if self.is_scratch() {
            if written.iter().any(|it| it.0.is_err()) {
            in_scratch, published,
            interned: (nodes / 512).max(1 << 11),
            interned: 1 << 10,
            interned: 1 << 10,
            interned: 16,
            issued((self.scratch.args).extend(ts, &self.ids.args))
            issued((self.scratch.fields).extend(fs, &self.ids.fields))
            issued((self.scratch.level_args).extend(ls, &self.ids.level_args))
            issued((self.scratch.nodes).next_id(&self.ids.nodes)) as usize
            it.args.iter_mut().for_each(|t| *t = at.tm(*t));
            it.clear();
            it.fields.iter_mut().for_each(|f| f.1 = at.tm(f.1));
            Join(bool),
            joined
            l.len() == m.len()
            l7,
            len: fs.len() as u32,
            len: ls.len() as u32,
            len: ts.len() as u32,
            let (f, t) = (ts.name("x"), ty(ts));
            let (size, cutoff, by) = (1 + round % 70, round % 4, 1 + round % 3);
            let (these, those) = (self.children(a), self.children(b));
            let (want, cap) = (self.scratch.args.len() + ts.len(), &self.shared.cap);
            let (want, cap) = (self.scratch.fields.len() + fs.len(), &self.shared.cap);
            let (want, cap) = (self.scratch.level_args.len() + ls.len(), &self.shared.cap);
            let (want, cap) = (self.scratch.nodes.len() + 1, &self.shared.cap);
            let [a, b] = <[_; 2]>::from(both).map(|mut t| {
            let _region = ts.scratch();
            let at = Written([w.nodes.used(), w.args.used(), w.fields.used()].map(|n| n as u32));
            let before = ts.len();
            let cap = ArenaCapacity::for_address_space(Some(4 * quarter));
            let end = ls.start as usize + ls.len();
            let expected = random_tree(&ts, &mut u64::from(round), size, 0, &|i, under| {
            let first = match t.0.checked_sub(low) {
            let first = ts.len();
            let full = refusal_of(cap, fill);
            let inner = (first..ts.len())
            let joined = format!("{}({a}, {b})", if and { "and" } else { "or" });
            let k = id.0 as usize;
            let l = ts.level(Level::constant(0));
            let larger = ArenaCapacity::with_nodes(cap.nodes + cap.nodes / 60);
            let like = match (self.get(a), self.get(b)) {
            let mut t = random(&ts, &mut seed, 5);
            let mut t = ts.add(Tm::Type(ts.level(Level::constant(0))));
            let named: Vec<_> = (0..fs.len())
            let operands =
            let parts: Vec<TmId> = (self.arg_vec(a).into_iter().enumerate())
            let published = self.tail_base.get();
            let raised = std::cell::Cell::new(0);
            let runs = (|r| at.args(r), |r| at.fields(r), |r| r);
            let s = &self.scratch;
            let shifted = ts.shift(t, 0, 1);
            let shifted = ts.shift(t, cutoff, by);
            let slots = entries.saturating_mul(4).max(16);
            let suc = ConRef {
            let t = random_tree(&ts, &mut u64::from(round), size, 0, &|i, _| i);
            let t = ts.add(childless);
            let t = ty(ts);
            let ty = ts.add(Tm::Type(ts.level(Level::constant(0))));
            let v = ts.add(Tm::Var(Ix(i)));
            let written = [
            level_args,
            level_args,
            level_args: first(),
            level_args: s.level_args.reader().live(live),
            level_args: w_level_args,
            level_atoms,
            level_atoms: s.level_atoms.reader().live(live),
            level_atoms: w_level_atoms,
            level_ids,
            level_ids: IdMap::default(),
            level_ix,
            level_ix: w_level_ix,
            level_runs: Default::default(),
            level_runs: Default::default(),
            level_values: Vec::new(),
            levels,
            levels,
            levels: first(),
            levels: s.levels.reader().live(live),
            levels: w_levels,
            lit_bytes,
            lit_bytes: s.lit_bytes.reader().live(live),
            lit_bytes: w_lit_bytes,
            lit_ids,
            lit_ix,
            lit_ix: w_lit_ix,
            lit_values: Vec::new(),
            lits,
            lits,
            lits.saturating_mul(size_of::<LitRef>()),
            lits: first(),
            lits: s.lits.reader().live(live),
            lits: w_lits,
            log.borrow_mut().push(format!("atom {t:?}"));
            log.borrow_mut().push(format!("join {joined}"));
            loop {
            ls.iter().all(|&l| self.level_ok(l)),
            match &self.backing {
            match *seed % if depth == 0 { 4 } else { 8 } {
            match full.resource {
            match next {
            match self.get(cur) {
            match self.get(n) {
            match self.scratch.nodes.get(id.0) {
            match ts.get(t) {
            match ts.get(t) {
            matches!(self.get(cur), Tm::Sys(_)),
            matches!(self.get(phi), Tm::CofEq(i, e)
            minted,
            more.0 as usize, base_len,
            name_bytes,
            name_bytes: s.name_bytes.reader().live(live),
            name_bytes: w_name_bytes,
            name_ids,
            name_ix,
            name_ix: w_name_ix,
            name_values: Vec::new(),
            named(sixteen_interned, &fill),
            names,
            names,
            names.push(x);
            names: first(),
            names: s.names.reader().live(live),
            names: w_names,
            next.insert(a, b);
            no_such_final("argument", hi as u32 - 1, self.args_len())
            no_such_final("name", n.0, self.names_len())
            nodes,
            nodes,
            nodes,
            nodes,
            nodes: 1 << 16,
            nodes: 1 << 16,
            nodes: first(),
            nodes: w_nodes,
            None => (std::str::from_utf8(self.shared_bytes(n)).expect("a published name is UTF-8"))
            None => self.shared_bytes(n) == s.as_bytes(),
            None => self.shared_lit(id) == (l.ext, &*l.bytes),
            ok,
            Ok::<_, Infallible>(ts.add(Tm::Var(Ix(raised(i + under, by)))))
            one.write(|w| {
            other.level(Level::constant(7)),
            other.level(Level::constant(9)),
            panic!("sys_parts of a non-system")
            payload.saturating_mul(size_of::<u64>() + 1),
            Printer::new(
            Printer::new(
            published,
            pushed(
            pushed(
            pushed(
            readers,
            readers: Readers::of(shared, false),
            region: std::cell::Cell::new(Region::Closed),
            region: std::cell::Cell::new(Region::Open),
            reserved(crate::Globals::on(crate::StackBudget::UNLIMITED)),
            reserved(crate::Globals::with_limits(small)),
            return (LitId(id), false);
            return (names, sys);
            return (self.scratch.args.get(a.start + i as u32))
            return (self.scratch.args.run(a.start, a.len))
            return (self.scratch.fields.get(fs.start + i as u32))
            return (self.scratch.level_args.get(ls.start + i as u32))
            return (self.scratch.levels.with(id.0, f))
            return (self.scratch.lits.with(id.0, f))
            return (self.scratch.names.with(n.0, Arc::clone))
            return *run;
            return atom(phi);
            return Err(too_large);
            return id;
            return LevelId(id);
            return match next(14) {
            return Name(id);
            return None;
            return self.fold_cof_by_loop(phi, atom, join);
            return self.level_args(ls);
            return t;
            return TmId(issued(self.scratch.nodes.push(t, &self.ids.nodes)));
            root.shared().len(),
            run,
            runs: 1 << 12,
            runs: 8,
            runs: nodes,
            s.args.len() + s.fields.len() + s.level_args.len()
            scratch && self.scratch.args.holds_run(a.start, a.len)
            scratch && self.scratch.fields.holds_run(fs.start, fs.len)
            scratch && self.scratch.level_args.holds_run(ls.start, ls.len)
            scratch: Scratch::default(),
            scratch: Scratch::default(),
            scratch_ids: Arc::default(),
            scratch_room(want, ArenaTable::Args, cap.runs, cap);
            scratch_room(want, ArenaTable::Fields, cap.runs, cap);
            scratch_room(want, ArenaTable::LevelArgs, cap.runs, cap);
            scratch_room(want, ArenaTable::Nodes, cap.nodes, cap);
            scratch_root(*r)
            self.args(&parts)
            self.args_len() + self.fields_len() + self.level_args_len()
            self.args_len(),
            self.by_this_hand.get()[0]
            self.by_this_hand.get()[1]
            self.fields(&named)
            self.fields_len(),
            self.final_len()
            self.final_len()
            self.final_len(),
            self.has(a.start as usize + a.len(), |w| &w.args, |r| &r.args)
            self.has(end, |w| &w.level_args, |r| &r.level_args)
            self.has(fs.start as usize + fs.len(), |w| &w.fields, |r| &r.fields)
            self.has(l.0 as usize + 1, |w| &w.levels, |r| &r.levels)
            self.has(l.0 as usize + 1, |w| &w.lits, |r| &r.lits)
            self.has(x.0 as usize + 1, |w| &w.names, |r| &r.names)
            self.held().is_none(),
            self.interned.saturating_mul(16),
            self.interned.saturating_mul(16),
            self.interned.saturating_mul(2 * size_of::<Span32>()),
            self.is_scratch(),
            self.level_args_len(),
            self.literal_bytes(limited),
            self.nodes.published() <= tail,
            self.nodes.saturating_mul(size_of::<Tm>()),
            self.readers.levels.get(id.0 as usize),
            self.readers.names.get(n.0 as usize),
            self.runs.saturating_mul(
            self.scratch.level_ids.borrow_mut().insert(l, LevelId(id));
            self.scratch.levels.row(l.0).is_some()
            self.scratch.lits.row(l.0).is_some()
            self.scratch.names.row(x.0).is_some()
            self.scratch.nodes.len()
            self.ts.tail_base.set(self.ts.final_len() as u32);
            self.write(|w| w.nodes.push(t)),
            shared.level_ix.capacity() / 2 >= cap.interned
            shared: Arc::clone(&shared),
            shared: Arc::clone(shared),
            shared: Arc::clone(shared),
            slots(lits).saturating_mul(8),
            slots(self.interned).saturating_mul(2 * 8),
            Some(w) => *w.name_values[n.0 as usize] == *s,
            Some(w) => w.lit_values[id.0 as usize] == *l,
            Some(w) => w.name_values[n.0 as usize].clone(),
            start,
            start,
            start,
            std::mem::size_of::<Tm>()
            std::mem::size_of::<Tm>() <= 20,
            table,
            tail_base: std::cell::Cell::new(SCRATCH),
            tail_base: std::cell::Cell::new(tail),
            task.final_lengths()[0] as u32,
            Term(TmId),
            Terms::over(root.shared()).level(Level::constant(41)),
            text_before
            text_before
            tm,
            Tm::App(..) => Tm::App(next(), next()),
            Tm::App(f, u) => tm_ok(f) && tm_ok(u),
            Tm::Bind(x, a) | Tm::Ext(x, a) | Tm::ExtLam(x, a) | Tm::ILam(x, a) | Tm::CLam(x, a) => {
            Tm::Bind(x, b) => ("bind", vec![under(x, b)]),
            Tm::Bind(x, b) => Tm::Bind(x, f(b, 1)),
            Tm::Bind(x, body) => under(x, body),
            Tm::Bind(x, body) => {
            Tm::Box(a) => ("box", run(node, a)),
            Tm::Box(a) => Tm::Box(run(a, f)),
            Tm::Box(r) => args_ok(r) && r.len >= 4 && (r.len - 4).is_multiple_of(3),
            Tm::Cap(a) => ("cap", run(node, a)),
            Tm::Cap(a) => Tm::Cap(run(a, f)),
            Tm::Cap(r) => args_ok(r) && r.len >= 4 && r.len % 2 == 0,
            Tm::CLam(x, b) => ("λ𝔽", vec![under(x, b)]),
            Tm::CLam(x, b) => Tm::CLam(x, f(b, 1)),
            Tm::Coe(a, b, c, d) | Tm::FCoe(a, b, c, d) => {
            Tm::Coe(r, s, l, u) => ("coe", vec![c(r), c(s), bind(l), c(u)]),
            Tm::Coe(r, s, l, u) => Tm::Coe(f(r, 0), f(s, 0), bind(l, f), f(u, 0)),
            Tm::CofAnd(a, b) => ("∧", vec![c(a), c(b)]),
            Tm::CofAnd(a, b) => Tm::CofAnd(f(a, 0), f(b, 0)),
            Tm::CofBot => ("⊥", vec![]),
            Tm::CofEq(a, b) => ("=", vec![c(a), c(b)]),
            Tm::CofEq(a, b) => Tm::CofEq(f(a, 0), f(b, 0)),
            Tm::CofEq(a, b) if dim(a) && dim(b) => Ok(()),
            Tm::CofEq(a, b) | Tm::CofAnd(a, b) | Tm::CofOr(a, b) | Tm::LamP(a, b) => {
            Tm::CofOr(a, b) => ("∨", vec![c(a), c(b)]),
            Tm::CofOr(a, b) => Tm::CofOr(f(a, 0), f(b, 0)),
            Tm::CofSym(_) => ("Υ", vec![]),
            Tm::CofSym(_) => true,
            Tm::CofSym(d) => {
            Tm::CofTop => ("⊤", vec![]),
            Tm::CofTop => Ok(true),
            Tm::CofTop | Tm::CofBot => Ok(()),
            Tm::CofType => ("𝔽", vec![]),
            Tm::Con(_, args)
            Tm::Con(_, args) => args_ok(args),
            Tm::Con(_, args) => work.extend((0..args.len()).map(|k| (self.arg(args, k), under))),
            Tm::Con(c, _) => Tm::Con(c, self.args(kids)),
            Tm::Con(c, ts.args(&[])),
            Tm::DataTy(_, ls) | Tm::Elim(_, ls) | Tm::RecordTy(_, ls) | Tm::PathCon(_, ls) => {
            Tm::Def(_, args) => self.level_args_ok(args, scratch),
            Tm::Ext(x, b) => ("Ext", vec![under(x, b)]),
            Tm::Ext(x, b) => Tm::Ext(x, f(b, 1)),
            Tm::ExtApp(a) => ("@", run(node, a)),
            Tm::ExtApp(a) => Tm::ExtApp(run(a, f)),
            Tm::ExtApp(r) => args_ok(r) && r.len >= 2,
            Tm::ExtBody(a, b) => tm_ok(a) && tm_ok(b),
            Tm::ExtBody(a, s) => ("ExtBody", vec![c(a), c(s)]),
            Tm::ExtBody(a, s) => Tm::ExtBody(f(a, 0), f(s, 0)),
            Tm::ExtLam(x, b) => ("λp", vec![under(x, b)]),
            Tm::ExtLam(x, b) => Tm::ExtLam(x, f(b, 1)),
            Tm::FCoe(r, s, l, u) => ("fcoe", vec![c(r), c(s), bind(l), c(u)]),
            Tm::FCoe(r, s, l, u) => Tm::FCoe(f(r, 0), f(s, 0), bind(l, f), f(u, 0)),
            Tm::HCom(a) => ("hcom", run(node, a)),
            Tm::HCom(a) => Tm::HCom(run(a, f)),
            Tm::HCom(r) => args_ok(r) && r.len >= 4 && r.len % 2 == 0,
            Tm::I0 => ("0", vec![]),
            Tm::I0 | Tm::I1 => true,
            Tm::I1 => ("1", vec![]),
            Tm::ILam(x, b) => ("λ𝕀", vec![under(x, b)]),
            Tm::ILam(x, b) => Tm::ILam(x, f(b, 1)),
            Tm::InS(a) => ("in_s", vec![c(a)]),
            Tm::InS(a) => Tm::InS(f(a, 0)),
            Tm::IType
            Tm::IType => ("𝕀", vec![]),
            Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => true,
            Tm::Lam(_, a)
            Tm::Lam(_, b) => work.push((b, raised(under, 1))),
            Tm::Lam(x, _) => Tm::Lam(x, next()),
            Tm::Lam(x, b) => self.name_ok(x) && tm_ok(b),
            Tm::LamP(phi, b) => ("λ*", vec![c(phi), under(self.name("*"), b)]),
            Tm::LamP(phi, b) => Tm::LamP(f(phi, 0), f(b, 1)),
            Tm::Let(_, a, b, c) | Tm::SubTy(a, b, c) => {
            Tm::Let(_, a, d, u) => work.extend([(a, under), (d, under), (u, raised(under, 1))]),
            Tm::Let(x, ..) => Tm::Let(x, next(), next(), next()),
            Tm::Let(x, a, t, u) => self.name_ok(x) && tm_ok(a) && tm_ok(t) && tm_ok(u),
            Tm::Lit(_) => ("lit", vec![]),
            Tm::Lit(l) => self.lit_ok(l),
            Tm::OutS(a) => ("out_s", vec![c(a)]),
            Tm::OutS(a) => Tm::OutS(f(a, 0)),
            Tm::Pi(_, a, b) => work.extend([(a, under), (b, raised(under, 1))]),
            Tm::Pi(x, ..) => Tm::Pi(x, next(), next()),
            Tm::Pi(x, a, b) => self.name_ok(x) && tm_ok(a) && tm_ok(b),
            Tm::Prf => ("*", vec![]),
            Tm::PrfType(a) => ("Prf", vec![c(a)]),
            Tm::PrfType(a) => Tm::PrfType(f(a, 0)),
            Tm::PrfType(a) | Tm::InS(a) | Tm::OutS(a) => tm_ok(a),
            Tm::Proj(_, f) => Tm::Proj(next(), f),
            Tm::Proj(t, f) => tm_ok(t) && self.name_ok(f),
            Tm::Proj(u, _) => work.push((u, under)),
            Tm::Rec(fs) => Tm::Rec(fields(fs)),
            Tm::Rec(fs) => work.extend((0..fs.len()).map(|k| (self.field(fs, k).1, under))),
            Tm::Rec(ts.fields(&[])),
            Tm::RecTy(fs) => Tm::RecTy(fields(fs)),
            Tm::RecTy(fs) => {
            Tm::RecTy(fs) | Tm::Rec(fs) => fields_ok(fs),
            Tm::RecTy(fs) | Tm::Rec(fs) => {
            Tm::RecTy(ts.fields(&[])),
            Tm::Spec(a) => ("spec", run(node, a)),
            Tm::Spec(a) => Tm::Spec(run(a, f)),
            Tm::Spec(r) => args_ok(r) && r.len >= 1,
            Tm::SubTy(a, b, c) => tm_ok(a) && tm_ok(b) && tm_ok(c),
            Tm::SubTy(a, phi, u) => ("Sub", vec![c(a), c(phi), c(u)]),
            Tm::SubTy(a, phi, u) => Tm::SubTy(f(a, 0), f(phi, 0), f(u, 0)),
            Tm::Sys(a) => ("sys", run(node, a)),
            Tm::Sys(a) => Tm::Sys(run(a, f)),
            Tm::Sys(r) => args_ok(r) && r.len % 2 == 0,
            Tm::Sys(ts.args(&[])),
            Tm::TCoe(a) => ("tcoe", run(node, a)),
            Tm::TCoe(a) => Tm::TCoe(run(a, f)),
            Tm::TCoe(r) => args_ok(r) && r.len >= 4,
            Tm::The(..) => Tm::The(next(), next()),
            Tm::The(a, b)
            Tm::The(a, t) => tm_ok(a) && tm_ok(t),
            Tm::The(a, u) | Tm::App(a, u) => work.extend([(a, under), (u, under)]),
            Tm::Type(l) => self.level_ok(l),
            Tm::V(a, b, c, d) => tm_ok(a) && tm_ok(b) && tm_ok(c) && tm_ok(d),
            Tm::V(a, b, c, d) | Tm::Coe(a, b, c, d) | Tm::FCoe(a, b, c, d) => {
            Tm::V(r, a, b2, e) => ("V", vec![c(r), c(a), c(b2), c(e)]),
            Tm::V(r, a, b2, e) => Tm::V(f(r, 0), f(a, 0), f(b2, 0), f(e, 0)),
            Tm::Var(_)
            Tm::Var(_)
            Tm::Var(_) | Tm::Meta(_) => true,
            Tm::Var(Ix(i)) => i < n,
            Tm::VIn(a) => ("vin", run(node, a)),
            Tm::VIn(a) => Tm::VIn(run(a, f)),
            Tm::VIn(r) => args_ok(r) && r.len == 6,
            Tm::VProj(a) => ("vproj", run(node, a)),
            Tm::VProj(a) => Tm::VProj(run(a, f)),
            Tm::VProj(r) => args_ok(r) && r.len == 5,
            ts.add(Tm::CofBot),
            ts.add(Tm::CofTop),
            ts.add(Tm::CofType),
            ts.add(Tm::DataTy(s, ls)),
            ts.add(Tm::Def(DefId(0), ls)),
            ts.add(Tm::Elim(s, ls)),
            ts.add(Tm::I0),
            ts.add(Tm::I0).0
            ts.add(Tm::I1),
            ts.add(Tm::IType),
            ts.add(Tm::Meta(MetaId(0))),
            ts.add(Tm::PathCon(c, ls)),
            ts.add(Tm::Prf),
            ts.add(Tm::RecordTy(RecordId(0), ls)),
            ts.add(Tm::Type(ts.level(Level::constant(0)))),
            ts.add(Tm::Var(Ix(0))),
            ts.arg_vec(match ts.get(mixed) {
            ts.args(&[older, later]),
            ts.fields(&[(ts.name("f"), x), (ts.name("g"), sys)]),
            ts.iter().all(|&t| self.run_entry_ok(t, scratch, finals)),
            ts.name(s);
            ts.scratch_is_empty(),
            unpublished.0,
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            vec![(t, unshared_under.unwrap_or(0), None)];
            vec![in_base, in_scratch]
            w.borrow_mut().publish_below(published as usize);
            w.publish_below(w.nodes.used());
            work.extend(these.into_iter().zip(those));
            | Tm::App(a, b)
            | Tm::Bind(_, a)
            | Tm::Box(args)
            | Tm::Cap(args)
            | Tm::CLam(_, a)
            | Tm::CofAnd(a, b)
            | Tm::CofBot
            | Tm::CofBot
            | Tm::CofEq(a, b)
            | Tm::CofOr(a, b)
            | Tm::CofSym(_)
            | Tm::CofSym(_)
            | Tm::CofTop
            | Tm::CofTop
            | Tm::CofType
            | Tm::CofType
            | Tm::DataTy(..)
            | Tm::DataTy(..)
            | Tm::Def(..)
            | Tm::Def(..)
            | Tm::Elim(..)
            | Tm::Elim(..)
            | Tm::Ext(_, a)
            | Tm::ExtApp(args) => {
            | Tm::ExtBody(a, b) => {
            | Tm::ExtLam(_, a)
            | Tm::HCom(args)
            | Tm::I0
            | Tm::I0
            | Tm::I1
            | Tm::I1
            | Tm::ILam(_, a)
            | Tm::InS(a)
            | Tm::IType
            | Tm::LamP(a, b)
            | Tm::Lit(_) => return Some(t),
            | Tm::Lit(_) => {}
            | Tm::Lit(_) => {}
            | Tm::Meta(_)
            | Tm::Meta(_)
            | Tm::OutS(a) => f(a),
            | Tm::PathCon(..)
            | Tm::PathCon(..)
            | Tm::Pi(_, a, b)
            | Tm::Prf
            | Tm::Prf
            | Tm::PrfType(a)
            | Tm::Proj(a, _)
            | Tm::RecordTy(..)
            | Tm::RecordTy(..)
            | Tm::Spec(args)
            | Tm::Sys(args)
            | Tm::TCoe(args)
            | Tm::Type(_)
            | Tm::Type(_)
            | Tm::VIn(args)
            | Tm::VProj(args)
            |id| self.shared_lit_is(LitId(id), &l),
            |it: Args| match it.is_scratch() {
            |it: Fields| match it.is_scratch() {
            |it| self.args_ok(it, scratch),
            |it| self.fields_ok(it, scratch),
            |t| crate::digest::hash_term(&ts, &crate::digest::BoundNamesToo(&AnyNames), t);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            }),
            }),
            }),
            }),
            });
            });
            },
            },
            };
            };
            };
            };
         (`ScratchRegion::seal`, then `add` the copies). (No region is open now: its guard has \
         (a `prepare_…` call keeps the id that it took until `abandon_prepared`; a one-shot `add_…` call \
         `abandon_prepared`; if it was a one-shot `add_…` call, it used up the id that its candidate \
         and the handle was issued after it took its snapshot of the session's tables"
         before it). If a `prepare_…` or `add_…` call raised this: nothing was checked or installed \
         closed it stays closed as dead nodes. `Terms::add` never builds such a node and the \
         ended, or was leaked and this call has dropped the region.) Nothing was checked or \
         given to this call is not what was meant. {NOTHING_DONE}",
         installed. If this was a `prepare_…` call, it keeps the id that it took until \
         kernel never cuts a run under a node it keeps, so this is a KERNEL BUG: please report it \
         scratch handle once, so here it names nothing but the entry that it was made for"
         so what was given to this call is not what was meant. {NOTHING_DONE}"
         the scratch region it was made in has been dropped (no handle outlives its region: what is \
         to be kept is copied first), or it was made in another arena. An arena issues each \
         used up the id that its candidate was to get); if the item's block was already \
         was to get"
         what you submit into the final tables while its scratch region is still there \
         with this message"
         {len}: either no arena of this session has issued that handle, or this is a task's arena \
        "a context of {depth} variable(s) has none at place {l} that a de Bruijn index can name, \
        "a handle names entry {k} of the session's final table of {what}s, of which this arena sees \
        "a term given to this call ({r:?}) is a SCRATCH handle. A door takes final terms only: copy \
        "the term {t:?} names {c:?}, which is not an OLDER term (a node may only name terms issued \
        "this {what} handle ({id}) is a SCRATCH handle that names nothing in this arena now: either \
        "{i} raised by {by} passes {}, the largest index, depth or place there is, so what was \
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.shared
        &self.shared
        (!self.is_scratch() && self.region.get() == Region::Closed).then(|| self.scratch())
        (args_ok, fields_ok): (impl Fn(Args) -> bool, impl Fn(Fields) -> bool),
        (names, cur)
        (node, later)
        (pins(c0, Tm::I0) && pins(c1, Tm::I1)).then_some((a0, a1))
        (r.ext, bytes)
        (self.by_this_hand).set([own[0] + all - had[0], own[1] + runs(w) - had[1]]);
        (self.by_this_hand).set([self.nodes_written(), self.run_entries()]);
        (self.interned).saturating_mul(if large { 1 << 13 } else { 1 << 8 })
        (v[0], v[1..].to_vec())
        )
        )
        )
        ));
        ));
        ));
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        *self.0 = self.1.take();
        .fold(0usize, |a, &b| a.saturating_add(b))
        .iter()
        .term(&[], in_base);
        .unwrap_or_else(|| no_such_place(depth, l))
        // (`i + under` is the variable's own index)
        // (`level_ids` is not asked: it also remembers SHARED levels the task only looked up, and
        // (a child is older than its parent, so no id is above the youngest root's)
        // (a final node names final things only. A scratch node names whatever this arena holds, all
        // (a level over nine parameters is nineteen numbers: the fourteenth passes 256)
        // (an entry that an unwinding left in an index, unpublished, would be written again by the next turn)
        // (far more than the largest of the five projects that the gate checks: 12.8 M)
        // (node, binders it is met under) → its rebuilt form, for nodes met again
        // (not `len`, which draws ids to answer and can raise the arena's limit)
        // (sized like a payload, sixteen times the other interned tables: `ArenaCapacity::interned`)
        // (the third name of a hundred bytes passes 256)
        // (what other hands have written since this one last closed a block is no part of its next)
        // `⊥` is an error when `strict`
        // a level this arena has been asked for before: its own map answers (the driver's in its
        // a scratch copy of the same term hashes and prints as the published one does
        // a scratch node may name a published one (never the reverse), through a plain child and
        // a shared level, and one the task mints
        // a task's scratch over the shared arena sees exactly that
        // a term to compute, or a connective whose operands' results are the top two of `done`
        // a variable as the root: below, at and above the cutoff
        // an empty scratch over it: everything published is there, unchanged
        // an index refuses at half its capacity; every table must refuse first, so that an
        // an open segment (a candidate under construction)
        // and the driver, holding its writers throughout, still reads and builds
        // arena could never have been handed (`docs/parallelism.md`, "interning"). The driver's map holds every level that its
        // as levels, one id each, on the driver and (after it settles) on a task
        // classes of nodes that are alike if all goes well: each node leads to another of its class, and the last stands for all
        // everything it minted is in `levels`)
        // exhaustive, so that a table added to `Scratch` cannot be forgotten here
        // fixed names), with payload tables of 256 numbers and of 256 bytes
        // Here as in `lit` and `name` the index is asked among the ids that this arena SEES: one beyond those is another writer's, which this
        // ids and payload offsets are u32, and the ids from `SCRATCH` up are for scratch
        // interned entry is never left without its slot (Terms::level's order relies on it)
        // interning is shared-first: an existing name or level keeps its shared id
        // levels with parameters, one that fits inline and one that spills: built two ways, equal
        // new entries get scratch ids, in every table
        // of it issued before the node is)
        // results are the top of `done` and which is now to be rebuilt
        // tables do, so it has nothing to ask.
        // the driver appends on: next ids continue
        // the driver builds, closes and settles (publishes)
        // the driver goes on finding its own levels after it has settled
        // the interned tables: sixteen levels and sixteen names (some taken by the kernel's
        // the node table: four nodes fit
        // the other two run tables: eight entries each, filled by runs of three
        // the shared arena is untouched by all of this, and a second scratch over it has ids of its own
        // through a run
        // TmId(1) does not exist yet: an App mentioning it cannot be built, so no cycle can.
        // v0 v1 v2 v0 …: every leaf is raised, so nothing of the input is left in the output to share
        // work entries: a node to visit (`kids` = None), or a node whose `kids` children's
        // writers, a task's in its scratch)
        [
        [
        ]
        ]
        ] {
        ] {
        ];
        _ => false, // (`@`, a system, `vin` and `vproj` bind nothing)
        added
        alone.then_some(out)
        Arc::ptr_eq(of, &self.shared) && !self.is_scratch()
        ArenaCapacity {
        ArenaCapacity::for_address_space(crate::address_space_limit())
        ArenaFull::Table {
        Args {
        Args { start, len }
        Args { start, len }
        args.clear(&ids.args);
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!root.is_scratch());
        assert!(!self.adds_to_scratch() && self.owns(it), "{DRAFTED}");
        assert!((k as usize) < self.final_len());
        assert!(a.0 >= SCRATCH);
        assert!(catch_unwind(AssertUnwindSafe(|| ours.add(Tm::Lam(x, body)))).is_err());
        assert!(catch_unwind(AssertUnwindSafe(|| ours.add(Tm::Type(l)))).is_err());
        assert!(catch_unwind(AssertUnwindSafe(|| ours.level_args(&[l]))).is_err());
        assert!(eight_gb.nodes < ArenaCapacity::LARGE.nodes && eight_gb.nodes > 50_000_000);
        assert!(finished > 1_000 && stopped > 1_000, "{finished} {stopped}");
        assert!(fresh.0 >= SCRATCH);
        assert!(i < a.len());
        assert!(i < fs.len());
        assert!(i < ls.len());
        assert!(in_scratch.0 >= SCRATCH && other.0 < SCRATCH);
        assert!(in_scratch.0 >= SCRATCH);
        assert!(l7.0 >= SCRATCH);
        assert!(ls.0 >= SCRATCH && ns.0 >= SCRATCH, "minted in scratch");
        assert!(minted.0 >= SCRATCH, "minted in scratch");
        assert!(says(ArenaFull::Commit, 0).starts_with(
        assert!(says(ArenaFull::IdSpace, u64::from(u32::MAX)).starts_with(
        assert!(self.is_well_made(t, false, held, runs), "{DRAFTED}");
        assert!(self.owns(it), "{DRAFTED}");
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(unwinds)).is_err());
        assert!(ts.is_scratch());
        assert!(ts.iter().copied().all(self.in_draft(to)), "{DRAFTED}");
        assert!(ts.scratch.level_ids.borrow().is_empty());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(&*early.name_str(ns), "unsettled");
        assert_eq!(&*ts.name_str(b), "y");
        assert_eq!(&*ts.name_str(fresh), "fresh");
        assert_eq!((late.level(two_again), late.level(one)), (i2, i1));
        assert_eq!((one.nodes_written(), one.run_entries()), before);
        assert_eq!([other.name("new"), one.name("new")], [Name(left); 2]);
        assert_eq!(ArenaCapacity::for_address_space(None), ArenaCapacity::LARGE);
        assert_eq!(ArenaCapacity::for_address_space(Some(0)).nodes, 1 << 16);
        assert_eq!(ArenaCapacity::for_address_space(Some(80 << 30)), large);
        assert_eq!(as_stored(sharing), as_stored(repeating));
        assert_eq!(done.len(), 1);
        assert_eq!(early.get_level(ls), Level::constant(41));
        assert_eq!(hash_term(&ts, &NoRefs, in_base), hash_before);
        assert_eq!(hash_term(&ts, &NoRefs, in_scratch), hash_before);
        assert_eq!(in_a_region(&one), SCRATCH);
        assert_eq!(l2.0, 2);
        assert_eq!(late.get_level(i2), two);
        assert_eq!(late.level(two.clone()), i2);
        assert_eq!(later.arg_vec(ar), vec![ty, ty1, v]);
        assert_eq!(later.field(fs, 1), (y, ty1));
        assert_eq!(later.get(pi), Tm::Pi(y, ty, rec));
        assert_eq!(later.get(ty2), Tm::Type(l2));
        assert_eq!(later.level(Level::constant(2)), l2);
        assert_eq!(later.level_arg_id(la, 0), l1);
        assert_eq!(later.name("z"), z);
        assert_eq!(named(eight_runs, &fill), (ArenaTable::Fields, 8));
        assert_eq!(named(eight_runs, &fill), (ArenaTable::LevelArgs, 8));
        assert_eq!(named(four_nodes, &fill), (ArenaTable::Nodes, 4));
        assert_eq!(named(sixteen_interned, &fill), (ArenaTable::Levels, 16));
        assert_eq!(named(sixteen_interned, &fill), (ArenaTable::NameBytes, 256));
        assert_eq!(named(sixteen_interned, &fill), (ArenaTable::Names, 16));
        assert_eq!(other.final_lengths()[0], base_len);
        assert_eq!(other.level(Level::constant(3)), shared);
        assert_eq!(room(large.nodes), large.literal_bytes(false));
        assert_eq!(root.get(in_base), ts.get(in_base));
        assert_eq!(root.get_level(i2), two);
        assert_eq!(root.get_level(l3), Level::constant(3));
        assert_eq!(root.level(Level::constant(3)), l3);
        assert_eq!(root.shared().len(), base_len);
        assert_eq!(root.shared().len(), base_len);
        assert_eq!(root.write(|w| w.level_ids.len()), 1);
        assert_eq!(shared, l3);
        assert_eq!(task.final_lengths()[0], published);
        assert_eq!(task.get(b), Tm::App(a, a));
        assert_eq!(task.get_level(again), Level::constant(41));
        assert_eq!(task.get_level(b), Level::constant(7));
        assert_eq!(task.level(Level::constant(1)), shared);
        assert_eq!(task.level(Level::constant(1)), shared);
        assert_eq!(task.level(Level::constant(41)), in_scratch, "remembered");
        assert_eq!(task.level(Level::constant(7)), a);
        assert_eq!(task.level(Level::constant(7)), b);
        assert_eq!(theirs, [SCRATCH, SCRATCH + 1, SCRATCH + 2]);
        assert_eq!(ts.children(app), vec![in_base, in_scratch]);
        assert_eq!(ts.children(node), vec![older, later]);
        assert_eq!(ts.children(ts.shift(over_them, 1, 2)), kept);
        assert_eq!(ts.final_lengths()[0], base_len);
        assert_eq!(ts.get(app), Tm::App(in_base, in_scratch));
        assert_eq!(ts.get(the), Tm::The(pi, lam));
        assert_eq!(ts.get_level(l7), Level::constant(7));
        assert_eq!(ts.get_level(minted), Level::constant(9));
        assert_eq!(ts.len(), 5);
        assert_eq!(ts.level(Level::constant(0)), l0);
        assert_eq!(ts.name("f"), f_name);
        assert_eq!(ts.name("x"), a);
        assert_eq!(ts.scratch.level_ids.borrow().len(), 2);
        assert_eq!(ts.scratch.levels.len(), 1, "and nothing is minted twice");
        assert_eq!(ts.shift(over_them, 0, 0), over_them);
        assert_eq!(two, two_again, "the premise: a normal form");
        assert_eq!(ty2.0, 7);
        assert_eq!(z.0, y.0 + 1);
        assert_ne!(
        assert_ne!(
        assert_ne!(
        assert_ne!(a, b);
        assert_ne!(i1, i2);
        atom: &mut impl FnMut(TmId) -> Result<T, E>,
        atom: &mut impl FnMut(TmId) -> Result<T, E>,
        Block { start, end }
        build(ts, form, &kids)
        cap.nodes as u64,
        cap: ArenaCapacity,
        check(&root, "driver, before");
        check(&root, "driver, settled");
        check(&task, "task");
        children
        const DEEP: u32 = 1_000_000;
        crate::digest::hash_term(ts, &AnyNames, t)
        crate::store::catch_resource_limit(|| fill(&ts)).expect_err("the arena fills")
        driver.settle();
        drop(task);
        drop(task);
        enum Next {
        Err(antt_appendvec::Full::Capacity { cap: entries }) => table_full(table, entries, cap),
        Err(antt_appendvec::Full::Commit { .. }) => arena_full_at(ArenaFull::Commit, 0),
        f.debug_struct("Terms")
        Fields {
        Fields { start, len }
        Fields { start, len }
        fields.clear(&ids.fields);
        fill: impl FnOnce(&Terms),
        fit
        fn atom(ts: &Terms, t: TmId, strict: bool, log: &Log) -> Result<String, TmId> {
        fn by_recursion(ts: &Terms, t: TmId, strict: bool, log: &Log) -> Result<String, TmId> {
        fn con_key(&self, _: ConRef) -> (Arc<str>, Arc<str>) {
        fn con_key(&self, c: ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        fn def_name(&self, _: DefId) -> Arc<str> {
        fn def_name(&self, d: DefId) -> std::sync::Arc<str> {
        fn ext_name(&self, _: crate::native::ExtIx) -> &'static str {
        fn ext_name(&self, _: crate::native::ExtIx) -> &'static str {
        fn join(and: bool, a: String, b: String, log: &Log) -> String {
        fn random(ts: &Terms, seed: &mut u64, depth: u32) -> TmId {
        fn record_name(&self, _: RecordId) -> Arc<str> {
        fn record_name(&self, r: RecordId) -> std::sync::Arc<str> {
        fn sort_name(&self, _: SortRef) -> Arc<str> {
        fn sort_name(&self, s: SortRef) -> std::sync::Arc<str> {
        for &leaf in &kept {
        for (i, raised) in [(1, 1), (2, 5), (3, 6)] {
        for _ in 0..4 {
        for _ in 0..4 {
        for cap in [
        for childless in [
        for quarter in [2usize << 30, 3 << 30, 18 << 30] {
        for round in 0..1_600u32 {
        for round in 0..3_000 {
        for s in FIXED_NAMES {
        for s in FIXED_NAMES {
        handle
        if a.start < SCRATCH {
        if a.start >= SCRATCH {
        if a.start >= SCRATCH {
        if by == 0 {
        if cap.nodes > id_space || cap.runs > id_space || payload > id_space {
        if fs.start < SCRATCH {
        if fs.start >= SCRATCH {
        if hi > self.args_len() {
        if id.0 < SCRATCH {
        if id.0 >= SCRATCH {
        if id.0 >= SCRATCH {
        if l.0 < SCRATCH {
        if l.0 < SCRATCH {
        if let Backing::Driver(w) = &self.backing {
        if let Some((names, _, sys)) = self.ext_parts(tm) {
        if let Some(id) = find() {
        if let Some(id) = find() {
        if let Some(id) = known {
        if let Some(r) = roots.iter().find(|r| r.0 >= SCRATCH) {
        if let Some(run) = self.level_runs.borrow().get(ls) {
        if let Some(w) = self.0.as_mut().filter(|_| std::thread::panicking()) {
        if levels == 0 {
        if ls.start < SCRATCH {
        if ls.start >= SCRATCH {
        if matches!(self.ts.backing, Backing::Hand(..)) {
        if n.0 >= SCRATCH {
        if n.0 as usize >= self.names_len() {
        if scratch {
        if self.adds_to_scratch() {
        if self.adds_to_scratch() {
        if self.adds_to_scratch() {
        if self.adds_to_scratch() {
        if self.held().is_none()
        if size <= 1 {
        if x.0 < SCRATCH {
        impl FnMut(Args) -> Args,
        impl FnMut(Fields) -> Fields,
        impl FnMut(LevelArgs) -> LevelArgs,
        interned: 1 << 16,
        interned: 1 << 20,
        join: &mut impl FnMut(bool, T, T) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
        let (a0, a1) = (self.shift(a0, 0, 1), self.shift(a1, 0, 1));
        let (added, all) = (add(w), w.nodes.used());
        let (args, w_args) = AppendVec::with_capacity(cap.runs)?;
        let (c0, c1) = (self.add(Tm::CofEq(i, e0)), self.add(Tm::CofEq(i, e1)));
        let (data, con) = (DataId(0), 0);
        let (e0, e1) = (self.add(Tm::I0), self.add(Tm::I1));
        let (fields, w_fields) = AppendVec::with_capacity(cap.runs)?;
        let (had, own) = ([w.nodes.used(), runs(w)], self.by_this_hand.get());
        let (i1, i2) = (root.level(one.clone()), root.level(two.clone()));
        let (is_it, in_turn) = (
        let (is_it, in_turn) = (|id| self.shared_name_is(Name(id), s), self.held().is_none());
        let (level_args, w_level_args) = AppendVec::with_capacity(cap.runs)?;
        let (level_atoms, w_level_atoms) = AppendVec::with_capacity(payload)?;
        let (level_ix, w_level_ix) = AtomicIndex::with_capacity(slots)?;
        let (levels, w_levels) = AppendVec::with_capacity(cap.interned)?;
        let (lit_bytes, w_lit_bytes) = AppendVec::with_capacity(room)?;
        let (lit_ix, w_lit_ix) =
        let (lits, w_lits) = AppendVec::with_capacity(lits_cap)?;
        let (lo, hi) = (a.start as usize, a.start as usize + a.len());
        let (mut done, mut kids): (Vec<TmId>, _) = (Vec::new(), Vec::new());
        let (mut finished, mut stopped) = (0, 0);
        let (mut names, mut cur) = (Vec::new(), tm);
        let (name_bytes, w_name_bytes) = AppendVec::with_capacity(payload)?;
        let (name_ix, w_name_ix) = AtomicIndex::with_capacity(slots)?;
        let (names, w_names) = AppendVec::with_capacity(cap.interned)?;
        let (node, _) = a_node_made_to_name_a_later_term(&ts);
        let (nodes, w_nodes) = AppendVec::with_capacity(cap.nodes)?;
        let (ours, theirs) = (Terms::new(), Terms::new());
        let (payload, lits) = (
        let (s, c) = (SortRef { data, sort: 0 }, ConRef { data, con });
        let (scratch, finals) = (self.adds_to_scratch(), self.final_len() as u32);
        let (scratch, finals) = (self.adds_to_scratch(), self.final_len() as u32);
        let (shared, one, other) = (copy(), copy(), copy());
        let (start, end) = (self.tail_base.get(), self.final_len() as u32);
        let (start, len) = (Draft::handle(to.args.len()), ts.len() as u32);
        let (start, len) = (Draft::handle(to.fields.len()), fs.len() as u32);
        let (Tm::CofAnd(a, b) | Tm::CofOr(a, b)) = tm else {
        let (x, l) = (theirs.name("next"), theirs.level(Level::constant(9)));
        let (x, y, z) = (ts.name("x"), ts.name("y"), ts.name("z"));
        let [(c0, a0), (c1, a1)] = self.sys_parts(s)[..] else {
        let _turn = self.one_turn();
        let a = sample(&one, Level::constant(0));
        let a = sample(&root, Level::constant(0));
        let a = self.fold_cof_levels(a, levels - 1, atom, join)?;
        let a = task.level(Level::constant(7));
        let a = ts.name("x");
        let added = |ts: &Terms, from: (usize, usize)| {
        let again = task.level(Level::constant(41));
        let alone = self.fold_cof(psi, atom, |and, a, b| and && a && b) == Ok(true);
        let app = ts.add(Tm::App(in_base, in_scratch));
        let ar = root.args(&[ty, ty1, v]);
        let as_stored =
        let at = pushed(
        let atom = |t| match self.get(t) {
        let atoms = level_atoms(&l);
        let b = root.add(Tm::App(a, a));
        let b = self.fold_cof_levels(b, levels - 1, atom, join)?;
        let b = task.level(Level::constant(7));
        let b = ts.name("y");
        let base_len = root.len();
        let bdry = self.path_boundary(a0, a1);
        let before = (one.nodes_written(), one.run_entries());
        let big = next(u64::from(n)) as usize;
        let bind = |b: TmId, f: &mut dyn FnMut(TmId, u32) -> TmId| match self.get(b) {
        let bind = |b: TmId| match self.get(b) {
        let bind = |b: TmId| ts.add(Tm::Bind(x, b));
        let binders = binders_of(form);
        let body = ours.add(Tm::I0);
        let body = self.add(Tm::ExtBody(body, bdry));
        let bogus = TmId(x.0 + 1);
        let bytes = (self.readers.lit_bytes).slice(r.off, r.off + r.len as usize);
        let c = ConRef {
        let c = |tm| Child { tm, binder: None };
        let cap = ArenaCapacity {
        let check = |t: &Terms, tag: &str| {
        let closed = |atom: TmId| match self.get(atom) {
        let cof = root.add(Tm::CofTop);
        let copy = || {
        let dim = |r: TmId| match self.get(r) {
        let drafted = |start: u32, len: u32, of: usize| {
        let driver = Terms::new();
        let early = Terms::over(root.shared());
        let eight_gb = ArenaCapacity::for_address_space(Some(8_000_000usize * 1024));
        let eight_runs = ArenaCapacity { runs: 8, ..roomy };
        let end = Draft::handle(it.nodes.len());
        let end = self.close_block(&[]).end;
        let f_name = root.name("f");
        let fields = |fs: Fields| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let fill = |ts: &Terms| {
        let finals = self.final_len() as u32;
        let find = || (self.shared.lit_ix).find(h, self.lits_len() as u32, is_it);
        let find = || (self.shared.name_ix).find(h, self.names_len() as u32, is_it);
        let first = || AtomicU32::new(SCRATCH);
        let form = next(FORMS);
        let four_nodes = ArenaCapacity { nodes: 4, ..roomy };
        let fresh = ts.name("fresh");
        let fs = root.fields(&[(x, ty), (y, ty1)]);
        let full = refusal_of(ArenaCapacity::with_nodes(1 << 16), |ts| {
        let full = refusal_of(cap, |ts| {
        let h = hash_of(&l);
        let h = hash_of(s);
        let h = lit_hash(&l);
        let hash_before = hash_term(&root, &NoRefs, in_base);
        let held = self.in_draft(to);
        let held = self.in_draft(to);
        let i = self.add(Tm::Var(Ix(0)));
        let id_space = SCRATCH as usize - 1;
        let ids = &self.ids;
        let in_a_region = |ts: &Terms| {
        let in_base = sample(&root, Level::constant(0));
        let in_scratch = sample(&ts, Level::constant(0));
        let in_scratch = task.level(Level::constant(41));
        let is_final = |t: TmId| self.has(t.0 as usize + 1, |w| &w.nodes, |r| &r.nodes);
        let is_it = |id| self.shared_atoms(LevelId(id)) == &*atoms;
        let k = a.start as usize + i;
        let k = fs.start as usize + i;
        let k = ls.start as usize + i;
        let kept = [
        let kids: Vec<TmId> = (binders.iter().zip(sizes))
        let known = match &self.backing {
        let l0 = root.level(Level::constant(0));
        let l0 = root.level(Level::constant(0));
        let l0 = ts.level(Level::constant(0));
        let l1 = root.level(Level::constant(1));
        let l2 = root.level(Level::constant(2));
        let l3 = root.level(Level::constant(3));
        let l7 = ts.level(Level::constant(7));
        let la = root.level_args(&[l1, l0]);
        let labels = |f: Fields| (0..f.len()).map(move |k| self.field(f, k).0);
        let lam = ts.add(Tm::Lam(x, v));
        let large = !limited && self.interned >= ArenaCapacity::LARGE.interned;
        let large = ArenaCapacity::LARGE;
        let late = Terms::over(root.shared());
        let late = Terms::over(root.shared());
        let later = Terms::over(root.shared());
        let later = ts.add(Tm::I1);
        let left = one.names_len() as u32;
        let levels = |l: LevelArgs, m: LevelArgs| {
        let lits_cap = payload;
        let ln = root.level(Level::constant(41));
        let ls = early.level(Level::constant(41));
        let ls = ts.level_args(&[]);
        let minted = ts.level(Level::constant(9));
        let mixed = ts.add(Tm::Sys(ts.args(&[in_base, in_scratch])));
        let more = root.add(Tm::App(in_base, in_base));
        let mut children = Vec::new();
        let mut cur = t;
        let mut done: Vec<T> = Vec::new();
        let mut far: std::collections::HashSet<TmId, FixedState> = Default::default();
        let mut fit = ArenaCapacity::LARGE;
        let mut it = kids.iter().copied();
        let mut names = Vec::new();
        let mut near = vec![0u64; top.checked_sub(low).map_or(0, |n| n as usize / 64 + 1)];
        let mut next = std::collections::HashMap::with_hasher(FixedState::default());
        let mut next = |n: u64| {
        let mut next = || it.next().expect("child count matches");
        let mut one = Terms::new();
        let mut one = Terms::new();
        let mut one = Terms::new();
        let mut other = Terms::over(&self.shared);
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut pen = pen.borrow_mut();
        let mut rebuilt: IdMap<(TmId, u32), TmId> = IdMap::default();
        let mut seed = 0x9e37_79b9_7f4a_7c15;
        let mut stack: Vec<TmId> = roots.to_vec();
        let mut task = Terms::over(root.shared());
        let mut task = Terms::over(root.shared());
        let mut var = |ts: &Terms, _, i: u32, under: u32| {
        let mut work = vec![(a, b)];
        let mut work = vec![Next::Term(phi)];
        let mut work: Vec<(TmId, u32, Option<usize>)> =
        let n = binders.len() as u32;
        let named = |cap: ArenaCapacity, fill: &dyn Fn(&Terms)| {
        let nm = root.name("unsettled");
        let node = match self.get(t) {
        let node = self.get(t);
        let node = self.get(t);
        let node = ts.add(Tm::Sys(run));
        let nodes = nodes.clamp(1 << 16, SCRATCH as usize - 1);
        let nodes = s.nodes.reader().live(live); // first: see the struct's comment
        let ns = early.name("unsettled");
        let of = it.of.get_or_insert_with(|| Arc::clone(&self.shared));
        let ok = self.is_well_made(t, scratch, tm_ok, runs);
        let Ok(shifted) = self.rebuild_free_vars_each(t, Some(cutoff), &mut var, |_| Ok(()));
        let older = ts.add(Tm::I0);
        let one = Level::param(LevelParam(0), 1);
        let other = one.hand();
        let other = one.hand();
        let other = one.hand();
        let other = root.level(Level::constant(40));
        let other = Terms::over(root.shared());
        let other = Terms::over(root.shared());
        let over_them = ts.add(Tm::Con(c, ts.args(&kept)));
        let payload = cap.interned.checked_mul(16).ok_or(too_large)?;
        let pi = root.add(Tm::Pi(y, ty, rec));
        let pi = ts.add(Tm::Pi(x, ty, ty));
        let pins = |phi, end| {
        let published = root.level(Level::constant(41));
        let published = root.shared().len();
        let r = self.readers.lits.get(id.0 as usize);
        let readers = Readers::of(shared, false);
        let rec = root.add(Tm::RecTy(fs));
        let rec = ts.add(Tm::RecTy(
        let repeating = ts.shift(ts.add(Tm::App(one, other)), 0, 1);
        let reserved = |g: crate::Globals| g.terms().shared().capacity();
        let room = cap.literal_bytes(crate::address_space_limit().is_some());
        let room = |nodes| ArenaCapacity::with_nodes(nodes).literal_bytes(false);
        let roomy = ArenaCapacity {
        let root = Terms::new();
        let root = Terms::new();
        let root = Terms::new();
        let root = Terms::new();
        let root = Terms::new();
        let root = Terms::new();
        let root = Terms::new();
        let run = driver.args(&[unpublished, unpublished]);
        let run = self.level_args(ls);
        let run = ts.args(&[older, older]);
        let run = |a: Args, f: &mut dyn FnMut(TmId, u32) -> TmId| {
        let run = |node: Tm, a: Args| -> Vec<Child> {
        let runs = (
        let runs = (
        let runs = |w: &Writers| w.args.used() + w.fields.used() + w.level_args.used();
        let s = &self.scratch;
        let sargs = root.args(&[cof, v]);
        let says = |how: ArenaFull, limit: u64| {
        let scratch = self.adds_to_scratch();
        let Scratch {
        let shared = &shared;
        let shared = Arc::clone(writers.shared());
        let shared = Arc::new(SharedTerms {
        let shared = root.level(Level::constant(1));
        let shared = ts.level(Level::constant(3));
        let sharing = ts.shift(ts.add(Tm::App(shared, shared)), 0, 1);
        let sixteen_interned = ArenaCapacity {
        let sizes: Vec<u32> = (0..binders.len())
        let slots = cap.interned.checked_mul(4).ok_or(too_large)?;
        let slots = |entries: usize| {
        let small = crate::store::Limits::on(crate::StackBudget::UNLIMITED)
        let start = if scratch {
        let start = if scratch {
        let start = if self.adds_to_scratch() {
        let start = self.at(1, start);
        let start = self.at(2, start);
        let sys = root.add(Tm::Sys(sargs));
        let sys = task.add(Tm::Sys(run));
        let sys = ts.add(Tm::Sys(ts.args(&[ts.add(Tm::CofTop), x])));
        let tail = u32::try_from(writers.nodes.used()).expect("fits u32");
        let task = Terms::over(driver.shared());
        let task = Terms::over(root.shared());
        let task = Terms::over(root.shared());
        let task = Terms::over(root.shared());
        let text_before = Printer::new(
        let the = ts.add(Tm::The(pi, lam));
        let theirs = (other.nodes_written(), other.run_entries());
        let theirs = [0; 3].map(|_| in_a_region(&other));
        let tm = self.get(phi);
        let Tm::Sys(_) = self.get(s) else { return None };
        let Tm::Sys(a) = self.get(s) else {
        let tm_ok = |id: TmId| self.run_entry_ok(id, scratch, finals);
        let too_large = antt_appendvec::ReserveError::TooLarge;
        let top = roots.iter().map(|t| t.0).max().unwrap_or(0);
        let ts = Terms::driver(SharedTerms::reserve(cap)?);
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::new();
        let ts = Terms::over(root.shared());
        let ts = Terms::over(root.shared());
        let ts = Terms::with_capacity(cap).expect("a small arena is reserved");
        let two = one.max(&Level::param(LevelParam(1), 0));
        let two_again = Level::param(LevelParam(1), 0).max(&Level::param(LevelParam(0), 1));
        let ty = root.add(Tm::Type(l0));
        let ty = ts.add(Tm::Type(l0));
        let ty = ts.add(Tm::Type(ts.level(l)));
        let ty = |ts: &Terms| ts.add(Tm::Type(ts.level(Level::constant(0))));
        let ty1 = root.add(Tm::Type(l1));
        let ty2 = root.add(Tm::Type(l2));
        let under = |x, tm| Child {
        let unpublished = driver.add(Tm::I0);
        let unwinds = || {
        let v = root.add(Tm::Var(Ix(0)));
        let v = self.arg_vec(a);
        let v = self.arg_vec(a);
        let v = ts.add(Tm::Var(Ix(0)));
        let w = pen.as_mut().expect("this hand's turn");
        let writers = match std::mem::replace(&mut self.backing, Backing::Task) {
        let writers = Writers {
        let x = root.name("x");
        let x = ts.add(Tm::Var(Ix(0)));
        let x = ts.add(Tm::Var(Ix(0)));
        let x = ts.name("x");
        let y = root.name("y");
        let z = root.name("z");
        level_args.clear(&ids.level_args);
        level_ids.borrow_mut().clear();
        LevelArgs {
        levels.clear(&ids.levels);
        levels: u32,
        lit_ids.borrow_mut().clear();
        lits.clear(&ids.lits);
        loop {
        low: u32,
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match &self.backing {
        match form {
        match form {
        match self.get(t) {
        match self.get(t) {
        match self.held() {
        match self.held() {
        match self.held() {
        match t {
        matches!(self.backing, Backing::Task)
        move |t| (DRAFT..end).contains(&t.0) || is_final(t)
        mut atom: impl FnMut(TmId) -> Result<T, E>,
        mut each: impl FnMut(&Terms) -> Result<(), E>,
        mut f: impl FnMut(TmId, Tm),
        mut join: impl FnMut(bool, T, T) -> T,
        n: usize,
        name_ids.borrow_mut().clear();
        names.clear(&ids.names);
        no_such_final(what, k as u32, r.len())
        no_such_final(what, k as u32, w.used())
        nodes.clear(&ids.nodes);
        nodes: 1 << 24,
        nodes: 1 << 29,
        Ok(done.pop().expect("the root's result"))
        Ok(done.pop().expect("the term's result"))
        Ok(i) => i,
        Ok(join(matches!(tm, Tm::CofAnd(..)), a, b))
        Ok(ts)
        Ok(writers)
        one.add(Tm::Sys(one.args(&[a, a])));
        other
        other.add(Tm::App(a, a));
        other.add(Tm::Sys(other.args(&[a, a, a, a])));
        other.backing = Backing::Hand(writers, None.into());
        other.ids = Arc::default();
        other.readers = Readers::of(&self.shared, true);
        other.region.set(Region::Closed);
        other.tail_base.set(end);
        out
        out.push(k);
        out.push(u64::from(p.0));
        payload(
        payload(
        phi: TmId,
        phi: TmId,
        phi: TmId,
        read: impl FnOnce(&Readers) -> &Reader<T>,
        Readers {
        root.close_block(&[a]);
        root.close_block(&[b]);
        root.close_block(&[in_base]);
        root.close_block(&[pi, sys]);
        root.close_block(&[ty2]);
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        root.settle();
        roots: &[TmId],
        run
        runs: 1 << 24,
        runs: 1 << 29,
        s.nodes.is_empty()
        scratch: bool,
        ScratchIds {
        ScratchRegion { ts: self }
        seed: &mut u64,
        self.0
        self.0 >= SCRATCH
        self.add(node)
        self.add(Tm::Ext(x, body))
        self.add(Tm::ExtApp(self.args(&[p, r])))
        self.add(Tm::Sys(self.args(&[c0, a0, c1, a1])))
        self.args.clear();
        self.args.publish();
        self.args.refresh();
        self.args.shrink_to(1 << 14);
        self.backing = Backing::Hand(Arc::clone(&writers), None.into());
        self.cap
        self.drop_scratch();
        self.drop_scratch();
        self.drop_scratch();
        self.each_child(t, &mut |c| out.push(c));
        self.end.saturating_sub(self.start) as usize
        self.fields.clear();
        self.fields.publish();
        self.fields.refresh();
        self.fields.shrink_to(1 << 14);
        self.fold_cof(phi, closed, |_, (), ()| ()).is_ok()
        self.fold_cof_levels(phi, crate::interval::SHALLOW, &mut atom, &mut join)
        self.for_each_reachable_mostly_from(u32::MAX, roots, f)
        self.get_level(self.level_arg_id(ls, i))
        self.len == 0
        self.len == 0
        self.len == 0
        self.len as usize
        self.len as usize
        self.len as usize
        self.len() == 0
        self.level_args.publish();
        self.level_args.refresh();
        self.level_atoms.publish();
        self.level_atoms.refresh();
        self.level_runs.borrow_mut().insert(ls.into(), run);
        self.levels.publish();
        self.levels.refresh();
        self.lit_bytes.publish();
        self.lit_bytes.refresh();
        self.lits.publish();
        self.lits.refresh();
        self.name_bytes.publish();
        self.name_bytes.refresh();
        self.names.publish();
        self.names.refresh();
        self.nodes.clear();
        self.nodes.len()
        self.nodes.publish_to(tail);
        self.nodes.refresh();
        self.nodes.shrink_to(1 << 14);
        self.push_children_under(t, 0, &mut children);
        self.readers = Readers::of(&self.shared, true);
        self.readers.refresh();
        self.rebuild_free_vars_each(t, None, var, |_| Ok(()))
        self.region.get() == Region::Open
        self.region.set(Region::Closed);
        self.region.set(Region::Open);
        self.reserved(crate::address_space_limit().is_some())
        self.scratch.nodes.row(t.0)
        self.settle();
        self.shared_name(n)
        self.start <= t.0 && t.0 < self.end
        self.start >= SCRATCH
        self.start >= SCRATCH
        self.start >= SCRATCH
        self.tail_base.set(end);
        self.ts.close_region();
        self.ts.region.set(Region::Sealed);
        self.with_level(id, Level::clone)
        self.with_lit(id, Lit::clone)
        self.write(|w| w.args.truncate(run.start as usize));
        self.write(|w| {
        shifted
        size: u32,
        Some(match node {
        Some(self.add(match node {
        std::thread::Builder::new()
        t @ (Tm::Var(_)
        t.0 < finals || (scratch && t.0 >= SCRATCH && self.scratch.nodes.row(t.0).is_some())
        t: Tm,
        t: TmId,
        table_full(table, room, cap)
        task.get(task.children(sys)[0]);
        task.reset();
        task.reset();
        task.reset();
        Terms {
        Terms {
        Terms::with_capacity(ArenaCapacity::SMALL).unwrap_or_else(|e| panic!("Terms::new: {e}"))
        Tm::App(t, u) => Tm::App(tm(t), tm(u)),
        Tm::Bind(x, t) => Tm::Bind(x, tm(t)),
        Tm::Box(_) => k >= 4 && (k - 4) % 3 == 1,
        Tm::Box(r) => Tm::Box(a(r)),
        Tm::Cap(r) => Tm::Cap(a(r)),
        Tm::CLam(x, t) => Tm::CLam(x, tm(t)),
        Tm::Coe(t, u, v, w) => Tm::Coe(tm(t), tm(u), tm(v), tm(w)),
        Tm::CofAnd(t, u) => Tm::CofAnd(tm(t), tm(u)),
        Tm::CofEq(t, u) => Tm::CofEq(tm(t), tm(u)),
        Tm::CofOr(t, u) => Tm::CofOr(tm(t), tm(u)),
        Tm::Con(c, r) => Tm::Con(c, a(r)),
        Tm::DataTy(d, r) => Tm::DataTy(d, ls(r)),
        Tm::Def(d, r) => Tm::Def(d, ls(r)),
        Tm::Elim(d, r) => Tm::Elim(d, ls(r)),
        Tm::Ext(x, t) => Tm::Ext(x, tm(t)),
        Tm::ExtApp(r) => Tm::ExtApp(a(r)),
        Tm::ExtBody(t, u) => Tm::ExtBody(tm(t), tm(u)),
        Tm::ExtLam(x, t) => Tm::ExtLam(x, tm(t)),
        Tm::FCoe(t, u, v, w) => Tm::FCoe(tm(t), tm(u), tm(v), tm(w)),
        Tm::HCom(_) | Tm::Cap(_) => k >= 4 && k % 2 == 1,
        Tm::HCom(r) => Tm::HCom(a(r)),
        Tm::ILam(x, t) => Tm::ILam(x, tm(t)),
        Tm::InS(t) => Tm::InS(tm(t)),
        Tm::Lam(x, t) => Tm::Lam(x, tm(t)),
        Tm::LamP(t, u) => Tm::LamP(tm(t), tm(u)),
        Tm::Let(x, t, u, v) => Tm::Let(x, tm(t), tm(u), tm(v)),
        Tm::OutS(t) => Tm::OutS(tm(t)),
        Tm::PathCon(c, r) => Tm::PathCon(c, ls(r)),
        Tm::Pi(x, t, u) => Tm::Pi(x, tm(t), tm(u)),
        Tm::PrfType(t) => Tm::PrfType(tm(t)),
        Tm::Proj(t, f) => Tm::Proj(tm(t), f),
        Tm::Rec(r) => Tm::Rec(fs(r)),
        Tm::RecordTy(x, r) => Tm::RecordTy(x, ls(r)),
        Tm::RecTy(r) => Tm::RecTy(fs(r)),
        Tm::Spec(r) => Tm::Spec(a(r)),
        Tm::SubTy(t, u, v) => Tm::SubTy(tm(t), tm(u), tm(v)),
        Tm::Sys(r) => Tm::Sys(a(r)),
        Tm::TCoe(_) => k == 2,
        Tm::TCoe(r) => Tm::TCoe(a(r)),
        Tm::The(t, u) => Tm::The(tm(t), tm(u)),
        Tm::V(t, u, v, w) => Tm::V(tm(t), tm(u), tm(v), tm(w)),
        Tm::VIn(r) => Tm::VIn(a(r)),
        Tm::VProj(r) => Tm::VProj(a(r)),
        tm_ok: impl Fn(TmId) -> bool,
        TmId(at)
        TmId(Draft::handle(to.nodes.len() - 1))
        TmId(k)
        TmId(self.at(0, t.0))
        to.args.extend(ts);
        to.fields.extend(fs);
        to.nodes.push(t);
        true
        ts.add(Tm::App(x, bogus));
        ts.add(Tm::Pi(ts.name("x"), ty, rec))
        ts.cut_argument_runs_from(run);
        ts.for_each_reachable(&[node], |_, _| {});
        ts.settle();
        ts: &Terms,
        type Log = std::cell::RefCell<Vec<String>>;
        u32::MAX
        u32::try_from(k + DRAFT as usize).unwrap_or_else(|_| arena_full())
        under: u32,
        unshared_under: Option<u32>,
        use crate::digest::hash_term;
        use crate::level::LevelParam;
        use crate::level::LevelParam;
        use crate::print::Printer;
        use crate::store::{Resource, ResourceLimitExceeded};
        use std::mem::size_of;
        use std::panic::{AssertUnwindSafe, catch_unwind};
        use Tm::*;
        v.chunks(2).map(|c| (c[0], c[1])).collect()
        var: &dyn Fn(u32, u32) -> u32,
        var: &mut FreeVar<'_, E>,
        w.publish_below(all);
        while fit.nodes > 1 << 16 && limit.is_some_and(|limit| fit.reserved(true) > limit / 4) {
        while let Some((n, under, expanded)) = work.pop() {
        while let Some(both) = work.pop() {
        while let Some(next) = work.pop() {
        while let Some(t) = stack.pop() {
        while let Tm::Bind(x, b) = self.get(cur) {
        write!(f, "SharedTerms({} nodes)", self.nodes.len())
        written: impl FnOnce(&Writers) -> &Writer<T>,
        {
        | Tm::CofBot
        | Tm::CofSym(_)
        | Tm::CofTop
        | Tm::CofType
        | Tm::I0
        | Tm::I1
        | Tm::IType
        | Tm::Lit(_)) => t,
        | Tm::Meta(_)
        | Tm::Prf
        | Tm::Type(_)
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &self.scratch;
        } else if let Backing::Hand(..) = self.backing {
        } else if let Backing::Hand(..) = self.backing {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        }))
        });
        });
        });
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
        };
        };
        };
     stays in the arena as dead nodes, and the session can be used as before";
    "an index of the term arena filled before its table: a KERNEL BUG, please report it";
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)] // (kept out of its callers' frames, which recurse: `stack.rs`)
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[should_panic(expected = "names nothing in this arena")]
    #[should_panic(expected = "of which this arena sees")]
    #[should_panic(expected = "which is not an OLDER term")]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (mut a, mut fs, mut ls): (
    )
    )
    )
    )
    )
    )
    )
    ) -> bool {
    ) -> bool {
    ) -> crate::store::ResourceLimitExceeded {
    ) -> Result<T, E> {
    ) -> Result<T, E> {
    ) -> Result<T, E> {
    ) -> Result<TmId, E> {
    ) -> TmId {
    ) {
    ),
    // (every read is inlined: a node is 20 bytes, which a call returns through a slot on its caller's
    // ---- data types (`docs/kernel/signatures.md`, `eliminators.md`) ----
    // ---- the cubical fragment (`docs/kernel/cubical.md`) ----
    // ---- the universe (`docs/kernel/universe.md`) ----
    // ------------------------------------------------------------------ shared payloads
    // stack. With no read a call the compiler can load just the fields the caller uses)
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    /// # Errors
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// ([`crate::globals::Worker`]). It closes no blocks.
    /// ([`Terms::pathp`]).
    /// ([`Writers::shared`]; [`Terms::driver`] takes them).
    /// (`core.md`, "Π and records").
    /// (`data::rescope`, `derive`'s copies, [`Terms::shift`]) and the front ends' marker passes; it is an
    /// (`docs/kernel/extension-types.md` §6). `body` is scoped under the binder `x`; `a0`, `a1` are
    /// (`docs/kernel/extension-types.md`), one interval-binder layer per node: the child is the next
    /// (`docs/parallelism.md`, stage two, on per-item handles).
    /// (`i < under`), item references and level-carrying leaves are kept as they are, and every
    /// (`scratch`) or to the final tables, whose nodes name final runs only.
    /// (an item's own block). Those nodes are marked in a bit set and the older ones in a hash set: `low` decides that, and
    /// (as cctt's `LLam`), because evaluation and read-back must instantiate the body with a
    /// (done on the table itself: no public call cuts a run under a node it keeps).
    /// (n ≥ 1). `PathP (i.A) a₀ a₁` is the unary instance with boundary `[i=0 ↦ a₀ | i=1 ↦ a₁]`
    /// 2²⁹ nodes, ≈27 GiB of address space: what [`Self::for_this_process`] gives in a process
    /// [`Self::for_this_process`]'s rule for a given address-space limit (`None`: unlimited).
    /// [`Self::with_nodes`]'s 2¹⁶ floor. Address space only: nothing is resident until written.
    /// [`Self::with_nodes`], within a sixty-fourth of the largest, whose reservation fits a quarter of the limit (the rest is left for
    /// [`SharedTerms::reserve`] returned) and builds in place.
    /// [`Terms::add`], into a draft.
    /// [`Terms::children`] order: `let`'s body, a Π's codomain and a λ's body are under one
    /// [`Terms::children`] without the allocation: `f` on every direct child of `t`, in order.
    /// [`Terms::fold_cof`] makes the calls a plain recursion makes, in its order, and after the
    /// [`Terms::fold_cof`] with its work on the heap. Out of line, so that its lists are in no
    /// [`Terms::fold_cof`]: a recursion for the first `levels` levels, the loop for what is below.
    /// [`Terms::for_each_reachable`], for a caller who knows that most of what is reachable has an id of `low` or more
    /// [`Terms::len`] is not: a scratch numbering jumps over the ids that other arenas drew. What is
    /// [`Terms::level_args`], which outside a scratch region gives the run again that it gave for the same levels.
    /// [`Terms::map_shape`], which adds the `Bind` nodes round its bound positions again and shares its childless leaves.
    /// [`Terms::rebuild_free_vars`], calling `each` before each node it rebuilds.
    /// [`Terms::reset`], where this is cleared with the rest). A repeat is answered from here.
    /// [`Terms::scratch`], unless a caller further out has the region.
    /// [`Terms::with_level`] borrows a level).
    /// [`Tm::DataTy`] node, and then its parameters. It is no term.
    /// `(ps : Γ_P) → (P̄ : motives) → (m̄ : methods) → (δ : Δ) → (x : X ps δ) → P_X δ x`; the extra
    /// `(ps : Γ_P) → Type ℓ` applied to its parameters; its literals are `record {…}` and its
    /// `(x : A) → B`.
    /// `*` : `[φ]` when the context entails `φ`.
    /// `0..n`), is built from those binders and `0`, `1` alone — the side condition that makes
    /// `0`, `1` : 𝕀 (interval *variables* are ordinary `Var`s bound by a Π/λ over `𝕀`).
    /// `?m` — reserved for the elaborator; never admitted (`ErrorKind::MetaInKernel`).
    /// `[x=0 ↦ a₀↑ | x=1 ↦ a₁↑]` under one binder `x` (index 0), the endpoints weakened under it.
    /// `[φ]` — the proof pretype of a cofibration, usable only as a Π domain.
    /// `[φ₁ ↦ t₁ | … | φₙ ↦ tₙ]` — the term-level split; the run is `φ₁, t₁, …, φₙ, tₙ`.
    /// `A [φ ↦ u]` — the cubical subtype; `u` is checked under `φ` (typically a `Sys`).
    /// `A [φ₁ ↦ u₁ | …]` under an extension type's binders: the family and the boundary — a `Sys`
    /// `Arc`), a task's built from the payload bytes.
    /// `bind` a `Bind` over a [`Tm::Spec`], `ē` the ARGUMENT's indices (at stage `r`; they do not
    /// `box r s A [φ₁ ↦ (z.B₁) u₁ | …] a` (checkable; at `r = s` it is `a`, under a true `φₖ` it
    /// `c t̄` — a POINT constructor applied to exactly its fields. Checkable only: the parameters
    /// `cap r s A [φ₁ ↦ i.B₁ | …] t`: the projection out of the formal composite type
    /// `cap` asks is the usual cause), refuses to commit an index (a commit or memory limit), or
    /// `coe r s (x.A) t`: `Coe(r, s, bind, t)` with `bind` a `Bind` node.
    /// `c{ℓ̄}` — a PATH constructor, a constant of type `(ps : Γ_P) → (x̄ : fields) → (i : 𝕀) →
    /// `c{ℓ̄}` — a reference to an admitted definition, instantiating its level parameters.
    /// `docs/parallelism.md`, stage two). Every scratch id this arena issued before the reset names
    /// `e @ r₁ … rₙ` — application at n dimensions: the run is `e, r₁, …, rₙ` (n ≥ 1). Under a face of the boundary of
    /// `e`'s type that holds at `r̄` it is that face's component, on a stuck `e` too.
    /// `elim_X{ℓ̄, κ}` — a sort's eliminator, a constant of type
    /// `entries` is the capacity `table` reserved.
    /// `Ext (i₁ … iₙ). A [φ₁ ↦ u₁ | …]` — the n-ary extension type
    /// `Ext` layer or the innermost [`Tm::ExtBody`], so the arity is the length of the chain
    /// `fcoe r s (z. X ps ē(z)) t` — formal coercion between the indices of an indexed sort, a
    /// `Globals::begin_checking` — `docs/parallelism.md`, "The session arena"). Readers that take
    /// `hcom r s (Type ℓ) [φₖ ↦ i.Bₖ] A` CARRYING THAT TYPE'S DATA — the run is `r, s, A, t, φ₁, b₁, …`
    /// `hcom r s A [φ₁ ↦ x.t₁ | …] cap`: the run is `r, s, A, cap, φ₁, b₁, …` with `bᵢ` `Bind` nodes.
    /// `in_s t` (checkable); `out_s t`, which is `u` where the face `φ` of `t`'s type `A [φ ↦ u]` holds, on a stuck `t` too.
    /// `LARGE` with the node count replaced (the `--arena-nodes` flag, or what fits an
    /// `let w = K arg in T`, forty redexes deep, never came back from being re-scoped).
    /// `let x : A = t in u`.
    /// `p @ r` — the unary extension application.
    /// `PathP (x. A) a₀ a₁` — the unary extension type `Ext (x). A [x=0 ↦ a₀ | x=1 ↦ a₁]`
    /// `PathP`: were any other spelling taken, a print would read back as another term.
    /// `r = s`, `φ ∧ ψ`, `φ ∨ ψ`, `⊤`, `⊥` : 𝔽.
    /// `Readers` takes its lengths in, so a reader that sees a node sees whatever it names.
    /// `record {f₁ = t₁; …}` — a record literal: checkable only, fields in the type's order.
    /// `reset` forgets what a task's arena remembered. The driver holds levels 40 and 41
    /// `roots` are the item's: a scratch handle among them is refused here, and one past the arena's
    /// `R{ℓ̄}` — a declared (nominal) record's type former, a constant of type
    /// `settle` publishes a run whole, the node it names only once its segment is closed: a task's
    /// `stack.rs`). Children are finished left to right before their parent.
    /// `t u`.
    /// `t.f` — projection of a named field.
    /// `t` rebuilt bottom-up with every FREE variable occurrence replaced: a `Var` node with
    /// `t` with its free variables of index `≥ cutoff` shifted up by `by` (weakening under `by`
    /// `table`, or the scratch table of its kind, has no room for the entry or run being added;
    /// `tail`, where the open segment starts: what lies above it — a
    /// `tcoe r s (z. X ps(z)) ⟨ē⟩ t` — total-space coercion along a PARAMETER line (CH Fig. 8),
    /// `the A t` — ascription, the one switch from checking to inference.
    /// `Type ℓ`.
    /// `V r A B e` — at `r = 0` it is `A`, at `r = 1` it is `B`; `e : Equiv A B` lives under `r = 0`.
    /// `var(self, node, i - under, under)` — a term scoped at that node (the callee weakens what
    /// `vin r A B e u v` (checkable; at `r = 0` it is `u`, at `r = 1` it is `v`): the introduction
    /// `vproj r A B e t` (`e.0 t` at `r = 0`, `t` at `r = 1`): the projection out of `V r A B e`
    /// `x. t` — a bare binder of an interval variable: the type line of `coe`, a tube of `hcom`.
    /// `x` — a bound variable.
    /// `X{ℓ̄} ps` under the binder of a `tcoe`, and nowhere else: the run is the name of a sort, a
    /// `X{ℓ̄}` — a sort's type former, a constant of type `(ps : Γ_P) → (δ : Δ) → Type ℓ`, applied
    /// `{f₁ : A₁; …; fₙ : Aₙ}` — a record type: a dependent telescope of named fields (possibly
    /// `λ*:φ. t` — abstraction over the proof sort `[φ]`; carries `φ` so that evaluation and
    /// `λi. t` over the interval and `λα. t` over `𝔽`: the binder's sort is part of the term
    /// `λx. t` — checkable only; the domain comes from the type.
    /// `Π (x : Type ℓ). record { f : x; g : Con-free system }` — a term touching every side
    /// `Υ d` : 𝔽 — the proposition symbol that the entry `d` of the table declares: a cofibration
    /// `⟨i⟩ t` — dimension abstraction at an extension type (checkable only; nested for n > 1:
    /// `𝔽` — the pretype of cofibrations, usable only as a Π domain.
    /// `𝕀` — the interval pretype, usable only as a Π domain.
    /// a back-reference): a producer should make the node sharing within one item's term a
    /// A boundary family's binder names and its `Sys`: `tm` is either an `Ext` chain (the type's own
    /// A cache's hash tells a term that shares a subterm from one that repeats it, and `shift`
    /// A cache: every entry is what the probe would find, since levels are never discarded
    /// A driver arena over a fresh shared arena of the given capacity, fixed names interned.
    /// A driver arena over a fresh shared arena of the SMALL capacity (the kernel's unit tests; a session sizes its arena through `Globals::with_limits`). The kernel's fixed
    /// A hand draws from counters of its own, so what it writes spends none of the session's ids. It issues none of its own twice.
    /// A level an arena has been asked for before gets the same id again: on the driver and on a
    /// A native extension's SCALAR literal: a closed
    /// A node the input SHARES is rebuilt once per number of binders it is met under, and the
    /// A random tree over every form that has children, nothing shared, of a few times `size` nodes.
    /// A refused commit and the id space have their own words and name no table.
    /// A run table that fills before the node table is the one the refusal names, with its own
    /// A scratch arena over the shared arena reads what the driver published, numbers its own
    /// A second arena that adds final terms to the same tables. From here on this one and it take turns. It counts its scratch ids by itself, as another session's arena does.
    /// a size passes the `u32` id space (`TooLarge`, which names no figure); the message says which.
    /// A small arena, what [`Terms::new`] opens (the kernel's unit tests): 2²⁴ nodes, ≈0.6 GiB
    /// A table met the `u32` space of ids and run offsets.
    /// A tree shifted has the content hash of the same tree built with its variables already
    /// A value the driver has interned but NOT yet settled is invisible to a task that starts
    /// above it belongs to the candidate being built (`docs/parallelism.md`, per-definition term
    /// added with no region open is final, and no public call takes it back. Each of the region's
    /// Address space a [`SharedTerms`] of this capacity reserves, in bytes: the sum over its ten
    /// address-space limit (`RLIMIT_AS`, `ulimit -v`); otherwise a capacity by
    /// address-space limit), the other tables scaled to it in LARGE's proportions.
    /// adds go into the region, under scratch handles. Dropping the guard drops the region WHOLE; a
    /// admitted item's [`Block`] (or is inter-task scratch, or published); everything at or
    /// After a reset a task mints under new ids and remembers nothing of the old ones, and a shared
    /// against has computed to `A` or a `Bₖ[s]`. A kernel forms the composite, checks the
    /// All of it becomes final, in one turn, and it is empty again.
    /// already exist, as for [`Terms::add`].
    /// Also says whether this call added it (a fact about this arena's history, which a shared
    /// An `Err` from it aborts the rebuild. A caller that holds what it builds to a limit tests the
    /// An empty scratch arena over the shared arena AS PUBLISHED NOW: reads see that snapshot,
    /// An extension application's parts: the head and the dimensions, of which there is at least one.
    /// An honest node whose run is then cut away under it and filled again, naming a later node
    /// an id of its own.
    /// and the driver's ids are final.
    /// anything. The formation rule enforces that. Meaningful only as the innermost
    /// Appends `t`'s direct children to `work`, each with `under` plus the number of variables `t`
    /// Appends a node and returns its handle.
    /// are as deep as flat source makes them (an application spine is one `App` per argument;
    /// are rebuilt, a subterm that `t` shares once per use. The stack it uses does not grow with `t`'s
    /// arena added meanwhile, whatever other arenas over the session did. (A difference of
    /// arena does not hold now. (For a table with an entry per node written. The handles' own numbers
    /// arena has not issued. What a run names was tested when the run was made. A node is therefore
    /// arena makes other tasks' business).
    /// arena then sees the run and not the node, and the first read of that node is refused in words.
    /// arena's refusal ([`ArenaFull::Table`]).
    /// arena's scratch as it stands (its region was dropped, or it is another arena's).
    /// argument runs.
    /// arguments and cubical operations' operands, records' fields, level arguments. (For the
    /// around that child (0 or 1). `None` for the other forms. The companion of `shape` for
    /// As [`Terms::shift`], if an endpoint holds the index `u32::MAX`.
    /// At `A = Type ℓ` this is the formal composite type.
    /// at), not in its tree: an elaborator's zonked type shares a
    /// be exponentially larger than its node count (a data declaration's field type
    /// below the open segment (an item admitted, or a load's prepared items at
    /// binder, a record TYPE's k-th field under the k earlier fields, a cubical form's bound
    /// binders inserted at `cutoff`). Variables below the cutoff and constants are shared; other nodes
    /// binds around it ([`Terms::children_under`] says which). For a walk that keeps a work list, so
    /// blocks, stage one).
    /// borrows a scratch one instead).
    /// bound sort, which has no parameters, indices or levels); interval-free and variable-free.
    /// boundary it is on.
    /// boundary — the family is skipped) or a `Bind` chain around the system (a boundary read back by itself).
    /// built naming only older nodes, and no cycle can be built. This is an API-misuse check on the
    /// Call `f` once on every node reachable from `roots` (the roots included), in no
    /// caller (an elaborator or parser building terms bottom-up satisfies it automatically), not a
    /// caller's frame.
    /// candidate under construction — stays unpublished until its block is closed. Order:
    /// canonical form of the data type the session has bound to that extension, abbreviating a
    /// capacity: here the argument table has room for eight entries and the node table for 2¹⁶,
    /// CARRYING THAT TYPE'S DATA — the run is `r, A, B, e, t` — so that its rule (the carried data
    /// CARRYING THAT TYPE'S DATA — the run is `r, s, A, a, φ₁, b₁, u₁, …` with `bₖ` `Bind` nodes,
    /// chain of length ≥ 1 ending in an `ExtBody` whose boundary is a `Sys` node.
    /// charged as steps must be the same on every schedule.)
    /// checked against has already computed to `A` or `B`. A
    /// child of an `Ext` chain.
    /// Close the current task's segment as a block, and start a new segment.
    /// cofibration variable: the condition that makes the former Kan) and need not cover
    /// come from the type it is checked against and are written nowhere in the term (R3); the
    /// components against it, and compares it with the expected type.
    /// Computes a result for the cofibration TERM `phi` bottom-up over its `∧` and `∨`, in stack that
    /// constructor is [`Tm::PathCon`].
    /// constructor it carries the level arguments and takes the parameters, because its value
    /// constructor layer off it wherever a rule matches on a constructor. Infers its type (the
    /// constructor term of it (`5` for `suc (suc … zero)`) — the extension peels one
    /// cooltt's elaboration of the cofibration in the empty local environment.
    /// decided from the term under every restriction, including where the composite checked
    /// difference of two readings with nothing opened or dropped between them, as [`Terms::nodes_written`].)
    /// does not grow with their nesting (why: `stack.rs`). The calls come in the order a plain
    /// Drop everything in this arena's scratch. Its ids are never issued again.
    /// each of the tree's but the leaves it keeps.
    /// each payload arena holds sixteen atoms or bytes per entry of
    /// Each run table has the node table's room. With less, a session whose
    /// Each table a term can fill, other than the argument table, which the test above pins, is
    /// eliminators the projections `.f` (`signatures.md`, "record declarations").
    /// Empty this TASK arena's scratch and re-take its snapshot of the shared arena: afterward
    /// end by the door's walk. What they reach then lies below the block's end: a node names only
    /// entries go through its readers).
    /// entries in scratch ids, may name what is published, resolves interned names and levels
    /// entries of each run table (`fields`, `level_args`, `args`)
    /// entries of the level and name tables; the literal table holds sixteen times as many;
    /// equal `LevelId`s — a level the shared arena already holds (as this arena sees it) keeps
    /// equal literals get equal `LitId`s — one the shared arena already holds gets its shared id.
    /// Every direct child (term handle) of node `t`, including those inside its field or
    /// Every direct child of node `t` with the number of variables `t` binds around it, in
    /// Every form that has children: how many binders each child stands under.
    /// every node that names `run` or a later run (what nothing else does: the final tables only grow).
    /// expected type. Conversion, type-directed, reads none of it; nor does any Kan rule.
    /// explicit stack, not a recursion, because the terms it meets — a data declaration's index,
    /// field and boundary terms at PREPARE time, before any stack-probed check has seen them —
    /// first `Err` it makes none.
    /// First node of the current task's segment: everything below it is closed into some
    /// Flat source makes a binder group a nest as deep as it is long, and an application a spine
    /// For the cubical fragment (as [`Terms::shape`]): rebuild node `t` with each child
    /// For the cubical fragment, with the universe's forms: a keyword and the children
    /// form a type; that type is `t`'s; the result is `B`) is decided wherever the term stands, and
    /// four tables holds as many entries as the final table of its kind has room for; past that, the
    /// fresh arena would.
    /// from its atoms into a local first.
    /// From now until the guard ends, what is added is FINAL again, and the region can still be read.
    /// from symbols, `⊤` and `∧` alone.
    /// from the term under every restriction of the context, including where the V type it is
    /// function of that item's source alone — reusing a handle at two occurrences is fine when
    /// guard. The copying is the caller's, through `get` and `add`, and comes before anything is
    /// handle made in it names nothing from then on in this arena, and every use of one here is
    /// Handles read back from two installed items can share nodes too.
    /// has drawn none yet draws its first to answer).
    /// have gaps wherever another arena drew between two of this one's extents.)
    /// holds gets its shared id.
    /// How many FINAL levels, literals, names, and entries of the three run tables this arena sees.
    /// How many FINAL nodes this arena sees: the driver everything it has written, a task its snapshot.
    /// How many FINAL nodes, field entries, level-argument entries and argument entries this arena
    /// How many nodes lie in the table that what is added NOW goes to; a hand leaves out the other hands'. For the difference of two
    /// If a reachable node names a term that is not older than itself, or a handle names nothing in
    /// If an index, or the cutoff under `t`'s binders, would pass `u32::MAX`.
    /// If the draft is another arena's, or a scratch region is open. A full arena unwinds with its limit, and takes nothing.
    /// If the node mentions a `TmId`, `LevelId`, `LitId`, `Name`, `Fields`, `Args` or `LevelArgs` this
    /// If the operating system refuses the reservation (an address-space limit below what
    /// If the reservation is refused (see [`SharedTerms::reserve`]).
    /// If the system `s`, under ONE dimension binder (index 0), is `[i=0 ↦ a₀ | i=1 ↦ a₁]` in just
    /// in print order, binders marked. `None` for the other forms.
    /// in the driver's, while its region is open.
    /// in the scratch — each is interned by one append to one table — so its start decides.)
    /// In words, if the handle names nothing here: a final handle this arena cannot see (past what
    /// index `i` standing under `under` of `t`'s own binders, `i ≥ under`, becomes
    /// indices of that type must be the ones the constructor's fields determine. A path
    /// input even when nothing under it changed; the cubical fragment's childless leaves, `𝕀 0 1 𝔽 ⊤ ⊥ *`, are shared).
    /// Interns a field list (a record telescope or a literal's fields). Every `TmId` in it must
    /// Interns a level expression (already in normal form — see [`Level`]); equal levels get
    /// Interns a level-argument list `{ℓ̄}`.
    /// Interns a literal (its bytes already canonical — the extension's encoder made them);
    /// Interns an argument list (a constructor's fields). Every `TmId` must already exist.
    /// Interns an identifier; equal strings get equal `Name`s — a name the shared arena already
    /// invitation to fabricate handles — only [`Terms`] issues them).
    /// is 0. A node that could have children and has none is rebuilt.
    /// is `uₖ`): the introduction of the formal composite type `hcom r s (Type ℓ) [φₖ ↦ z.Bₖ] A`
    /// issued or can see is below it, and every one it issues until the kind changes (a region is
    /// it brings in by `under`), or an `Err` that aborts the whole rebuild; bound variables
    /// It can be read, and what the driver adds is final again ([`ScratchRegion::seal`]).
    /// it for its depth.
    /// it is the arena [`Terms::over`] would build now (the scratch vectors keep their capacity up
    /// it, and `join` for a connective (`true`: `∧`) from its operands' results.
    /// its shared id.
    /// its table (but [`Self::literal_bytes`]); each index has four slots per entry of its table
    /// Its tables of nodes and runs are bounded as a region's are ([`Terms::scratch`]).
    /// kernel forms `V r A B e`, checks the components against it, and compares it with the
    /// level `κ` is the motives' universe (large elimination).
    /// level keeps its shared id.
    /// Level to id, for every level in `level_values` (entered when [`Terms::level`] makes it): a
    /// Level to id, for every level this task has asked for: the ones in `levels`, and the
    /// levels and literals are interned by value in the final tables as always.
    /// likewise, and a front end hands either to `pathp` as an endpoint before anything has refused
    /// limit there: `var` alone never runs on a closed term, however large. With `unshared_under`, `t` is read as standing under that
    /// Make visible every interned entry, every run, and the nodes below
    /// many binders of its own, and a node that it shares is rebuilt once per use, as [`Terms::shift`] must: an output that shares
    /// meanwhile: the shared index names it, but at an id beyond the task's snapshot, so the task
    /// mints its own scratch id (it can never be handed the driver's) instead of reading an
    /// must compute to a face that may mention them with no type in hand (R3).
    /// named when it is the one that fills (the two literal tables aside).
    /// names are pre-interned.
    /// Names for the items the terms below mention, so that they can be hashed.
    /// neither which nodes `f` is called on nor in what order. The bit set takes one bit for each id from `low` to the
    /// nesting, so it is safe on a term that nothing has yet refused for its depth (`stack.rs`).
    /// never a value: it computes on constructors, `fhcom` and `fcoe` values and is a stuck head
    /// Node `t` rebuilt with `kids` (in [`Terms::children_under`] order) as a fresh node. A cubical form goes through
    /// node whose cofibrations mention the BOUND dimensions only (no ambient dimension, no
    /// nodes to spare. Here each new node is the one argument of the next, as in such a tree: it is the nodes that fill.
    /// nodes; otherwise the next scratch id. Of the handles of that kind, every one this arena has
    /// none: `{}` is a unit type with η), each type binding the previous fields as variables
    /// not vary. Refused at a sort with an empty index telescope.
    /// nothing afterward, here or in any other task's arena.
    /// Nothing is in it: what the driver adds is final.
    /// Number of entries in the three run tables that what is added now goes to: constructors'
    /// Number of term nodes published.
    /// of `V r A B e` CARRYING ITS TYPE'S DATA — the run is `r, A, B, e, u, v` — so that every
    /// Of a hand: a count of the final nodes, and one of the run entries, that only its own writes move.
    /// of address space.
    /// of four free ones, and is written with the index `var` gives for (its index, the binders it
    /// offset for each of its `(parameter, offset)` pairs.
    /// older nodes.
    /// on a neutral, which is the only way it reaches a term. The run is `r, s, bind, t, e₁…eₙ`:
    /// On a scratch arena.
    /// On a task's arena (all it adds is scratch already), or if the region is open or sealed.
    /// On a variable, a reference, a universe or a metavariable, which have no children, and if `kids` are fewer than a node of fixed size has.
    /// on: every id denotes what it did throughout, and numbering continues.
    /// once it is closed in its turn.
    /// One child takes most of the size, so the trees are deep. A variable is bound in the tree or one
    /// One of several that write in turn, and publish what they write at once ([`Terms::hand`]). The writers lie in the first place between turns, and in the second during this hand's.
    /// one of them used. The whole message is pinned: it is all that a user whose session stops
    /// open segment above its last closed block sees the block, not the segment, which is published
    /// Open the DRIVER's scratch region: until the guard is dropped, the nodes and runs this arena
    /// opened, sealed or dropped) is at or above it. It is a place in a numbering, not a count: to count
    /// or refresh a snapshot afterward see it. A no-op on a scratch arena or a hand.
    /// other child under none. Item references and level-carrying leaves have no children.
    /// other node with children is re-added around its rebuilt children (not shared with the
    /// other sessions — two or three more fit — the heap and thread stacks), never below
    /// otherwise, never above LARGE. A session opened under `Limits::on`'s limits reserves it, and one
    /// output shares the result — so `var` is called once per (variable node, `under`), and the
    /// particular order.
    /// payload arenas and runs, then the interned tables, then nodes — the reverse of the order
    /// positions (looked through their `Bind` node, as [`Terms::shape`] does) under one; every
    /// premise of Angiuli App. B's rule (`r=0 ⊢ u : A`, `v : B`, `r=0 ⊢ e.0 u ≡ v : B`) is decided
    /// PUBLISH what the driver has settled: every interned entry and run it wrote, and the nodes
    /// raised, by the test's own count of the binders each stands under. Shifting adds a node for
    /// Re-take every length (nodes first), keeping the handles: no reference count is written
    /// Read the level behind `id`. `f` must not intern into this arena (`level`, `name`, `add` …):
    /// Read the literal behind `id`. `f` must not intern into this arena (borrowed in place as
    /// read-back can assume it before going under the binder (conversion takes it from the
    /// reader).
    /// readings with nothing opened, sealed or dropped between them, which is the number of nodes this
    /// recursion would make them: `atom` for each subterm that is neither, the first `Err` ending
    /// reduces on a neutral `t` under a face (cooltt's `Cap` carries the same).
    /// References hash by name; these terms mention no admitted item.
    /// refused in words. To keep part of it, [`ScratchRegion::seal`] the region and add copies. Names,
    /// repeat of [`Terms::level`] is answered here and skips `level_atoms` and the index probe.
    /// repeats: a shared subterm is rebuilt once per use.
    /// Reserve a session's arena, returning its one set of writers, which carry it
    /// reset, that scratch id names nothing; the task must now answer 41 with the published id, as a
    /// rule (`a : A`; `φₖ ⊢ uₖ : Bₖ[s]`, `coe s⇝r (z.Bₖ) uₖ ≡ a : A`; sides agreeing on overlaps) is
    /// scoped OUTSIDE it (as the endpoints of a path type are written) and are weakened under it.
    /// scratch one whatever this arena holds, a final one final nodes only.
    /// sees (to tell whether something was left behind in the session's tables).
    /// shared ones [`Terms::level`] found for it (right for the snapshot's life, which ends at
    /// shared-first, and leaves hashes and printing of a term unchanged by which side of the
    /// Sharing is visible to a cache's hashes (`antt_text::digest::hash_term` writes a node reached twice as
    /// so that it reduces on a neutral `t` when `r` becomes `0` (cooltt's `VProj` carries the same).
    /// stands under by [`binders_of`]).
    /// submitted: a door checks what it is then given.
    /// systems, `hcom`, `tcoe`, `vin`/`vproj`, `box`/`cap` and extension-type applications.
    /// table (a level, names, a field run, an argument run), built the same way in any arena.
    /// tables (payload arenas included) and three indexes (whole pages each, so a slight
    /// task's arena, for a shared level and for one the task mints, with and without parameters.
    /// terms are trees of constructors, where nearly every node is some constructor's argument, meets the table of arguments with
    /// Test helper: truncate the driver's argument table to where `run` starts, leaving in place
    /// than any node that comes to name the run: nothing is cut from under a run that stays.)
    /// that no vector is made per node.
    /// that type is `t`'s; the result is `A`) is decided wherever the term stands, and so that it
    /// that was given a size reserves that.
    /// that was last empty, counting from 0. `None` for a final handle, and for a scratch handle this
    /// The `antt` binary additionally refuses to start when this falls below 2²⁰ nodes.
    /// The `i`-th `(name, term)` of a field list. (A run lies wholly in the final table or wholly
    /// The `i`-th level of a level-argument list, copied out (`with_level(level_arg_id(…))`
    /// The `i`-th term of an argument list.
    /// the arena these writers belong to (so a driver cannot be paired with another's)
    /// The arena these writers write.
    /// The arena's map holds one entry per level however often it is asked, nothing is minted
    /// The atoms of the SHARED level `id`, as a task or a hand reads them. (The driver reads its value mirror.)
    /// the boundary system (both scoped under all the binders), or `None` if `t` is not an `Ext`
    /// The components `(φₖ, uₖ)` of a `Sys` node.
    /// The default arena: LARGE with no address-space limit, what fits a quarter of one
    /// THE driver arena of a session: it holds the arena's one set of writers (which
    /// The driver builds and settles (as around a load), a task reads meanwhile, the driver builds
    /// the driver has written, or past a task's snapshot), or a scratch handle that is not of this
    /// The driver's writers for a READ (`None` on a scratch arena or a hand, whose reads of shared
    /// The driver's writers, for a write or a read of its own tail.
    /// The empty run, which every arena has.
    /// the former Kan (`docs/kernel/extension-types.md` §1). Syntactic, before evaluation, like
    /// The handle of the `k`-th final node.
    /// The handle's position in the arena (for block arithmetic and diagnostics; not an
    /// The id of the `i`-th level of a level-argument list.
    /// The interned binder and field names.
    /// The interned literals.
    /// The interned universe levels.
    /// The interned values again, as values, for the writer's own reads: the holder of the
    /// the item's digest, and its dependents' cached verdicts, move when the sharing does.
    /// the layout of `hcom`'s run with a side after each tube — so that every premise of App. B's
    /// The level behind `id`, copied out.
    /// the level is borrowed in place while it runs — the driver's from its value mirror (the
    /// The levels' payload, one entry a number: a level's constant, then a parameter and an
    /// The literal behind `id`, its payload shared not copied.
    /// The literals' payload bytes.
    /// The name and the level that another arena issued next are one past this arena's end.
    /// The names' payload bytes.
    /// The next scratch id of each kind, for every arena over these tables but a hand's (`syntax/scratch.rs`).
    /// The node behind a handle.
    /// The operating system would not commit more of a table's reservation.
    /// the order and spelling that `Terms::path_boundary` writes, return `(a₀, a₁)`, still scoped
    /// The parts of an extension-type term: its binder names (outermost first), the family and
    /// the payload tables. Complete for every id below `used`, since whoever appends an entry appends here.
    /// The proposition symbols in the cofibration term `psi`, in the order written, if it is built
    /// The room for the bytes of literals: 8 GiB in `LARGE`, and more in proportion. Where address space is short, in a smaller arena or
    /// The runs of argument terms ([`Args`]): a constructor's arguments, and the operands of
    /// The runs of level arguments ([`LevelArgs`]).
    /// The runs of levels that [`Terms::level_args_once`] has written outside a region. A driver's or a hand's are final; a task's arena asks for none.
    /// The runs of record fields ([`Fields`]).
    /// The same for a field run.
    /// The same for an argument run. (What a run names was tested when the run was made, and is older
    /// The same of a shared literal: its extension and its bytes.
    /// The same of a shared name: its bytes.
    /// The scratch term `t` as a DENSE index: it was the `k`-th node added to this arena's scratch since
    /// The session's scratch ids of one kind are spent: 3 × 2³⁰, counted as they are drawn.
    /// The session's shared arena (to open tasks over it, or to hand to another session's
    /// The shared name `n` as a string: the driver's from its value mirror (a clone of the
    /// the source dictates it, not when it depends on what else was elaborated — or accept that
    /// The term nodes ([`Tm`]).
    /// the type it is checked against decides how many layers are one cube).
    /// The whole argument list.
    /// then the scratch; writes go to the scratch, under scratch ids, which no other arena over
    /// these tables but a hand's issues, now or later (`syntax/scratch.rs`). What a pool task builds in
    /// This arena's own tables: a task's, always in use; the driver's, while `region` says so.
    /// this arena. So the walk ends.
    /// This is how a caller gives memory back: build what may be dropped in a region. What is
    /// This is how a caller keeps part of what it built: it seals the region, adds copies of what it
    /// This is the one traversal behind re-scoping
    /// this way sees.
    /// to a bound, the readers their handles — no reference count is written). A worker thread of a
    /// to its parameters and then its indices by ordinary application.
    /// transformed by `f(child, binders)`, where `binders` is how many variables the node binds
    /// traversals that produce terms (re-scoping).
    /// twice. Another arena over the same snapshot gives a shared level the same id, and one it mints
    /// two-phase load checks item after item in ONE such arena (`Checking::worker`;
    /// type `[φ] → A`).
    /// typing rule.
    /// under a limit, it is sixteen bytes a literal.
    /// Under an address-space limit the arena fits a quarter of it, and one that is larger by a sixtieth does not (the loop's step is a sixty-fourth).
    /// under the binder (the caller decides whether they mention it). The printer's test for
    /// underestimate).
    /// unpublished slot. After the driver settles, a new task finds the shared id.
    /// unpublished, so a task mints 41 at a scratch id. After the driver publishes and the task is
    /// VALUE when `r ≠ s` (`docs/kernel/kan-data.md` "Coercion"; CH Fig. 4): `FCoe(r, s, bind, t)`
    /// variable of the right sort without a type at hand (conversion has the Π's domain).
    /// variable that no binder binds (`docs/kernel/sealed.md`).
    /// vary — App. C (6.18)).
    /// walk is linear in the input's GRAPH (times the distinct binder depths a shared node is met
    /// wants (children first: a final node names final things only), and lets the rest go with the
    /// was added, [`Terms::written_index`].
    /// What `shift` keeps is the same node, at the root or under one: every leaf (a literal aside,
    /// What a driver over a shared arena of capacity `cap` raises while `fill` builds in it.
    /// What a session should reserve when nobody sized it: [`Self::LARGE`] if the process has no
    /// What ends a [`ScratchRegion`]: the region dropped whole, and closed.
    /// What is charged as steps goes by these counts, so another hand's writes must not move them.
    /// What is published is what was SETTLED: a task's snapshot taken while the driver holds an
    /// What the driver adds (nodes and runs) goes into it.
    /// what the input shares has another content hash.
    /// What this arena reserved.
    /// what was added, take the difference of two [`Terms::nodes_written`]; to index a table by what
    /// what was reserved (reported when a table fills, so the message can say what to raise)
    /// Where that would, on a scratch handle, and if the draft is another arena's or this is a task's arena. So do the next two.
    /// Where the numbering of what is added NOW stands: with no scratch in use, the number of final
    /// Where their ids come from: the session's counters, or a hand's own.
    /// Whether a run or a node made now may name `t`, in an arena that sees `finals` final nodes: a
    /// Whether all its handles name something, and its run has the length that its form takes.
    /// Whether nothing has been interned in this arena's scratch.
    /// Whether the cofibration TERM `phi`, scoped under an extension type's `n` binders (indices
    /// Whether the node was made in a scratch region or a task's arena (a final node cannot name it).
    /// Whether the nodes and runs added now go to this arena's scratch: always in a task's arena;
    /// Whether the run `ls` lies within a table this arena holds, for a node that goes to the scratch
    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    /// Whether the run was made in a scratch region or a task's arena (a final node cannot name it).
    /// Whether the shared literal `id` is `l` — compared in place.
    /// Whether the shared name `n` spells `s` — compared in place, nothing built.
    /// Whether the two are one term, but for the names of variables and for what is shared.
    /// Whether this arena sees `n` entries of a final table. A hand looks at what others have published only if it must.
    /// Whether this is a task's scratch arena (not the driver's).
    /// which needs a registry) but a variable at or above the cutoff, and anything at all when `by`
    /// While the turn lives, no other hand adds to the final tables, so its holder must wait for no other hand. `None` if there are no hands, or it is this one's turn already.
    /// with `bind` a `Bind` node over a type line whose head is the sort and whose parameters do
    /// with `bᵢ` `Bind` nodes, hcom's layout — so that its rule (the carried data form a type;
    /// with no address-space limit (sized from `docs/parallelism.md` "The session arena").
    /// With the arena's resource-limit payload if the session's scratch ids are spent (an arena that
    /// writers (the driver) reads a level, literal or name it can see without decoding it from
    /// writers borrowed), a task's own from its scratch; only a task's SHARED level is decoded
    /// X ps ē` applied by ordinary application (`hits.md`, "This stage"): unlike a point
    /// youngest root's, reached or not, and no meter counts it.
    /// β-reduct's argument among the bound variable's occurrences, and as a tree such a term can
    App(TmId, TmId),
    arena_full_at(
    arena_full_at(ArenaFull::IdSpace, u64::from(u32::MAX))
    arena_full_at(ArenaFull::ScratchIds, (1 << 32) - u64::from(SCRATCH))
    Args,
    args: Arc<AppendVec<TmId>>,
    args: AtomicU32,
    args: Reader<TmId>,
    args: Tab<TmId>,
    args: Vec<TmId>,
    args: Writer<TmId>,
    backing: Backing,
    Bind(Name, TmId),
    Box(Args),
    by_this_hand: std::cell::Cell<[usize; 2]>,
    Cap(Args),
    cap: ArenaCapacity,
    CLam(Name, TmId),
    Closed,
    Coe(TmId, TmId, TmId, TmId),
    CofAnd(TmId, TmId),
    CofBot,
    CofEq(TmId, TmId),
    CofOr(TmId, TmId),
    CofSym(DefId),
    CofTop,
    CofType,
    Commit,
    Con(ConRef, Args),
    const FORMS: u64 = 35;
    crate::store::raise_loudly(crate::store::Resource::TermArena(how), 0, limit)
    DataTy(SortRef, LevelArgs),
    Def(DefId, LevelArgs),
    Driver(RefCell<Writers>),
    Elim(SortRef, LevelArgs),
    Ext(Name, TmId),
    ext: crate::native::ExtIx,
    ExtApp(Args),
    ExtBody(TmId, TmId),
    ExtLam(Name, TmId),
    FCoe(TmId, TmId, TmId, TmId),
    Fields,
    fields: Arc<AppendVec<(Name, TmId)>>,
    fields: AtomicU32,
    fields: Reader<(Name, TmId)>,
    fields: Tab<(Name, TmId)>,
    fields: Vec<(Name, TmId)>,
    fields: Writer<(Name, TmId)>,
    FixedState::default().hash_one(x)
    fn a_capacity_fits_a_quarter_of_the_limit_and_wastes_little() {
    fn a_full_run_table_is_named_with_its_own_capacity() {
    fn a_hand_counts_its_scratch_ids_by_itself() {
    fn a_hand_counts_only_what_it_wrote() {
    fn a_name_or_level_one_past_the_end_is_refused() {
    fn a_name_that_an_unwinding_left_in_the_index_keeps_one_id() {
    fn a_node_made_to_name_a_later_term(ts: &Terms) -> (TmId, TmId) {
    fn a_node_that_a_published_run_names_and_the_task_arena_does_not_hold_is_not_read() {
    fn a_repeated_level_gets_the_same_id_from_the_arenas_own_map() {
    fn a_shared_subterm_is_shifted_once_per_use() {
    fn a_term_nested_a_million_deep_is_shifted_on_a_small_stack() {
    fn a_walk_refuses_a_node_that_names_a_later_term() {
    fn adds_to_scratch(&self) -> bool {
    fn after_a_reset_a_level_is_minted_again_under_a_new_id() {
    fn args_len(&self) -> usize {
    fn args_ok(&self, a: Args, scratch: bool) -> bool {
    fn at(self, table: usize, handle: u32) -> u32 {
    fn binders_of(form: u64) -> &'static [u32] {
    fn build(ts: &Terms, form: u64, k: &[TmId]) -> TmId {
    fn children_before_parents_is_accepted() {
    fn default() -> ScratchIds {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop_scratch(&self) {
    fn each_full_table_is_the_one_named() {
    fn fields_len(&self) -> usize {
    fn fields_ok(&self, fs: Fields, scratch: bool) -> bool {
    fn final_len(&self) -> usize {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fold_cof_by_loop<T, E>(
    fn fold_cof_levels<T, E>(
    fn fold_cof_makes_a_recursions_calls_in_its_order() {
    fn forward_references_are_refused() {
    fn handle(k: usize) -> u32 {
    fn has<T: Copy>(
    fn hash(ts: &Terms, t: TmId) -> crate::hash::Digest {
    fn held(&self) -> Option<std::cell::Ref<'_, Writers>> {
    fn in_a_tree_of_constructors_the_nodes_fill_before_the_arguments() {
    fn in_draft(&self, it: &mut Draft) -> impl Fn(TmId) -> bool + use<'_> {
    fn is_well_made(
    fn level_args_len(&self) -> usize {
    fn level_args_ok(&self, ls: LevelArgs, scratch: bool) -> bool {
    fn level_ok(&self, l: LevelId) -> bool {
    fn levels_len(&self) -> usize {
    fn lit_ok(&self, l: LitId) -> bool {
    fn literal_bytes(self, limited: bool) -> usize {
    fn more_nodes_bring_no_less_room_for_literals() {
    fn name_ok(&self, x: Name) -> bool {
    fn names_are_interned() {
    fn names_len(&self) -> usize {
    fn of(s: &SharedTerms, live: bool) -> Readers {
    fn owns(&self, it: &mut Draft) -> bool {
    fn path_boundary(&self, a0: TmId, a1: TmId) -> TmId {
    fn publish_below(&mut self, tail: usize) {
    fn random_tree(
    fn refresh(&mut self) {
    fn refusal_of(
    fn reserved(self, limited: bool) -> usize {
    fn reset_forgets_the_levels_a_task_arena_remembered() {
    fn run_entry_ok(&self, t: TmId, scratch: bool, finals: u32) -> bool {
    fn sample(ts: &Terms, l: Level) -> TmId {
    fn scratch_over_the_shared_arena() {
    fn settle_publishes_closed_blocks_not_the_open_segment() {
    fn settle_then_build_on_keeps_every_id() {
    fn shared_atoms(&self, id: LevelId) -> &[u64] {
    fn shared_bytes(&self, n: Name) -> &[u8] {
    fn shared_lit(&self, id: LitId) -> (crate::native::ExtIx, &[u8]) {
    fn shared_lit_is(&self, id: LitId, l: &Lit) -> bool {
    fn shared_name(&self, n: Name) -> Arc<str> {
    fn shared_name_is(&self, n: Name, s: &str) -> bool {
    fn shifting_a_tree_gives_the_tree_with_its_free_variables_raised() {
    fn the_default_arena_follows_the_process_address_space() {
    fn tm_is_small_and_copy() {
    fn two_refusals_name_no_table() {
    fn unsettled_interned_entries_are_invisible_to_tasks() {
    fn what_shifting_keeps_is_the_same_node() {
    fn write<R>(&self, add: impl FnOnce(&mut Writers) -> R) -> R {
    fn write_in_turn<R>(&self, pen: &RefCell<Pen>, add: impl FnOnce(&mut Writers) -> R) -> R {
    fold(hash_of(&fold(hash_of(l))))
    for &(p, k) in ps {
    Hand(Arc<Mutex<Pen>>, RefCell<Pen>),
    HCom(Args),
    i.checked_add(by).unwrap_or_else(|| past_the_last(i, by))
    I0,
    I1,
    ids: Arc<ScratchIds>,
    IdSpace,
    if !r.covers(k + 1) {
    if k >= w.used() {
    if want > room {
    ILam(Name, TmId),
    impl crate::digest::RefNames for AnyNames {
    impl crate::digest::RefNames for NoRefs {
    InS(TmId),
    IType,
    ix.and_then(|ix| u32::try_from(ix).ok())
    Lam(Name, TmId),
    LamP(TmId, TmId),
    len: u32,
    len: u32,
    len: u32,
    len: u32,
    len: u32,
    let (n, ps) = l.summands();
    let fold = |h: u64| h ^ h >> 32;
    let ix = depth.checked_sub(l).and_then(|d| d.checked_sub(1));
    let mut out = crate::inline_buf::InlineBuf::new(0);
    let pairs = atoms[1..].as_chunks::<2>().0.iter();
    let summands = pairs.map(|&[a, k]| (crate::level::LevelParam(a as u32), k));
    Let(Name, TmId, TmId, TmId),
    Level::from_normal_summands(atoms[0], summands)
    level_args: Arc<AppendVec<LevelId>>,
    level_args: AtomicU32,
    level_args: Reader<LevelId>,
    level_args: Tab<LevelId>,
    level_args: Writer<LevelId>,
    level_atoms: Arc<AppendVec<u64>>,
    level_atoms: Reader<u64>,
    level_atoms: Writer<u64>,
    level_ids: IdMap<Level, LevelId>,
    level_ids: RefCell<IdMap<Level, LevelId>>,
    level_ix: Arc<AtomicIndex>,
    level_ix: IndexWriter,
    level_runs: RefCell<IdMap<Box<[LevelId]>, LevelArgs>>,
    level_values: Vec<Level>,
    LevelArgs,
    LevelAtoms,
    Levels,
    levels: Arc<AppendVec<Span32>>,
    levels: AtomicU32,
    levels: Reader<Span32>,
    levels: Tab<Level>,
    levels: Writer<Span32>,
    Lit(LitId),
    lit_bytes: Arc<AppendVec<u8>>,
    lit_bytes: Reader<u8>,
    lit_bytes: Writer<u8>,
    lit_ids: RefCell<std::collections::HashMap<Lit, LitId, LitState>>,
    lit_ix: Arc<AtomicIndex>,
    lit_ix: IndexWriter,
    lit_values: Vec<Lit>,
    LiteralBytes,
    Literals,
    lits: Arc<AppendVec<LitRef>>,
    lits: AtomicU32,
    lits: Reader<LitRef>,
    lits: Tab<Lit>,
    lits: Writer<LitRef>,
    match node {
    match node {
    match r {
    Meta(MetaId),
    name_bytes: Arc<AppendVec<u8>>,
    name_bytes: Reader<u8>,
    name_bytes: Writer<u8>,
    name_ids: RefCell<BTreeMap<Arc<str>, Name>>,
    name_ix: Arc<AtomicIndex>,
    name_ix: IndexWriter,
    name_values: Vec<Arc<str>>,
    NameBytes,
    Names,
    names: Arc<AppendVec<Span32>>,
    names: AtomicU32,
    names: Reader<Span32>,
    names: Tab<Arc<str>>,
    names: Writer<Span32>,
    node: Tm,
    Nodes,
    nodes: Arc<AppendVec<Tm>>,
    nodes: AtomicU32,
    nodes: Reader<Tm>,
    nodes: Tab<Tm>,
    nodes: Vec<Tm>,
    nodes: Writer<Tm>,
    of: Option<Arc<SharedTerms>>,
    off: u32,
    off: usize,
    Open,
    out
    out.push(n);
    OutS(TmId),
    panic!(
    panic!(
    panic!(
    panic!(
    panic!(
    panic!(
    PathCon(ConRef, LevelArgs),
    Pi(Name, TmId, TmId),
    Prf,
    PrfType(TmId),
    Proj(TmId, Name),
    pub binder: Option<Name>,
    pub bytes: Arc<[u8]>,
    pub con: u32,
    pub const LARGE: ArenaCapacity = ArenaCapacity {
    pub const NONE: Args = Args { start: 0, len: 0 };
    pub const SMALL: ArenaCapacity = ArenaCapacity {
    pub data: DataId,
    pub data: DataId,
    pub end: u32,
    pub ext: crate::native::ExtIx,
    pub fn add(&self, t: Tm) -> TmId {
    pub fn arg(&self, a: Args, i: usize) -> TmId {
    pub fn arg_vec(&self, a: Args) -> Vec<TmId> {
    pub fn args(&self, ts: &[TmId]) -> Args {
    pub fn args(self, Args { start, len }: Args) -> Args {
    pub fn as_path_boundary(&self, s: TmId) -> Option<(TmId, TmId)> {
    pub fn bdry_parts(&self, tm: TmId) -> (Vec<Name>, TmId) {
    pub fn capacity(&self) -> ArenaCapacity {
    pub fn children(&self, t: TmId) -> Vec<TmId> {
    pub fn children_under(&self, t: TmId) -> Vec<(TmId, u32)> {
    pub fn clear(&mut self) {
    pub fn contains(self, t: TmId) -> bool {
    pub fn draft(&self, to: &mut Draft, t: Tm) -> TmId {
    pub fn draft_args(&self, to: &mut Draft, ts: &[TmId]) -> Args {
    pub fn draft_fields(&self, to: &mut Draft, fs: &[(Name, TmId)]) -> Fields {
    pub fn each_child(&self, t: TmId, f: &mut impl FnMut(TmId)) {
    pub fn ext_app_parts(&self, a: Args) -> (TmId, Vec<TmId>) {
    pub fn ext_cof_closed(&self, phi: TmId, n: u32) -> bool {
    pub fn ext_parts(&self, t: TmId) -> Option<(Vec<Name>, TmId, TmId)> {
    pub fn field(&self, fs: Fields, i: usize) -> (Name, TmId) {
    pub fn fields(&self, fs: &[(Name, TmId)]) -> Fields {
    pub fn fields(self, Fields { start, len }: Fields) -> Fields {
    pub fn final_lengths(&self) -> [usize; 4] {
    pub fn fold_cof<T, E>(
    pub fn for_address_space(limit: Option<usize>) -> ArenaCapacity {
    pub fn for_each_reachable(&self, roots: &[TmId], f: impl FnMut(TmId, Tm)) {
    pub fn for_this_process() -> ArenaCapacity {
    pub fn get(&self, id: TmId) -> Tm {
    pub fn get_level(&self, id: LevelId) -> Level {
    pub fn get_lit(&self, id: LitId) -> Lit {
    pub fn index(self) -> u32 {
    pub fn is_empty(self) -> bool {
    pub fn is_empty(self) -> bool {
    pub fn is_empty(self) -> bool {
    pub fn is_empty(self) -> bool {
    pub fn is_scratch(&self) -> bool {
    pub fn is_scratch(self) -> bool {
    pub fn is_scratch(self) -> bool {
    pub fn is_scratch(self) -> bool {
    pub fn is_scratch(self) -> bool {
    pub fn len(&self) -> usize {
    pub fn len(&self) -> usize {
    pub fn len(self) -> usize {
    pub fn len(self) -> usize {
    pub fn len(self) -> usize {
    pub fn len(self) -> usize {
    pub fn level(&self, l: Level) -> LevelId {
    pub fn level_arg(&self, ls: LevelArgs, i: usize) -> Level {
    pub fn level_arg_id(&self, ls: LevelArgs, i: usize) -> LevelId {
    pub fn level_args(&self, ls: &[LevelId]) -> LevelArgs {
    pub fn level_args_once(&self, ls: &[LevelId]) -> LevelArgs {
    pub fn lit(&self, l: Lit) -> (LitId, bool) {
    pub fn map_shape(&self, t: TmId, f: &mut dyn FnMut(TmId, u32) -> TmId) -> Option<TmId> {
    pub fn name(&self, s: &str) -> Name {
    pub fn name_str(&self, n: Name) -> Arc<str> {
    pub fn new() -> Terms {
    pub fn nodes_written(&self) -> usize {
    pub fn one_turn(&self) -> Option<Turn<'_>> {
    pub fn over(shared: &Arc<SharedTerms>) -> Terms {
    pub fn papp(&self, p: TmId, r: TmId) -> TmId {
    pub fn pathp(&self, x: Name, body: TmId, a0: TmId, a1: TmId) -> TmId {
    pub fn push_children_under(&self, t: TmId, under: u32, work: &mut Vec<(TmId, u32)>) {
    pub fn rebuild(&self, t: TmId, kids: &[TmId]) -> TmId {
    pub fn rebuild_free_vars<E>(&self, t: TmId, var: &mut FreeVar<'_, E>) -> Result<TmId, E> {
    pub fn reserve(cap: ArenaCapacity) -> Result<Writers, antt_appendvec::ReserveError> {
    pub fn reserved_bytes(self) -> usize {
    pub fn scratch(&self) -> ScratchRegion<'_> {
    pub fn scratch_unless_open(&self) -> Option<ScratchRegion<'_>> {
    pub fn seal(&self) {
    pub fn settle(&self) {
    pub fn shape(&self, t: TmId) -> Option<(&'static str, Vec<Child>)> {
    pub fn shared(&self) -> &Arc<SharedTerms> {
    pub fn shift(&self, t: TmId, cutoff: u32, by: u32) -> TmId {
    pub fn symbols_alone(&self, psi: TmId) -> Option<Vec<DefId>> {
    pub fn sys_parts(&self, s: TmId) -> Vec<(TmId, TmId)> {
    pub fn tm(self, t: TmId) -> TmId {
    pub fn with_capacity(cap: ArenaCapacity) -> Result<Terms, antt_appendvec::ReserveError> {
    pub fn with_level<R>(&self, id: LevelId, f: impl FnOnce(&Level) -> R) -> R {
    pub fn with_lit<R>(&self, id: LitId, f: impl FnOnce(&Lit) -> R) -> R {
    pub fn with_nodes(nodes: usize) -> ArenaCapacity {
    pub fn write_draft(&self, it: &mut Draft) -> Written {
    pub fn written_index(&self, t: TmId) -> Option<usize> {
    pub interned: usize,
    pub nodes: usize,
    pub runs: usize,
    pub sort: u32,
    pub start: u32,
    pub tm: TmId,
    pub(crate) fn alike(&self, a: TmId, b: TmId) -> bool {
    pub(crate) fn close_block(&self, roots: &[TmId]) -> Block {
    pub(crate) fn close_region(&self) {
    pub(crate) fn cut_argument_runs_from(&self, run: Args) {
    pub(crate) fn driver(writers: Writers) -> Terms {
    pub(crate) fn for_each_reachable_mostly_from(
    pub(crate) fn hand(&mut self) -> Terms {
    pub(crate) fn lits_len(&self) -> usize {
    pub(crate) fn nth(&self, k: u32) -> TmId {
    pub(crate) fn rebuild_free_vars_each<E>(
    pub(crate) fn reset(&mut self) {
    pub(crate) fn run_entries(&self) -> usize {
    pub(crate) fn scratch_is_empty(&self) -> bool {
    pub(crate) fn shared(&self) -> &Arc<SharedTerms> {
    r.get(k)
    r.slice(at.off as usize, (at.off + at.len) as usize)
    r.unwrap_or_else(|scratch::Spent| scratch_ids_spent())
    readers: Readers,
    Rec(Fields),
    RecordTy(RecordId, LevelArgs),
    RecTy(Fields),
    region: std::cell::Cell<Region>,
    scratch: Scratch,
    scratch_ids: Arc<ScratchIds>,
    ScratchIds,
    Sealed,
    shared: Arc<SharedTerms>,
    shared: Arc<SharedTerms>,
    Spec(Args),
    start: u32,
    start: u32,
    start: u32,
    struct AnyNames;
    struct NoRefs;
    SubTy(TmId, TmId, TmId),
    Sys(Args),
    Table { table: ArenaTable, entries: u64 },
    tail_base: std::cell::Cell<u32>,
    Task,
    TCoe(Args),
    The(TmId, TmId),
    tm: &impl Fn(TmId) -> TmId,
    ts: &'a Terms,
    Type(LevelId),
    u32::try_from(place(r, table, cap)).unwrap_or_else(|_| arena_full())
    use std::hash::BuildHasher;
    use super::*;
    V(TmId, TmId, TmId, TmId),
    Var(Ix),
    VIn(Args),
    VProj(Args),
    w.get(k)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[allow(clippy::large_enum_variant)]
#[cfg(test)]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Default)]
#[derive(Default, Debug)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline]
#[inline]
#[inline]
#[inline]
#[inline]
#[must_use = "dropping the guard drops the region at once"]
#[repr(align(128))]
) -> Tm {
// (an arena is made once per session or per worker thread and never moved in bulk, and a box would
// (apart from the count of those who hold it, which is written often)
// (inlined: returning a node through memory is slow here)
// ---- data types ----
// Copyright 2026 Anthropic PBC
// put a hop on the driver's every read)
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! [`Terms::add`] accepts a node only if every handle inside it was issued earlier by the same
//! [`TmId`]. Nodes are immutable and immortal for the session; nothing is reference-counted or
//! a panic. In range it names whatever this arena holds at that index, in silence.
//! are kept only as printing hints.
//! arena, and so does a [`Draft`], so terms are finite DAGs by construction: a walk goes over them
//! Core terms — the kernel's input language (`docs/kernel/core.md`, "Raw syntax"): [`Tm`] lists the forms.
//! dropped; handle equality is a sound (if incomplete) shortcut for term equality. Variable-size
//! parts — binder names, levels, record field lists, level-argument lists — are interned in
//! session-owned [`Terms`] holds every node, and a node is named by a 4-byte `Copy` handle
//! side tables of the same arena so that [`Tm`] itself stays small and `Copy`.
//! Term variables are de Bruijn *indices* (`Ix`, counting binders outward from the use). Binder names
//! Terms live in a *safe index arena*: one
//! there is one arena per [`crate::Globals`], and a handle names no session. Out of range it is
//! without a cycle check. A handle from a *different* arena is a caller bug this cannot see:
///
///              | (x : A) → B | λx. t | t u
///              | ?m                                                           (rejected)
///              | [φ₁ ↦ t₁ | …] | coe r s (i.A) t | hcom r s A [φ ↦ i.t | …] b
///              | Ext (ī). A [φ₁ ↦ u₁ | …] | ⟨ī⟩ t | e @ r̄ | A [φ ↦ u] | in_s t | out_s t
///              | n                          (a native literal of a bound sort)
///              | V r A B e | vin r A B e u v | vproj r A B e t | box r s A [φ ↦ (x.B) u] a | cap r s A [φ ↦ x.B] t
///              | X{ℓ̄} | c t̄ | elim_X{ℓ̄, κ}
///              | {f₁ : A₁; …; fₙ : Aₙ} | record {f₁ = t₁; …} | t.f          (n ≥ 0)
///              | 𝕀 | 0 | 1 | 𝔽 | r = s | φ ∧ ψ | φ ∨ ψ | ⊤ | ⊥ | Υ c | [φ] | * | λ𝕀i. t | λ𝔽α. t | λ*:φ. t
/// "ordering").
/// ([`ArenaCapacity::with_nodes`]) sizes every table from N, so for the command line that is the
/// (`antt_appendvec`; `docs/parallelism.md` "The session arena") that every thread reads without a
/// (`docs/kernel/interface.md`). No door admits a term that contains one.
/// (e.g. while a core file's text is loaded) it reaches the driver, which reports it and stops.
/// (For a term, a level, a literal or a name the entry's number is the handle. A list's handle is
/// (level equality) stay meaningful (`docs/parallelism.md`, "interning").
/// (Payloads that are made to share the whole hash still do.)
/// (significant: fields are projected by name).
/// (So that an arena that is dropped gives back the scratch ids it drew and did not issue, as one
/// (What a task's arena mints by value, names, levels and literals, has no bound.)
/// [`Terms::final_lengths`] tells how full those four are.
/// [`Terms::one_turn`].
/// ```
/// ```text
/// `depth − 1 − l`: the index of the variable at level `l` of a context of `depth` binders, and
/// `i + by`, for a de Bruijn index, a cutoff, a depth, a count of binders or a cursor. No context
/// `level_ids`, which holds that same answer).
/// `name_bytes`) and the three indexes find an existing entry by value, lock-free. Readers see whatever
/// `node`, with each term, run of terms, run of fields and run of levels that it holds put through one of these.
/// `room` for as many. So `--arena-nodes` stops a caller that writes nodes or runs without end.
/// `table` of the shared arena, which reserved room for `entries`, has none for what was being
/// `u32` id space. `LARGE`, `SMALL` and `with_nodes` give each run table as many entries as the node table.
/// A child of a cubical-fragment node for generic traversals: the
/// a contiguous range of the arena, FINAL once closed. What the item's terms reach lies below the
/// A data declaration in [`crate::Globals`], by position in admission order.
/// A de Bruijn index: `Ix(0)` is the nearest enclosing binder.
/// A definition in [`crate::Globals`], by position in admission order. A term can only be
/// A door was given the scratch handle `r` as a root.
/// A handle to a term node in a [`Terms`] arena.
/// A handle to an interned [`Level`].
/// A handle to an interned [`Lit`] — a native extension's scalar literal.
/// A level as its payload arena holds it: `constant`, then `(parameter, offset)` pairs.
/// A metavariable of an elaborator's, which shares this term type
/// A read or a use of entry `k` of the final table of `what`, of which this arena sees `len` entries.
/// A read or a use of the scratch handle `id`, which this arena's scratch does not hold.
/// A record declaration in [`crate::Globals`], by position in admission order.
/// A run of `(field name, field type or value)` pairs in the arena: a record telescope or a
/// A run of argument terms in the arena (a constructor's fields, in declaration order).
/// A run of level arguments `{ℓ̄}` in the arena.
/// A scalar literal: the extension it belongs to and its payload — a byte string the kernel
/// A scratch table comes to hold `want` entries only if the shared table of its kind reserved
/// A shared literal: its extension and where its bytes lie.
/// A shared table answered with an index past the `u32` id space (its capacity is below that: not met).
/// A walk over terms met the node `t` naming `c`, which is not older than `t`. The doors' walks
/// added; or the scratch table of its kind holds as many ([`scratch_room`]). The limit reported beside it is the arena's NODE capacity: `--arena-nodes N`
/// admitted if the definitions that it names exist.
/// always is.)
/// An arena's own tables, numbered in scratch ids (`syntax/scratch.rs`) and dropped whole.
/// An interned identifier: a binder name (a printing hint only) or a record field name
/// and everything layered over its base, equal payloads of one extension are ONE id.
/// and name another variable.
/// and shared (`Arc`); the shared arena holds its bytes in a payload table.
/// and whose rounds were measurable on every level interned and every node re-scoped.
/// appendable through a shared reference. Nothing hands out a borrow of the
/// arena, keeps its shared id ([`Terms::level`]; a level asked for before is answered from
/// before any task runs.
/// Binder and field names that are interned when a session's arena is created, so that they exist
/// block's end, in it or in an older block (a node names only older nodes). It may hold unreachable
/// by `std`'s per-process seeded SipHash, whose resistance to adversarial keys nothing here needs
/// deep for an index, the caller's numbers are refused in every build: the difference would wrap,
/// door reports it on the declaration; outside one
/// drawn, whatever is kept.
/// driver [`Terms`], which holds them until there are hands, which take them in turn ([`Terms::hand`]).
/// either nothing more can be interned. That is a resource limit of the session, raised like the
/// entries, tested as it is drafted; so what is written names older nodes only, and it is written whole or not at all.
/// Entry `k` of a final table as a task's snapshot sees it; refused in words if it does not.
/// Entry `k` of a final table as the driver has written it; refused in words if there is none. (The
/// equality is the literal's equality and the bytes are what a content hash digests. Immutable
/// extension's single encoder guarantees it and [`crate::native`] states the law), so that byte
/// figure to raise. A caller that set [`ArenaCapacity`]'s fields itself raises the field.
/// Final nodes and runs that are laid out with no turn, and written in one ([`Terms::write_draft`]). Until then their handles are
/// hasher. Nothing may be ordered or stored by this hash: std may change it.
/// How a refusal of a caller's index, depth or level ends.
/// How a session's term arena ran out (`store::Resource::TermArena`'s payload).
/// How much a session's shared arena reserves, per table (entries, not bytes). Address space
/// How often a hand reaches for the pen before it sleeps.
/// ids and on level normal forms: hashed by the kernel's fixed hasher (`store::FixedHasher`), not
/// interior except the payload views (`with_level`, `name_str`). A scratch node may name a final
/// Interned by content like a level: within one arena
/// Interned SHARED-FIRST: a value the shared arena already holds, visibly to this
/// interned: their tables hold handles into the payload arenas (`level_atoms`, `lit_bytes`,
/// interner indexes, committed whole when the session opens (their untouched pages stay the zero
/// Interning looks in the shared tables first, so a name or level the shared arena holds keeps
/// is 2³² deep, so a sum past `u32::MAX` is a caller's mistake. It is refused in every build:
/// its shared id in every task: `Name` equality (fields project by name) and `LevelId` equality
/// likewise the level of the one at index `l`. Where the context has no such variable, or is too
/// lock behind their published lengths, and that ONE thread at a time appends to — whoever holds
/// named in a full arena's refusal ([`ArenaFull::Table`]). (No index fills: its table does first.)
/// no bytes and no steps): inside a task the store's boundary puts the task's steps in and the front
/// nodes FIRST (a node names runs, levels, literals and names published before it, so lengths
/// nothing it holds is ever renumbered); for a pool task ([`Terms::over`]), scratch tables
/// numbered from 3 × 2³⁰ up, and name something in the draft alone; another draft, or this one once it is empty, issues the same numbers. Each entry names final things of one arena and earlier
/// numbered in scratch ids (`syntax/scratch.rs`), which die with the task. Append-only, and
/// One constructor of a data declaration.
/// One counter for each of the seven kinds of id that an arena can issue in scratch.
/// One node of core syntax. In the notation of `core.md`:
/// One sort (type former) of a data declaration — declarations may be mutual families.
/// One table of a session's shared arena ([`SharedTerms`]), or the scratch table of the same kind,
/// One thread's SNAPSHOT of the shared tables: readers whose lengths were taken together,
/// one; nothing final names a scratch one ([`Terms::add`]).
/// only — memory is committed as entries are written (`antt_appendvec`), except the three
/// page) — so the large figures cost nothing resident; what they must stay under is the process's address-space limit and the
/// raise it, and so does the public [`Terms::for_each_reachable`].
/// read after the node length cover everything a visible node mentions — `docs/parallelism.md`,
/// record literal's fields, in declaration order.
/// scratch, and it may be empty (`docs/parallelism.md`, "per-definition term blocks").
/// snapshot, plus what this thread appends — for the session's driver, the shared tables' own
/// subterm and, if it is under a binder of this node, the binder's name.
/// t, u, A, B ::= x | c{ℓ̄} | let x : A = t in u | the A t | Type ℓ
/// table's own bounds test, which follows, folds into this one.)
/// task limits (`store::Resource::TermArena`; the arena knows no task, so it raises the payload with
/// that is reset does.)
/// that region) or only its own scratch over a snapshot (a pool task).
/// the [`Writers`] (the session's driver `Terms`, or the hand whose turn it is). Levels, literals and names are
/// The arena's ids and run offsets are `u32` and its tables have a reserved capacity: past
/// The arena's own maps — the level interner, the memos of its rebuilding passes — keyed on its
/// the arena's refusal and does not return: [`table_full`] when the table has no room for what
/// the binders entered, how many were entered) → its replacement, scoped there`.
/// The driver's scratch region, open ([`Terms::scratch`]). Dropping it drops the region whole.
/// The first number of a draft's handles: far above the scratch ids that a session has issued, unless it has spent two thirds of them.
/// The free-variable case of [`Terms::rebuild_free_vars`]: `(terms, the Var node, its index past
/// The hash of a literal in the arena's index, which places an entry by the low bits. Without the high ones, numbers that agree in their low bytes start at a few places.
/// The hasher of a task's maps that are keyed by a literal: std's SipHash. A text computes its payloads, so it could make many collide under the kernel's own
/// The id a scratch table issued; a table that could issue none raises the arena's refusal.
/// The index a push to `table` of the shared arena returned, as a `u32`. A refused push raises
/// The level whose payload atoms are `atoms` (written by [`level_atoms`]: a normal form).
/// The nodes written since the last block was closed, when a definition or declaration is prepared:
/// The one set of writers of a [`SharedTerms`], made with it and moved into the session's
/// The session's scratch ids of one kind are spent (`syntax/scratch.rs`): 3 × 2³⁰, counted as they are
/// The SHARED part of a session's term arena: ten fixed-capacity append-only tables
/// The term arena as ONE THREAD sees it: the session's shared tables ([`SharedTerms`]) through a
/// treats as opaque except that it is CANONICAL (one byte string per abstract value; the
/// unpublished tail (through the [`Writers`] it holds: its ids are final, `close_block` is O(1),
/// was published when they took their snapshot; nothing is ever copied or frozen for them.
/// was pushed, the commit refusal (limit 0) when the OS would not commit more of the reservation.
/// What `at` spans of a payload arena.
/// What a [`Terms`] appends to: the shared arena itself (the session's DRIVER, through the
/// Where a draft was written: its handles as final ones.
/// Where a shared level's atoms or a name's bytes lie in their payload arena.
/// where it starts and how long it is, and `k` one of the entries it spans.)
/// Whether place `k` of `node`'s run is a line or a tube, `z. t` (`enum Tm` says how each run is laid out).
/// Whether the DRIVER's scratch region is in use ([`Terms::scratch`]). (A task arena's scratch
/// wrapped, it would name another variable or place.
/// writers — ids final as issued, nothing ever renumbered; or, while its scratch region is open,
const DRAFT: u32 = 3 << 30;
const DRAFTED: &str = "a draft serves one arena, outside tasks and scratch regions, and takes well-made nodes over final things and its own earlier entries";
const FIXED_NAMES: &[&str] = &["_", "*", "0", "j", "w", "x", "y", "z"];
const INDEX_FULL: &str =
const NOTHING_DONE: &str = "Nothing was checked or installed. What the call had built \
const TRIES: usize = 500;
enum Backing {
enum Region {
fn arena_full() -> ! {
fn arena_full_at(how: ArenaFull, limit: u64) -> ! {
fn binds_at(node: Tm, k: usize) -> bool {
fn hash_of<T: std::hash::Hash + ?Sized>(x: &T) -> u64 {
fn issued(r: Result<u32, scratch::Spent>) -> u32 {
fn level_atoms(l: &Level) -> crate::inline_buf::InlineBuf<u64, 3> {
fn level_of_atoms(atoms: &[u64]) -> Level {
fn names_no_older_term(t: TmId, c: TmId) -> ! {
fn no_such_final(what: &str, k: u32, len: usize) -> ! {
fn no_such_place(depth: usize, l: usize) -> ! {
fn no_such_scratch(what: &str, id: u32) -> ! {
fn past_the_last(i: u32, by: u32) -> ! {
fn payload<T: Copy>(r: &Reader<T>, at: Span32) -> &[T] {
fn place(r: Result<usize, antt_appendvec::Full>, table: ArenaTable, cap: &ArenaCapacity) -> usize {
fn pushed(r: Result<usize, antt_appendvec::Full>, table: ArenaTable, cap: &ArenaCapacity) -> u32 {
fn scratch_ids_spent() -> ! {
fn scratch_room(want: usize, table: ArenaTable, room: usize, cap: &ArenaCapacity) {
fn scratch_root(r: TmId) -> ! {
fn seen<T: Copy>(r: &Reader<T>, k: usize, what: &str) -> T {
fn table_full(table: ArenaTable, entries: usize, cap: &ArenaCapacity) -> ! {
fn written<T: Copy>(w: &Writer<T>, k: usize, what: &str) -> T {
impl ArenaCapacity {
impl Args {
impl Block {
impl Default for ScratchIds {
impl Draft {
impl Drop for ScratchRegion<'_> {
impl Drop for Terms {
impl Drop for Turn<'_> {
impl Fields {
impl LevelArgs {
impl Readers {
impl ScratchRegion<'_> {
impl SharedTerms {
impl std::fmt::Debug for SharedTerms {
impl std::fmt::Debug for Terms {
impl Terms {
impl Terms {
impl Terms {
impl TmId {
impl Writers {
impl Writers {
impl Written {
mod scratch;
mod tests {
pub enum ArenaFull {
pub enum ArenaTable {
pub enum Tm {
pub fn ix_at(depth: usize, l: usize) -> u32 {
pub fn raised(i: u32, by: u32) -> u32 {
pub fn with_its_parts(
pub struct ArenaCapacity {
pub struct Args {
pub struct Block {
pub struct Child {
pub struct ConRef {
pub struct DataId(pub u32);
pub struct DefId(pub u32);
pub struct Draft {
pub struct Fields {
pub struct Ix(pub u32);
pub struct LevelArgs {
pub struct LevelId(u32);
pub struct Lit {
pub struct LitId(u32);
pub struct MetaId(pub u32);
pub struct Name(u32);
pub struct RecordId(pub u32);
pub struct ScratchRegion<'a> {
pub struct SharedTerms {
pub struct SortRef {
pub struct Terms {
pub struct TmId(u32);
pub struct Turn<'t>(MutexGuard<'t, Pen>, &'t RefCell<Pen>);
pub struct Writers {
pub struct Written([u32; 3]);
pub use scratch::SCRATCH;
pub(crate) fn lit_hash(l: &Lit) -> u64 {
pub(crate) type FreeVar<'a, E> = dyn FnMut(&Terms, TmId, u32, u32) -> Result<TmId, E> + 'a;
pub(crate) type LitState = std::hash::BuildHasherDefault<std::hash::DefaultHasher>;
struct LitRef {
struct Readers {
struct Scratch {
struct ScratchIds {
struct Span32 {
type IdMap<K, V> = HashMap<K, V, FixedState>;
type Pen = Option<Box<Writers>>;
use antt_appendvec::{AppendVec, AtomicIndex, IndexWriter, Reader, Writer};
use crate::level::Level;
use crate::store::FixedState;
use scratch::Tab;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::convert::Infallible;
use std::sync::atomic::AtomicU32;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
