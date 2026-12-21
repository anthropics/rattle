




























































































































































































































                                "the type of field {} of constructor `{}` reaches `{stuck}`, which has no body to compute by and is no native operation",
                                con.name
                                k + 1,
                            "field {} of constructor `{}` is not what the extension peels into, {want:?}",
                            ));
                            .filter(|it| matches!(it, ItemRef::Def(_)) == definitions)
                            .map(|it| items.name_of(it).expect("what was read is held").clone());
                            con.name
                            k + 1,
                            return refuse(&format!(
                        "the data declaration `{name}` cannot be admitted on trust: its signature has a shape no eliminator can be derived for ({why}), which the check would have rejected too"
                        (nb.ext_of(s)).and_then(|e| Some((Some(e), Field::Of(nb.name(e)?))))
                        ));
                        crate::data::in_shape(view, st, of, &limits)
                        crate::record::in_shape(view, st, &p.decl)
                        Err(in_def(&name, "scope check", limit_error(limit)))
                        item: name.clone(),
                        let all = (trace.answers())
                        literals: of(false),
                        None => exts.push(None),
                        operations: of(true),
                        return refuse(&format!(
                        Some(stuck) => {
                        Vec::from_iter(BTreeSet::from_iter(all))
                        }
                    "it leads back to the definition",
                    "native extension {name:?}: `{sort_name}` cannot carry scalar literals: {why} (a literal's sort must be a single, inhabited sort with no level parameters, parameters, indices or higher constructors, whose constructors' fields are each the sort itself, a sort that already carries literals or a proof field, as in the extension's declared shape)"
                    "native extension {name:?}: definition #{} is not an admitted definition named `{op_name}`",
                    "native extension {name:?}: sort #{}.{} is not an admitted data type named `{sort_name}`, the sort its literals inhabit",
                    "the type of argument {arity} is not a data type that carries literals"
                    "{item:?} read {:?}, which names no published item",
                    (!a.operations.is_empty() || !a.literals.is_empty()).then_some(a)
                    (_, it) => _ = own.passing.insert(x.clone(), it),
                    (FieldKind::Ext, _) => Some((None, Field::Proof)),
                    (FieldKind::Ext, Tm::DataTy(s, _)) if nb.ext_of(s).is_some() => {
                    (FieldKind::Rec { arity: 0, .. }, _) => Some((Some(ext), Field::Own)),
                    (None, None) => {}
                    (None, Some(above)) => above.2 = false,
                    (Some(it), _) => _ = closed.insert(it),
                    (Some(item), &def.mentions, def.body != DefBody::Withheld)
                    (Some(Named::Cons(all)), Named::Cons(new)) => all.extend(new),
                    ),
                    *last = level_params.iter().map(|&s| Arc::from(s)).collect();
                    .derived
                    .map_err(|no| fault(None).map_or_else(|| no.into_error(), Error::for_now))?;
                    .run_scope_task(|st| p.admit_trusted(view, st))
                    .set(p.id.0, p.admitted(view, limits, cost, false)?, mark)
                    .unwrap_or_else(|limit| {
                    // whether a proof field's type computes must not turn on which file asks
                    _ => None,
                    _ => {
                    all: std::array::from_fn(|_| Shelf::default()),
                    crate::data::as_stated::check_transcription(own, st, p.id, &p.sig)
                    def.0
                    each(&it.name, Named::Cons(vec![ConRef { data, con }]));
                    each(&it.name, Named::Type(sort));
                    Error::new(named, why).for_now()
                    ErrorKind::InvalidSignature,
                    ErrorKind::UnknownDefinition,
                    format!(
                    giving: Mutex::default(),
                    left.remove(&n);
                    let a = NativeAnswers {
                    let def = held(self.defs(), it.0);
                    let of = (p.id, &p.sig, decl);
                    let of = |definitions: bool| {
                    let own = view.with_own_data(&decl);
                    let sort = DataName::Sort(SortRef { data, sort });
                    let why = format!("bug in antt: the kernel says {kind:?}; please report it");
                    poisoned: AtomicBool::default(),
                    queue.push_back(n);
                    read.item()
                    return Err(bug);
                    Some((e, is)) if is == *want => exts.push(e),
                    Some((None, is)) if is == *want => match self.reaches_what_may_be_stuck(ty) {
                    sort.data.0, sort.sort
                    walked(view, limits, |st| {
                    walked(view, limits, |st| {
                    }
                    }
                    })
                    })
                    })?;
                    },
                    };
                    };
                 again",
                 are indices into the arena of the session that prepared it and mean nothing in this \
                 directly or through what it mentions"
                 one; submit it to the session whose `prepare_…` made it",
                 spent (by `abandon_prepared` or by the end of a load) — drop it and prepare it \
                !own.order.iter().any(|it| own.tables.owed(it)),
                !seen.includes(p.item()),
                "bind_native_literals: `{sort_name}` is already bound to extension {:?}",
                "bind_native_literals: `{sort_name}` is already the result type of a bound native operation, so it cannot be given literals"
                "bind_native_literals: extension #{} is not enabled",
                "bind_native_literals: extension {name:?} has no scalar literals"
                "bind_native_literals: extension {name:?} is already bound"
                "bind_native_op: `{op_name}` or its definition is already bound"
                "bind_native_op: extension #{} must first be enabled and bound to a sort (bind_native_literals)",
                "bind_native_op: extension {name:?} has no operation #{op}"
                "Globals::begin_checking: the prepared item `{}` has an id that was reserved, so it or an earlier item of the list could name it — admit it by a one-shot door",
                "Globals::begin_checking: the prepared item `{}` was prepared before its id was \
                "Globals::begin_checking: the prepared item `{}` was prepared by ANOTHER SESSION (another `Globals`) — a prepared item's terms \
                "Globals::end_group: the group holds a definition that owes its body; close it with `promise`"
                "its constructors' arities {declared:?} are not the shape the extension peels into, {shape:?}"
                "its result type must carry literals or be an enumeration: a data type declared alone, with no parameters, indices or path constructors, whose constructors have no fields",
                "the kernel does not bind it: its shape or its proof field is not the extension's",
                "{item:?} read {name:?} ({kind:?}), which is neither built in nor mentioned by it, \
                #[cfg(debug_assertions)]
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                (decl.trace, decl.mentions) = (reads.expect("no judgment"), p.header.mentions);
                (Named::Cons(all), Named::Cons(new)) => all.extend(new),
                (t.behind.iter()).for_each(|it| it.trusts(p.id, &p.sig));
                ));
                ));
                ));
                ),
                ),
                ),
                );
                *may = false;
                ..decl
                ..TaskCost::default()
                .all(|(row, i)| row.is_none() || self.is_prelude(DefId(i)))
                .binary_search(&(item.item(), item.header().serial))
                .collect(),
                .collect(),
                .filter(|d| d.admission.is_trusted())
                .filter(|d| d.admission.is_trusted())
                .filter(|r| r.admission.is_trusted())
                .filter_map(|d| d.sorts.first().map(|s| s.name.clone())),
                .first_unavailable_name(taken, taken_for_con)
                .is_ok(),
                .map(|clash| DataSig::name_error(clash, describe)),
                .map(|d| d.name.clone())
                .map(|d| d.name.clone()),
                .map(|o| held(self.defs(), o.def.0).name.clone())
                .map(|r| r.name.clone()),
                .map_err(|e| e.after(format!("in the declaration of `{}`: ", decl.name)))?;
                .map_err(|e| e.after(format!("in the signature of `{name}`: ")))?;
                .or_else(|| board?.describe_holder(n, bound));
                .sig
                // (the kernel is not to hold what cannot be kept here)
                _ => (Some(item), self.mentions_of(item), true),
                _ => Error::new(named, format!("the kernel refuses this ({kind})")).for_now(),
                _ => taken = Some(duplicate_error(x, "what another hand has admitted")),
                all: depth,
                Arc::clone(&last)
                behind: None,
                block,
                body: self.body,
                carried: None,
                continue;
                continue;
                continue;
                continue;
                continue;
                datas: Rows::new(),
                datas: seen.datas.max(its.datas),
                decided_by: None,
                def.mentions.iter().all(stands) && def.trace.reads.iter().all(|r| stands(&r.item()))
                DefBody::Assumed | DefBody::Withheld => Admission::Assumed,
                DefBody::Checked(_) | DefBody::Sealed | DefBody::Symbol(_) => Admission::Checked,
                defs.chain(datas).chain(records).collect()
                defs: Rows::new(),
                defs: seen.defs.max(its.defs),
                dims: 0,
                each(&decl.name, Named::Type(DataName::Record(r)));
                each(&def.name, Named::Def(d));
                ErrorKind::Internal => {
                ErrorKind::InvalidSignature,
                ErrorKind::InvalidSignature,
                ErrorKind::UnknownData,
                ErrorKind::UnknownDefinition,
                ErrorKind::UnknownDefinition,
                ext.index()
                ext.index()
                for (it, con) in decl.cons.iter().zip(0..) {
                for (it, sort) in decl.sorts.iter().zip(0..) {
                format!(
                format!(
                format!(
                format!("a constructor of `{of}`")
                format!("native extension {name:?}: `{op_name}` cannot compute natively: {why}"),
                format!("{it:?} does not exist"),
                home,
                id: self.id,
                ids: Default::default(),
                if !(last.iter().map(|it| &**it)).eq(level_params.iter().copied()) {
                if let Some(bug) = walked(view, limits, |st| {
                if seen.insert(n) {
                in_def(&self.name, "check", e.and(more))
                ItemRef::Data(_) => before.datas += 1,
                ItemRef::Def(_) => before.defs += 1,
                ItemRef::Def(it) => {
                ItemRef::Record(_) => before.records += 1,
                left.entry(read.item()).or_insert((name, read.kind));
                let (id, def) = kept.next().expect("kept");
                let (id, name) = (p.id, p.name.clone());
                let datas = datas().filter_map(|d| named(&d.sorts.first()?.name, &d.trace));
                let decl = &self.datas.get(data.0).expect("written").item;
                let decl = &self.records.get(r.0).expect("written").item;
                let decl = decl.map_err(limit_error)??;
                let decl = decl.map_err(limit_error)??;
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let decl = self.run_scope_task(|st| p.admit_trusted(view, st));
                let def = &self.defs.get(d.0).expect("written").item;
                let def = held(defs, d.0);
                let def = self
                let defs = defs().filter_map(|d| named(&d.name, &d.trace));
                let fault = |decl| {
                let fault = || {
                let items = self.items();
                let kernel = view.items.tables.behind.as_ref();
                let more = kernel.and_then(|it| it.of_its_limit(met));
                let mut decl = p
                let mut decl = p.decl;
                let mut last = self.named_last.borrow_mut();
                let named = |name: &Arc<str>, trace: &Trace| {
                let of = items.name_of(ItemRef::Data(all.first()?.data))?;
                let of = match (con.kinds[k], self.terms.get(ty)) {
                let reads = said.map_err(|no| no.or_for_now(fault))?;
                let reads = said.map_err(|no| no.or_for_now(|| fault(Some(&decl))))?;
                let records = records().filter_map(|r| named(&r.name, &r.trace));
                let said = behind(view, limits, cost, Asked::Data(p.id, &p.sig));
                let said = behind(view, limits, cost, Asked::Record(&p.decl));
                let shut = of.filter(|_| *may);
                let ty = self.terms.field(con.fields, k).1;
                let why = Error::new(
                levels: &self.level_names,
                listed_out_of_place(p, before);
                marks: Box::new(AtomicU64::new(NOBODY + 1)),
                match (shut, todo.last_mut()) {
                match of {
                mentions: &self.header.mentions,
                name: &self.name,
                named: Box::new(Shelves {
                names: None,
                natives: crate::native::NativeBindings::unbound(Default::default()),
                nb.name(other).unwrap_or("?")
                None => return Some(self.def(d).map_or_else(|| "?".into(), |x| x.name.clone())),
                None => return,
                p.header().serial > self.abandoned,
                p.header().session.id() == self.session(),
                p.names().first().copied().unwrap_or("?")
                p.names().first().copied().unwrap_or("?")
                p.names().first().copied().unwrap_or("?")
                peak_charged_bytes,
                peak_charged_bytes: limit.bytes,
                peak_store_bytes: limit.bytes,
                prelude: None,
                rank: self.unfold_rank,
                records: Rows::new(),
                records: seen.records.max(its.records),
                return Err(Error::new(
                return Err(format!(
                return Err(in_def(&name, "body", why));
                return refuse(&format!(
                Some(Named::Cons([&all[..], own].concat()))
                Some(sort) => ItemRef::Data(sort.data),
                Some(x) => todo.extend_from_slice(&x.mentions),
                Statement::Equal { ty, a, b } => vec![(ty, Some(a)), (ty, Some(b))],
                Statement::EqualTypes { a, b } => vec![(a, None), (b, None)],
                Statement::Holds { ty, tm } => vec![(ty, Some(tm))],
                steps,
                steps: limit.steps,
                store_census: Vec::new(),
                t.datas.set(decl.id.0, decl, board.mark);
                t.datas.set(decl.id.0, decl, mark);
                t.defs
                t.defs.get(id).expect("promised").give(def);
                t.defs.set(id.0, def, board.mark);
                t.names_of(item, |x, it| match (own.passing.get_mut(x), it) {
                t.records.set(decl.id.0, decl, board.mark);
                t.records.set(decl.id.0, decl, mark);
                todo.pop();
                toil: (limit.resource == crate::store::Resource::Toil).then_some(limit.limit),
                toil: Some(0),
                ty: self.ty,
                || (0..SHELVES).any(|at| some_under(&shelves.read(at))))
                || board.is_some_and(|b| b.con_declared_before(n, bound, None))
                || earlier_type_or_def(n)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }) {
                }),
                });
                };
                };
                };
                };
             (nothing else frees an id that was refused or that a panic has kept)"
             `abandon_prepared`)"
             `add_…` call that was refused with these words, this one included if it is one) — what \
             admitted; a refused one keeps its id, and so does a `prepare_…` that panicked, and an \
             again and hand it to the load it belongs to",
             and mean nothing in this one; check it with a `Worker` of the session \
             BEGUN WITH (it was left out of the list given to `begin_checking`, prepared after it, or \
             installed until it ends; call `finish_checking` first (or, if you drop the load, \
             it is alive): finish it first, with Globals::finish_checking",
             kept after its id was spent) — a load checks exactly the items handed to `begin_checking`; prepare it \
             of final terms only, because a `Judged` can outlive the scratch region, and \
             Prim.IsContr, Prim.Equiv); choose another name"
             spends the rest)"
             submit what you hold if you want it, then call `abandon_prepared` and drop the rest \
             then the handle names nothing: add the term with no region open"
             this would spend; call `finish_checking` first (it installs what was admitted and \
             whose `prepare_…` made it",
             you hold was prepared against the session as it stood, and this call would change that; \
             — a prepared item's terms are indices into the arena of the session that prepared it \
            !named.any(hidden),
            !outstanding,
            !self.load_in_flight(),
            !self.load_in_flight(),
            !self.load_in_flight(),
            !self.own.apart,
            !terms.into_iter().any(TmId::is_scratch),
            "`{name}` is the name of a built-in definition (the kernel's prelude: Prim.Fiber, \
            "`{}` has its body withheld: it comes in on trust alone (Worker::admit_trusted)",
            "a proposition symbol's bound must be built from proposition symbols, `⊤` and `∧` only",
            "a sealed constant's type must be written as `A [ψ ↦ u]` itself (not as a term that computes to one), with ψ built from proposition symbols, `⊤` and `∧` only",
            "abandon_prepared: a load of this session is being checked — its items hold the ids \
            "begin_checking: a load of this session is already being checked (finish it first)"
            "finish_checking: this Checking was begun on another session"
            "Globals::before: it has a kernel behind"
            "Globals::begin: only a `hand` of the session that made a promise takes it up"
            "Globals::give_body: a group is open"
            "Globals::judge: a term of the statement is a SCRATCH handle. A statement is \
            "Globals::keep: a body names what is hidden"
            "Globals::promise: it closes the one open group, which holds definitions alone"
            "Globals::with_natives: the enabled native extensions are fixed before any item is admitted or a kernel is put behind"
            "nothing can be installed while a load of this session is being checked (a Checking of \
            "this call needs the session alone: drop every hand, `Promise` and `Kept` first",
            "{door}: called inside an open group; call `end_group` first"
            "{door}: called on a hand from `hand_apart`"
            "{door}: called on a hand that has taken a promise up; call `done` first"
            "{door}: called while a load of this session is being checked — nothing can be \
            "{door}: called while a prepared item is outstanding (a `prepare_…` whose item was not \
            "{door}: the prepared item `{}` is this session's but NOT ONE OF THE ITEMS THIS LOAD WAS \
            "{door}: the prepared item `{}` was prepared by ANOTHER SESSION (another `Globals`) \
            && (self.defs().iter().zip(0..))
            && (some_under(&self.own.passing)
            && let Err(why) = self.trace_within_mentions(item)
            && rd.cons.iter().all(|c| c.fields.is_empty());
            && rd.is_plain()
            && rd.level_params == 0
            && rd.nparams() == 0
            && self.assumed.is_empty()
            && self.native_extensions.is_empty()
            && self.on_trust.is_empty()
            && self.prepared == self.settled
            &[crate::error::Part::Limit(met)] => {
            &[ty, body],
            &mut self.promise.as_mut().expect("owing").0.bodies,
            &mut TaskCost::default(),
            &self.own.tables,
            &self.own.tables.natives,
            &self.terms,
            ("a judgment", levels, all.collect())
            (&**name, levels, vec![(ty, DefBody::Checked(tm))])
            (&**name, levels, vec![(ty, held(tm))])
            (board.and_then(|b| b.first_declarer(n))).is_some_and(|by| bound.includes(by))
            (def.mentions.iter().copied()).chain(def.trace.reads.iter().map(|r| r.item()));
            (DefBody::Sealed, Tm::SubTy(a, _, _)) => a,
            (names.range::<str, _>(from).next()).is_some_and(|(n, _)| n.starts_with(&head))
            (p.id(), PreparedItem::Record(p))
            (p.id, PreparedItem::Data(p))
            (p.id, PreparedItem::Def(p))
            (p.id, PreparedItem::Def(p))
            (rows.iter().zip(0..)).filter_map(|(row, i)| row.map(|_| i))
            (self.load.board.expected)
            (t.mark(it)).is_some_and(|it| it.load(Ordering::Acquire) == board.mark)
            ))
            ))
            ))
            ))
            )));
            )));
            )));
            )));
            )));
            )));
            )),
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
            *cost = TaskCost {
            *cost = TaskCost {
            *left = rest;
            ..
            ..*self
            ..row.item
            ..self.finish(Trace::default())
            .and_then(|()| item.check_into(view, self.limits, board.mark, &mut cost));
            .and_then(|d| d.sorts.get(sort.sort as usize))
            .any(|o| o.def == def || (o.ext, o.op) == (ext, op))
            .chain((0..decl.fields.len()).map(|i| (ts.field(decl.fields, i).1, np + i as u32)))
            .chain([(universe, 0)]);
            .collect();
            .collect();
            .collect();
            .cons
            .copied()
            .count();
            .expect("the built-in prelude is installed by Globals::try_with_limits")
            .filter(|d| d.body.is_assumed() || owes(d))
            .find(|&c| &*decl.cons[c as usize].name == name)?;
            .get(sort.sort as usize)?
            .inspect(|_| self.forget(&mut named, item))
            .is_some_and(|s| *s.name == *sort_name);
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|d| d.name.clone())
            .map(|k| (ts.field(decl.params, k).1, k as u32))
            .map(|p| (p.item(), p.header().serial))
            .map(|p| (p.item(), p.names(), p.con_names()))
            .map_err(|e| in_def(name, "body", e))?;
            .map_or(Ok(()), Err)
            .ops()
            .sorts
            .take_while(|&&it| checked(&self.own.tables, it) && self.install(it, true).is_ok())
            // (`Globals::duplicate_held_by`), or a constructor that another hand has not published
            // (it is hidden from its own body)
            // (the rows of a promise stay for the hands that have read them)
            // an earlier item of the load in flight, which only the driver can describe
            // by the declaration's first sort, as the board (which knows no more) says it too
            [] => Arc::default(),
            _ = mark.compare_exchange(self.mark, NOBODY, order, order);
            _ => d.ty,
            _ => e,
            _ => false,
            _ => None,
            _ => None,
            _ => return,
            _ => t.claim(item)?,
            _ => {
            _ if e.is_unworded() => in_def(&self.name, "check", e),
            _ if own.apart || matches!(item, ItemRef::Def(_)) && !loaded => {
            abandoned: 0,
            abandoned: 0,
            admission: Admission::Trusted,
            admission: match self.body {
            also: PROMISED,
            also: self.board.mark,
            apart: false,
            Arc::ptr_eq(&checking.own, &self.own),
            arity += 1;
            arity,
            asked,
            assert!(
            assert!(
            assert!(
            assert!(
            assumed,
            at.expect("Globals::next_is: this handle has not reserved this id, or has used it"),
            block,
            block,
            block.start,
            block: self.block,
            board,
            bodies: (0, false),
            body,
            body,
            body: DefBody::Checked(body),
            body: self.body,
            bound,
            chosen: Cell::default(),
            chosen: Cell::default(),
            chosen[k].take()
            con,
            crate::data::derive(&self.terms, id, &sig, &limits).map_err(NotDerived::Limit)
            crate::scope::scope_ok_at(&ev, st, t, place, vars, nlevels)
            crate::scope::scope_ok_at(&ev, st, t, Place::Term, vars, decl.level_params)
            crate::scope::scope_ok_at(ev, st, body, Place::Term, closed, levels)
            data: sort.data,
            datas()
            datas,
            datas: (self.foretold.get()).unwrap_or(self.own.tables.ids[1].load(Ordering::Relaxed)),
            decided_by: t.decided_by,
            def,
            DefBody::Assumed | DefBody::Sealed | DefBody::Symbol(_) => None,
            DefBody::Assumed | DefBody::Sealed | DefBody::Withheld => None,
            DefBody::Checked(t) => Some(t),
            DefBody::Checked(t) | DefBody::Symbol(t) => Some(t),
            DefBody::Withheld => crate::store::raise_loudly(crate::store::Resource::Body, 0, 0),
            defs && self.groups.len() == 1,
            defs()
            defs,
            defs: self.own.tables.ids[0].load(Ordering::Relaxed),
            derived: derived.map(|decl| DataDecl {
            duplicate_error(n, held.as_deref().unwrap_or("an earlier declaration"))
            Entry::Occupied(old) => match (old.into_mut(), new) {
            Entry::Vacant(free) => _ = free.insert(new),
            Err(_) => crate::data::sig_roots(&sig),
            Err(Error::new(
            Err(Error::new(
            Err(found.unwrap_or_else(plain).having_read(reads))
            Err(limit_error(limit).having_read(reads))
            Err(NotDerived::Limit(refusal)) => return Err(refusal),
            Err(NotDerived::Shape(why)) => {
            Err(promise)
            ErrorKind::InvalidSeal,
            ErrorKind::InvalidSeal,
            ext,
            f(st)
            false => Asked::Def {
            fields.push(exts);
            for &n in self.mentions_of(m) {
            for (k, want) in wanted.iter().enumerate() {
            foretold: Cell::new(None),
            foretold: Cell::new(None),
            groups: Vec::new(),
            groups: Vec::new(),
            header: self.header(serial, bound, block, &roots, None),
            header: self.header(serial, bound, block, &roots, Some(ItemRef::Data(id))),
            home: 0,
            home: self.home,
            home: self.home,
            id,
            id: DefId(id),
            if !matches!(read.item(), ItemRef::Def(d) if self.is_prelude(d)) {
            if !matches!(self.terms.get(dom), Tm::DataTy(s, _) if nb.ext_of(s).is_some()) {
            if !met.insert(item) {
            if (self.kept.pop_if(|it| ItemRef::Def(DefId(it.0)) == item)).is_some() {
            if closed.contains(&item) {
            if item == ItemRef::Def(d) {
            if nb.op_of(d).is_some() || !seen.insert(d) {
            if p.header().serial != serial {
            if promised.next_if_eq(&item).is_some() {
            internal(format!(
            internal(format!(
            is_a_hand: false,
            is_a_hand: true,
            item.header().session.id() == self.load.token.id(),
            item.names().first().copied().unwrap_or("?")
            item.names().first().copied().unwrap_or("?")
            ItemRef::Data(data) => {
            ItemRef::Data(x) => &held(self.datas(), x.0).mentions,
            ItemRef::Data(x) => &held(self.datas(), x.0).trace,
            ItemRef::Data(x) => &self.datas.get(x.0)?.mark,
            ItemRef::Def(d) => &held(self.defs(), d.0).mentions,
            ItemRef::Def(d) => &held(self.defs(), d.0).trace,
            ItemRef::Def(d) => &self.defs.get(d.0)?.mark,
            ItemRef::Def(d) => {
            ItemRef::Def(d) => {
            ItemRef::Record(r) => &held(self.records(), r.0).mentions,
            ItemRef::Record(r) => &held(self.records(), r.0).trace,
            ItemRef::Record(r) => &self.records.get(r.0)?.mark,
            ItemRef::Record(r) => {
            items: Items::of_tables(own, self.sees, bound, &[]).on_board(board),
            items: self.items(),
            kept: Vec::new(),
            last: None,
            let (id, p) = prepare(self);
            let (item, view) = (p.item(), self.view().within(p.header().bound));
            let (mark, order) = (t.mark(item).expect("written"), Ordering::Relaxed);
            let _turn = self.terms.one_turn();
            let all = all.into_iter().map(|(ty, tm)| (ty, held(tm)));
            let all = match statement {
            let found = out_of_scope(view, limits, asked);
            let held = (own.named(n).and_then(|it| it.describe(items.lent())))
            let ItemRef::Def(d) = r else { continue };
            let its = p.header().bound;
            let mark = (made.tables.mark(*it)).map(|it| it.load(Ordering::Acquire));
            let mut exts = Vec::with_capacity(wanted.len());
            let mut own = self.take_own();
            let mut p = g.prepare_def(name, level_params, ty, body);
            let name = &view.items.tables.defs.get(d.0)?.item.name;
            let name = view.items.name_of(ItemRef::Def(d))?;
            let named = ErrorKind::named(&kind).unwrap_or(ErrorKind::Internal);
            let p = g.prepare_data(sig.clone());
            let p = g.prepare_definition(name, level_params, ty, body);
            let p = g.prepare_record(sig);
            let plain = || match named {
            let Some((&item, rest)) = left.split_first() else {
            let Some(name) = self.items().name_of(read.item()) else {
            let vars = Vars {
            let why = Error::new(
            let why = Error::new(ErrorKind::TypeMismatch, "it is not the promised one");
            level_names,
            level_names: row.item.level_names.clone(),
            level_names: self.level_names,
            level_params,
            level_params,
            levels,
            limits: self.limits.with_stack(stack),
            limits: self.task_limits,
            load: self,
            mark == Some(SETTLED) || mark == Some(made.mark) || promise.0.order.contains(it)
            mark(item);
            mark: tables.new_mark(),
            match p.item() {
            match self.def(d).filter(|x| x.body.term().is_some()) {
            matches!(own.named(n), Some(Named::Def(_) | Named::Type(_))) || earlier_type_or_def(n)
            mentions,
            mentions: mentions_in(&self.terms, natives, block.start, roots, own),
            mentions: self.header.mentions,
            n += 1;
            name,
            name,
            name: name.into(),
            name: self.name,
            named.shelf(&x).insert(x, it);
            Named::Cons(all) => {
            Named::Def(_) => "a definition".into(),
            Named::Def(d) => self.def(d).and(Some(d)),
            Named::Type(DataName::Record(_)) => "a record".into(),
            Named::Type(DataName::Sort(_)) => "a data type".into(),
            Named::Type(it @ DataName::Record(r)) => self.record(r).and(Some(it)),
            Named::Type(it @ DataName::Sort(s)) => self.data(s.data).and(Some(it)),
            named_last: Default::default(),
            named_last: Default::default(),
            native_answers: {
            native_extensions: t.natives.set().names(),
            native_operations: (t.natives.ops().iter())
            nodes: self.shared.len() as u32,
            nodes: u32::MAX,
            None => claimed(),
            None => duplicate_error(name, "an earlier declaration"),
            None => Ok(()),
            None,
            Ok(decl) => crate::data::decl_roots(&self.terms, decl),
            Ok(decl) => decl,
            Ok(Kept(promise, made))
            Ok(r)
            on_trust,
            op,
            order: Vec::new(),
            out.push(r);
            owing: false,
            own => own.cloned(),
            own.kept.len(),
            own.named(n).is_some()
            own.order.clear();
            own.publish(SETTLED, &[])?;
            own: Arc::clone(&self.own),
            own: Arc::new(Held::nothing(&Arc::new(Tables {
            own: Arc::new(Held::nothing(&self.own.tables)),
            own: made.mark,
            own: self.own.mark,
            p.check_into(view, self.task_limits, NOBODY, cost)?;
            p.names_free(&self.own, None, view.items)?;
            p.owing = true;
            panic!("Globals::keep: nothing is owing");
            panic!("kernel invariant violated (mentions ⊇ trace): {why}");
            passing: Names::new(),
            prepared: 0,
            prepared: 0,
            PreparedItem::Data(p) => &p.header,
            PreparedItem::Data(p) => ItemRef::Data(p.id),
            PreparedItem::Data(p) => p
            PreparedItem::Data(p) => p.sig.cons.iter().map(|c| c.name.as_str()).collect(),
            PreparedItem::Data(p) => p.sig.sorts.iter().map(|x| x.name.as_str()).collect(),
            PreparedItem::Data(p) => {
            PreparedItem::Data(p) => {
            PreparedItem::Def(_) | PreparedItem::Record(_) => Vec::new(),
            PreparedItem::Def(p) => &p.header,
            PreparedItem::Def(p) => ItemRef::Def(p.id),
            PreparedItem::Def(p) => taken(&p.name).then(|| describe(&p.name)),
            PreparedItem::Def(p) => vec![&p.name],
            PreparedItem::Def(p) => {
            PreparedItem::Def(p) => {
            PreparedItem::Record(p) => &p.header,
            PreparedItem::Record(p) => ItemRef::Record(p.decl.id),
            PreparedItem::Record(p) => taken(&p.decl.name).then(|| describe(&p.decl.name)),
            PreparedItem::Record(p) => vec![&p.decl.name],
            PreparedItem::Record(p) => {
            PreparedItem::Record(p) => {
            promise: None,
            promise: None,
            provisional: self.promise.is_some(),
            reads = st.task.what_was_read();
            reads,
            records()
            records,
            records: self.own.tables.ids[2].load(Ordering::Relaxed),
            reserved: Default::default(),
            reserved: Default::default(),
            result,
            resume_unwind(Box::new(limit))
            return Err(duplicate_error(taken, "what another hand has admitted"));
            return Err(Error::new(
            return Err(Error::new(
            return Err(in_def(&self.name, "type or body", why));
            return Err(in_def(name, "type", why));
            return Err(internal(format!(
            return Err(internal(format!(
            return Err(internal(format!(
            return Err(internal(format!(
            return Err(internal(format!(
            return Err(internal(format!(
            return Err(promise);
            return refuse(
            return refuse(
            return refuse("it has indices or a constructor with dimensions");
            return refuse("it has level parameters");
            return refuse("it has level parameters");
            return refuse("it has parameters");
            return refuse("it is assumed, and a native answer must stand in for a checked term");
            return refuse("it is one of several mutually defined sorts");
            return refuse("it takes no argument");
            return refuse("its result type is not a data type");
            return refuse("its type is not the one that the extension gives it");
            return refuse("the payload that the extension names as a witness is not canonical");
            return refuse(&format!(
            return self.foretold.set(Some(id));
            return self.show_what_stands().is_ok();
            return Vec::new();
            return;
            seen = Bound {
            sees,
            self.0.poisoned.store(true, Ordering::Relaxed);
            self.abandon_prepared();
            self.body != DefBody::Withheld || self.owing,
            self.foretold.take()
            self.groups.is_empty(),
            self.groups.is_empty(),
            self.holds_only_prelude() && self.behind().is_none(),
            self.install(item, false).and(Ok(id))
            self.is_a_hand && Arc::ptr_eq(&promise.0.tables, &self.own.tables),
            self.name
            self.names_of(*item, |x, _| all |= 1 << Shelves::of(x));
            self.own_mut().order.clear();
            self.prepared += u64::from(self.draw(kind).is_some());
            self.promise.is_none(),
            self.task_limits,
            self.trace_within_mentions(item)?;
            self.view(),
            self.view().showing(self.task_limits.stack),
            serial,
            session: self.token.clone(),
            session: self.token.clone(),
            settled: 0,
            settled: 0,
            shared: Arc::clone(self.terms.shared()),
            sig,
            Some((name, kind)) => Err(format!(
            Some(held) => duplicate_error(name, &held),
            Some(Named::Cons(own)) if let Some(Named::Cons(all)) = claimed() => {
            st.met.begin(block);
            st.task = task;
            statement,
            Statement::Equal { ty, a, b } => [ty, a, b],
            Statement::EqualTypes { a, b } => [a, a, b],
            Statement::Holds { ty, tm } => [ty, tm, tm],
            std::iter::from_fn(|| promised.next_if(|it| !t.owed(it))).for_each(mark);
            std::ops::Bound::Included(&*head),
            std::ops::Bound::Unbounded,
            t.behind.is_none(),
            t.forget(&mut named, item);
            t.names_of(item, |x, its| forget(&mut self.passing, (x, its), item));
            tables: Arc::clone(tables),
            task_limits: limits.with_no_step_limit().with_max_bytes(u64::MAX),
            terms,
            terms: &self.terms,
            terms: &self.terms,
            terms: self.terms.hand(),
            terms: Terms::over(&self.shared),
            Tm::Con(c, _) | Tm::PathCon(c, _) => ItemRef::Data(c.data),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => ItemRef::Data(s.data),
            Tm::Def(d, _) | Tm::CofSym(d) => ItemRef::Def(d),
            Tm::Lit(l) => match natives.sort_of(terms.get_lit(l).ext) {
            Tm::RecordTy(r, _) => ItemRef::Record(r),
            todo.push(match item {
            token: &self.load.token,
            token: &self.token,
            token: self.token.clone(),
            token: SessionToken::new(),
            token: SessionToken::new(),
            trace,
            trace: Trace::default(),
            true => Asked::Keep(self.id, &self.level_names, self.ty, self.body.held()),
            ty = cod;
            ty,
            ty,
            ty: self.ty,
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
            u32::try_from(self.level_names.len()).expect("level parameter count fits u32");
            u32::try_from(self.sig.level_names.len()).expect("level parameter count fits u32");
            unfold_rank: 0,
            unfold_rank: self.unfold_rank,
            unfold_rank: self.unfold_rank,
            withheld: (defs().filter(|d| d.body == DefBody::Withheld))
            |id: u32| crate::store::table::id_of(id as usize + 1).filter(|id| *id <= IDS_END);
            || self.datas().iter().flatten(),
            || self.defs().iter().flatten(),
            || self.records().iter().flatten(),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }))),
            }),
            });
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
         `prepare_…` calls made them, starting after the session's installed items (an earlier \
         definition(s), {} data declaration(s) and {} record(s) stood before it, and the list \
         earlier) — a load's list holds its prepared items once each, in the order the \
         in the order prepared",
         item was left out, or this one was listed twice or in another order, or a call before it \
         panicked and kept its id: then call `abandon_prepared` and prepare again); list the items \
         puts {}, {} and {} before it (the session's installed items and the items listed \
        !(name.is_empty() || name.contains('.'))
        !self.provisional && self.session.id() == g.session()
        "begin_checking: the {kind} `{}` is LISTED OUT OF ITS PLACE: when it was prepared {} \
        &all[owed.nth(self.own.kept.len()).unwrap_or(all.len())..]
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
        &mut self.1.1[(which & ((1 << at) - 1)).count_ones() as usize]
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.board
        &self.header().mentions
        &self.header.mentions
        &self.level_params
        &self.own.order
        &self.own.tables.natives
        &self.reads
        &self.sig
        &self.terms
        (!self.is_poisoned()).then(|| Naming(self, held, std::thread::panicking()))
        (all.into_iter()).try_for_each(|(ty, body)| in_scope(view, st, name, levels, ty, body))
        (DefBody::Checked(_) | DefBody::Assumed | DefBody::Withheld, _) => Ok(()),
        (DefBody::Sealed, _) => Err(Error::new(
        (DefBody::Sealed, Tm::SubTy(_, psi, _)) if ts.symbols_alone(psi).is_some() => Ok(()),
        (DefBody::Symbol(psi), _) => Err(Error::new(
        (DefBody::Symbol(psi), _) if ts.symbols_alone(psi).is_some() => Ok(()),
        (FixedState::default().hash_one(name) >> (u64::BITS - SHELVES.ilog2())) as usize
        (p.header.mentions).extend(rests_on.iter().map(|d| ItemRef::Def(*d)));
        (p.unfold_rank, p.home) = (promised.unfold_rank, promised.home);
        (r, st.steps(), st.held())
        (self.abandoned, self.settled) = (self.prepared, self.prepared);
        (self.datas().iter().flatten().count() + self.records().iter().flatten().count() == 0)
        (self.decided_by).is_none_or(|it| it.0 == std::any::TypeId::of::<K>())
        (self.in_small_task(for_a_walk(self.task_limits), |ev, st| {
        (self.own.tables.behind.iter()).for_each(|it| it.given(over, d));
        (self.own.tables.defs).set(id.0, p.finish(Trace::default()), NOBODY);
        (self.own.tables.prelude.as_ref())
        (self.prepared, bound, id)
        (self.terms).for_each_reachable(&crate::data::sig_roots(&sig), |_, _| {});
        (serial, bound, id): (u64, Bound, u32),
        (t.behind.as_ref()).is_some_and(|it| it.binds(over, name, op, to))
        (t.mark(item).expect("written")).store(own.mark, Ordering::Relaxed);
        )
        )
        )
        )
        )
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
        *bodies = (bodies.0.max(kept), bodies.1 || kept <= bodies.0);
        *cost = TaskCost::default();
        ..Error::saying(ErrorKind::ResourceLimit, crate::error::Part::Limit(limit))
        .at(psi)),
        .at(ty)),
        .map_err(|e| in_def(&name, "body", e))?;
        .map_err(|e| in_def(name, "type", e))?;
        .unwrap_or_else(Err)
        // (`Drop` comes here: on a poisoned lock nothing is withdrawn and nothing panics)
        // (a scratch handle is never issued twice, so one that crossed items or tasks names nothing
        // (all its names, so that whoever has found one finds the others)
        // (before binding: no catch_unwind covers these calls, so a panic here could not undo a binding)
        // (derive closes the block)
        // (each: an item, those of its mentions that are left, and whether it may yet be closed)
        // (every refusal of this door lies above this line: nothing has been written yet)
        // (no door is in use while a binding is sent)
        // (of a sealed `A [ψ ↦ u]`: the type `A` of a reference; the answer stands in for `u`)
        // (only the trace is touched after a limit, which is then raised again)
        // (so every peel within that shape is a constructor OF THIS DECLARATION applied to literals
        // (the declared universe is a level, not a term of the signature: it is wrapped as `Type ℓ`)
        // (the type of a definition that owes its body names only what stands)
        // (two bodies that are given at once could close a circle that neither walk sees)
        // (what a derivation that runs out of budget has built stays in the block, dead: about a gigabyte at the default limit)
        // `finish_checking` installs by position in this list.
        // a candidate's terms left unprepared (the driver stopped at it): closed off, so that what is published ends at a block boundary
        // an empty sort has no literal that opens all the way down, and one of it would be a new inhabitant (soundness-ledger I12)
        // an item's terms are indices into the arena of the session that prepared it: here they would name whatever this one holds there
        // and is refused in words, in every build)
        // are FOR — the two must agree, so that a binding is never to "whatever got that name"
        // Breadth first, stopping once every read is found: most reads are of items only a few
        // check_shape and derive read the faces by recursion, probing the stack of the thread this
        // everything prepared is published, so the checking tasks' snapshots see it. The driver KEEPS its writers: checking
        // from the caller's first item on
        // mentions away from `item`.
        // of its fields' sorts and the elements of its proof fields)
        // session runs on
        // session's installed items: each item's BOUND (what was before it when it was prepared,
        // step per node); what that task took is not reported, and what it read is not recorded
        // tasks publish nothing, so it may build the next item meanwhile (unpublished, invisible
        // the built-in prelude is fixed text, not the user's: the step limit and the byte budget apply
        // the caller hands over the sort it admitted; the extension names the sort its literals
        // the declaration's constructors are exactly the shape the extension's `peel` speaks in
        // the list is the items in the order they were prepared, each once, starting after the
        // the same words whether the holder is installed or an earlier item of the load
        // the scope pass runs in a task of its own (it reads other items' interfaces and counts a
        // the shape check and the derivation read the caller's own terms before any block is closed over
        // them, and the signature check reads them again: so first refuse any that names a term not older than itself
        // to them).
        // which its names and its check are judged against) is what the list puts before it.
        _ => (Place::Classifier, Place::Term),
        _ => {}
        all
        all
        all.retain(|c| self.data(c.data).is_some());
        Arc::get_mut(&mut self.own).expect(
        Arc::get_mut(&mut self.own_mut().tables).expect(
        Arc::strong_count(&self.own) != 1
        Asked::Data(..) | Asked::Record(_) | Asked::Written(_) => return None,
        Asked::Def {
        Asked::Judge(_, levels, statement) => {
        Asked::Keep(d, levels, ty, tm) => {
        Asked::Pay(d, levels, ty, tm) => {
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
        assert!(
        assert!(
        assert!(
        assert!(!self.is_poisoned(), "{POISONED}");
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        assert!(!self.own.tables.named.is_poisoned(), "{POISONED}");
        assert!(earlier, "`{name}` is said to rest on what is not there");
        assert!(open, "Globals::add_owing: call `begin_group` first");
        assert!(self.holds_only_prelude(), "Globals::before: items are in");
        assert!(which >> at & 1 == 1, "the shelf is held");
        assert!(withheld, "`{name}` is not withheld");
        before.datas,
        before.defs,
        before.records
        behind(self.view(), self.task_limits, cost, Asked::Written(part))
        block: Block,
        body: DefBody,
        body: DefBody,
        body: DefBody,
        body: Option<TmId>,
        body: TmId,
        body: TmId,
        body: TmId,
        body: TmId,
        Bound {
        bound: Bound,
        bound: TmId,
        Checking {
        CheckOutcome { verdict, cost }
        chosen[k] = Some(id);
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        cost: &mut TaskCost,
        crate::scope::scope_ok_at(&ev, st, held, of_held, closed, levels)
        crate::store::catch_resource_limit(|| crate::prelude::install(&mut g)).or(Err(NoRoom))?;
        crate::store::table::next_id(self.own.tables.ids[k].load(Ordering::Relaxed) as usize + 1);
        crate::store::table::out_of_ids(IDS_END)
        d.0 < crate::prelude::BUILT_IN
        DataId(id.unwrap_or(IDS_END))
        decl.admission = Admission::Trusted;
        decl.admission = Admission::Trusted;
        decl.home = self.home;
        decl.mentions = self.header.mentions;
        decl.mentions = self.header.mentions;
        Def {
        def: DefId,
        DefBody::Symbol(_) => (Place::Domain, Place::Cof),
        defs.chain(datas).chain(records)
        door: &str,
        drop(alone);
        drop(own); // the load is over: installing below, and abandon_prepared, ask that
        drop(turn);
        duplicate_error(name, held_by)
        else {
        Err(limit) => {
        expected.sort_unstable();
        ext: crate::native::ExtIx,
        ext: crate::native::ExtIx,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
        f: impl for<'v> FnOnce(&Ev<'_, 'v>, &mut Store<'v>) -> R,
        f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
        false
        first: &[DefId],
        first: &[DefId],
        fn ids<T>(rows: Table<'_, T>) -> impl Iterator<Item = u32> + '_ {
        for (con, wanted) in decl.cons.iter().zip(shape) {
        for (p, serial) in items.iter().zip(self.settled + 1..) {
        for (t, depth) in scoped {
        for (t, place, vars) in terms {
        for (x, it) in std::mem::take(&mut self.passing) {
        for item in &self.order {
        for item in items {
        for item in self.item_refs() {
        for item in self.order.drain(since..).rev() {
        for p in items {
        for read in &self.trace_of(item).reads {
        format!(
        format!("the name `{name}` is already taken, by {held_by}")
        g.task_limits = limits;
        Globals {
        Globals::try_with_limits(limits).unwrap_or_else(|e| panic!("cannot open a session: {e}"))
        Globals::with_limits(Limits::on(stack))
        hand
        hand.own_mut().apart = true;
        Header {
        Held {
        id
        id
        ids.try_update(order, order, after).ok()
        if !decl.is_plain() {
        if !declared.iter().copied().eq(shape.iter().map(|c| c.len())) {
        if !matches!(verdict, Ok(Ok(_))) {
        if !may || promise.0.bodies.1 || made.publish(SETTLED, &promise.0.order).is_err() {
        if !named_so {
        if !scalar.is_canonical(&scalar.witness()) {
        if !self.2 && std::thread::panicking() {
        if !self.binds(ext, None, ItemRef::Data(sort.data)) {
        if !self.binds(ext, Some(op), ItemRef::Def(def)) {
        if !self.terms.alike(a, ty) {
        if arity == 0 {
        if cfg!(debug_assertions)
        if d.body.is_assumed() {
        if d.level_params != 0 {
        if decl.level_params != 0 {
        if decl.nparams() != 0 {
        if decl.nsorts() != 1 {
        if k == 1 {
        if keep {
        if kept {
        if let Some(it) = named.find(|it| view.items.name_of(**it).is_none()) {
        if let Some(kind) = id.filter(|_| outstanding || self.load_in_flight()) {
        if let Some(other) = nb.ext_of(sort) {
        if let Some(taken) = (self.passing.keys()).find(|x| named.shelf(x).contains_key(*x)) {
        if nb
        if nb.ext_of(result).is_none() && !enumeration {
        if nb.ops().iter().any(|o| o.result == sort) {
        if nb.sort_of(ext).is_some() {
        if self.publishes_at_once() && self.own.apart {
        if Some(r) != own {
        in_scope(view, st, &self.name, nlevels, self.ty, self.body)?;
        installed
        item.names_free(&self.load.own, Some(board), view.items)?;
        ItemRef::Data(_) => "data declaration",
        ItemRef::Def(_) => "definition",
        ItemRef::Record(_) => "record",
        Items::of_tables(&self.own, self.sees(), all, self.owing())
        keeps: bool,
        kind: usize,
        let (block, home) = (self.terms.close_block(&roots), self.home);
        let (bound, id) = (Bound { datas: id, ..bound }, DataId(id));
        let (defs, datas, records) = (
        let (defs, datas, records) = (t.defs.len(), t.datas.len(), t.records.len());
        let (ids, order) = (&self.own.tables.ids[k], Ordering::Relaxed);
        let (kept, bodies) = (
        let (kept, made) = (self.owing().is_empty(), self.take_own());
        let (mut before, mut seen) = (base, Bound::default());
        let (mut cost, board) = (TaskCost::default(), &self.load.board);
        let (mut named, mut taken) = (self.naming(self.shelves_of(&[item]), false), None);
        let (mut promised, mut kept) = (promised.iter().peekable(), self.kept.drain(..));
        let (mut todo, mut met) = (vec![(None, &mentions[..], false)], BTreeSet::new());
        let (name, a) = (&promised.name, promised.ty);
        let (name, ty, levels) = (def.name.clone(), def.ty, def.level_params);
        let (own, nodes) = (self.own.mark, u32::MAX);
        let (serial, bound, id) = self.next_item(1);
        let (serial, bound, id) = self.next_item(2);
        let (Some(name), Some(scalar), Some(_)) = (nb.name(ext), nb.scalar(ext), nb.sort_of(ext))
        let (t, over) = (
        let (view, board) = (self.view(item.header().bound), &self.load.board);
        let (which, at) = (self.1.0, Shelves::of(name));
        let after =
        let all = Bound {
        let all = self.promise.as_ref().map_or(&[][..], |it| &it.0.order);
        let all = || t.named.write(t.shelves_of(&self.order[since..]), true);
        let also = self.promise.as_ref().map_or(own, |_| PROMISED);
        let asked = Asked::Judge(first, &level_params, statement);
        let asked = Asked::Judge(first, &levels, statement);
        let asked = match keeps {
        let assumed = defs()
        let at = reserved.iter().rposition(|it| *it == id);
        let base = self.items().bound();
        let block = self.terms.close_block(&[body]);
        let block = self.terms.close_block(&roots);
        let board = Board::new(&layout, self.own.tables.new_mark(), expected);
        let body = body.map_or(DefBody::Assumed, DefBody::Checked);
        let bound = crate::native::NativeSort { ext, sort, fields };
        let bound = self.header().bound;
        let bound = self.prepared_bound();
        let checked = |t: &Tables, it| {
        let Checking { own, board, .. } = checking;
        let Checking { own, board, .. } = self.load;
        let claimed = || self.tables.named(name).get(name).cloned();
        let closed = alone.1.2.as_mut().expect("it gives");
        let closed = Vars { all: 0, dims: 0 };
        let con = decl
        let datas = ids(self.datas()).map(|i| ItemRef::Data(DataId(i)));
        let decl = held(self.datas(), sort.data.0);
        let decl = self.data(sort.data)?;
        let declared: Vec<usize> = decl.cons.iter().map(|c| c.fields.len()).collect();
        let def = Def {
        let def = held(self.defs(), d.0);
        let def = p.admitted(view, self.task_limits, cost, true)?;
        let defs = (self.own.order.iter()).all(|it| matches!(it, ItemRef::Def(_)));
        let defs = ids(self.defs()).map(|i| ItemRef::Def(DefId(i)));
        let defs = Table(&made.tables.defs, &made.kept, sees, u32::MAX);
        let derived = crate::data::check_shape(&self.terms, id, &sig, &limits).and_then(|()| {
        let describe = |n: &str| {
        let door = "Globals::add_assumed_definition, add_sealed_definition or add_symbol";
        let earlier = rests_on.iter().all(|d| d.0 < self.prepared_bound().defs);
        let earlier_type_or_def = |n: &str| {
        let enumeration = rd.nsorts() == 1
        let ev = own.ev_in(st);
        let ev = view.ev_in(st);
        let from = (
        let giving = gives.then(|| self.giving.lock()).transpose().ok()?;
        let head = format!("{name}.");
        let header = self.header(serial, bound, decl.block, &roots, Some(ItemRef::Record(id)));
        let held = (which, held?, giving);
        let held: Option<_> = these.map(|at| self.all[at].0.write().ok()).collect();
        let hidden = |it: ItemRef| self.owing().contains(&it);
        let id = p.id;
        let id = RecordId(id);
        let id = self.draw(1);
        let id = self.draw(k).unwrap_or_else(|| self.ids_have_ended(k));
        let id = self.fresh(k).unwrap_or_else(|| self.ids_have_ended(k));
        let installed = (board.order().iter())
        let internal = |m: String| Error::new(ErrorKind::Internal, m);
        let internal = |m: String| Error::new(ErrorKind::Internal, m);
        let issued = self.prepared_bound();
        let Kept(mut promise, mut made) = self;
        let layout: Vec<crate::published::DeclaredNames<'_>> = items
        let level_names: Arc<[Arc<str>]> = match level_params {
        let level_params =
        let level_params: Arc<[Arc<str>]> = level_params.iter().map(|&s| Arc::from(s)).collect();
        let levels = Vec::from_iter(level_params.iter().map(|&it| Arc::from(it)));
        let levels: Vec<&str> = promised.level_names.iter().map(|l| &**l).collect();
        let limits = self.task_limits;
        let made = || Terms::with_capacity(limits.arena_capacity());
        let mark = |it: &ItemRef| t.mark(*it).expect("written").store(to, Ordering::Release);
        let may = made.order.iter().all(|it| match *it {
        let mentions = mentions_in(
        let mut all = 0;
        let mut alone = self.own.tables.naming(0, true);
        let mut arity = 0;
        let mut chosen = self.chosen.get();
        let mut chosen = self.chosen.get();
        let mut decl = crate::record::derive(&self.terms, id, sig);
        let mut decl = match self.derived {
        let mut decl = self.decl;
        let mut expected: Vec<_> = items
        let mut fields = Vec::with_capacity(shape.len());
        let mut g = Globals {
        let mut hand = self.hand();
        let mut left = std::collections::BTreeMap::new();
        let mut n = 0;
        let mut named =
        let mut named = (self.header.mentions.iter()).filter(|_| self.body == DefBody::Withheld);
        let mut named = t.naming(shelves, !promised.is_empty());
        let mut on_trust: Vec<Arc<str>> = Vec::new();
        let mut owed = (0..all.len()).filter(|&k| self.own.tables.owed(&all[k]));
        let mut own = self.take_own();
        let mut p = self.prepare_def(name, level_params, Some(ty), DefBody::Withheld);
        let mut p = self.prepare_def_at(place, name, &levels, Some(ty), body);
        let mut queue = std::collections::VecDeque::from([item]);
        let mut seen = std::collections::BTreeSet::new();
        let mut seen = std::collections::BTreeSet::new();
        let mut task = TaskState::new(self.load.token.id());
        let mut terms = crate::data::sig_terms(&self.sig);
        let mut todo = mentions_in(&self.terms, nb, u32::MAX, &[t], None);
        let mut ty = match (d.body, self.terms.get(d.ty)) {
        let name = nb.name(ext).ok_or_else(|| {
        let name = self.sig.sorts.first().map_or("?", |s| s.name.as_str());
        let name = t.natives.name(ext).expect("it is enabled");
        let named_so = (self.data(sort.data))
        let natives = &self.own.tables.natives;
        let nb = &self.own.tables.natives;
        let nb = &self.own.tables.natives;
        let nb = &self.own.tables.natives;
        let nlevels =
        let nlevels =
        let nothing = Held::nothing(&self.own.tables);
        let np = u32::try_from(decl.params.len()).expect("parameter count fits u32");
        let open = !self.groups.is_empty();
        let outstanding = self.prepared != self.settled;
        let over = self.view().showing(self.task_limits.stack);
        let own = self.own_mut();
        let own = self.own_mut();
        let own = view.with_own_data(&decl);
        let p = self.prepare_definition(name, levels, ty, body);
        let place = (0, self.items().bound(), id.0);
        let place = self.next_item(0);
        let promise = (self.promise.take()).expect("Globals::done: nothing is begun");
        let promised = held(self.defs(), id.0);
        let r = crate::store::catch_resource_limit(|| f(st)).unwrap_or_else(|limit| {
        let r = match node {
        let rd = held(self.datas(), result.data.0);
        let reads = behind(view, limits, cost, asked).map_err(stopped)?;
        let records = ids(self.records()).map(|i| ItemRef::Record(RecordId(i)));
        let refuse = |why: &str| {
        let refuse = |why: &str| {
        let refused = match self {
        let reserved = &mut self.reserved.borrow_mut()[k];
        let roots = crate::record::decl_roots(&self.terms, &decl);
        let roots = match &derived {
        let roots: Vec<TmId> = std::iter::once(ty).chain(body.held()).collect();
        let row = self.own.tables.defs.get(d.0).expect("held");
        let said = behind(
        let scalar = nb.scalar(ext).ok_or_else(|| {
        let scoped = (0..decl.params.len())
        let sees = Sees {
        let sees = Sees {
        let set_aside = if k == 1 {
        let shape = scalar.shape();
        let shelves = &self.own.tables.named;
        let shelves = t.shelves_of(&self.order) | t.shelves_of(promised);
        let since = (self.groups.pop()).expect("Globals::end_group: no group is open");
        let Some(&ItemRef::Def(id)) = self.owing().first() else {
        let Some(&op_name) = scalar.ops().get(op) else {
        let Some(d) = self.def(def).filter(|d| *d.name == *op_name) else {
        let Some(Named::Cons(mut all)) = self.own.named(name) else {
        let Some(Some(mut named)) = (since < self.order.len()).then(all) else {
        let some_under = |names: &Names| {
        let sort_name = scalar.sort();
        let stands = |it: &ItemRef| {
        let stopped = |e: Error| match e.parts() {
        let t = &own.tables;
        let t = &self.own.tables;
        let t = &self.own.tables;
        let t = &self.tables;
        let t = &self.tables;
        let t = self.tables_mut();
        let t = view.items.tables;
        let t = view.items.tables;
        let taken = |n: &str| {
        let taken_for_con = |n: &str| {
        let terms = crate::store::catch_resource_limit(made).map_err(|_| NoRoom)??;
        let terms = match statement {
        let these = (0..SHELVES).filter(|at| which >> at & 1 == 1);
        let Tm::DataTy(result, _) = self.terms.get(ty) else {
        let ts = view.terms;
        let turn = self.terms.one_turn();
        let ty = ty.unwrap_or_else(|| self.terms.add(crate::syntax::Tm::CofType));
        let universe = ts.add(crate::syntax::Tm::Type(ts.level(decl.level.clone())));
        let universe = view.terms.add(crate::syntax::Tm::Type(universe));
        let universe = view.terms.level(self.sig.level.clone());
        let verdict = (item.names_free(&self.load.own, Some(board), view.items))
        let verdict = catch_unwind(AssertUnwindSafe(|| {
        let view = self.view().within(p.header.bound);
        let view = self.view();
        let view = self.view();
        let view = self.view(item.header().bound);
        let why = "this session has no kernel, so it can check nothing: open it by `antt_elab::session::kernel::core_session`, or put a kernel behind it by `Globals::before`";
        let withheld = def.body == DefBody::Withheld && !owes(def);
        let yes = behind(view, self.task_limits, cost, asked)?;
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        level_params: &[&str],
        levels: &[&str],
        limit: Some(limit.resource),
        limits.stack.check_thread();
        limits: Limits,
        limits: Limits,
        limits: Limits,
        limits: Limits,
        mark: u64,
        match (self.own.named(name)).and_then(|it| it.describe(self.items())) {
        match item {
        match item {
        match item {
        match item {
        match item {
        match left.into_values().next() {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.own.named(name)? {
        match self.own.named(name)? {
        match self.passing.get(name) {
        matches!(item, ItemRef::Def(d) if self.defs.get(d.0).is_some_and(|row| owes(&row.item)))
        matches!(self, DefBody::Assumed)
        matches!(self.own.named(name), Some(Named::Def(_) | Named::Type(_)))
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        name: &str,
        None
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((r, steps, peak_charged_bytes)) => {
        Ok(decl)
        Ok(decl)
        Ok(Def {
        Ok(g)
        Ok(id)
        Ok(n)
        Ok(Promise(own))
        Ok(self.finish(reads.expect("no judgment")))
        Ok(std::mem::take(&mut made.order))
        Ok(yes.ok().map(|reads| Judged {
        on_trust.extend(
        on_trust.extend(
        on_trust.extend(
        op: usize,
        Option<MutexGuard<'t, Closed>>,
        own.kept.push((id.0, def));
        own.order.push(item);
        own.order.push(ItemRef::Def(id));
        own.publish(PROMISED, &[])?;
        own: Option<ItemRef>,
        p
        p.header.mentions.dedup();
        p.header.mentions.sort_unstable();
        p.names().first().copied().unwrap_or("?"),
        panic!("no item is held under id #{id}: its item was refused, abandoned or withdrawn")
        part: &[u8],
        prepare: impl FnOnce(&mut Globals) -> (Id, PreparedItem),
        PreparedData {
        PreparedDef {
        PreparedRecord { header, decl }
        promise.0.order.clear();
        promised.for_each(mark);
        reads: reads.collect(),
        refused.map_or(Ok(()), Err)
        reserved.remove(
        rests_on: &[DefId],
        return Err(Error::new(ErrorKind::NotYetSupported, why));
        roots: &[TmId],
        row.give(def);
        run_task_in(limits, self.new_task(), cost, |st| f(&view.ev_in(st), st))
        said.map(|it| it.is_ok())
        Said::Differ => Ok(Err(reads)),
        Said::Limit(limit) => Err(limit_error(limit).having_read(reads)),
        Said::No(kind) => {
        Said::Yes => Ok(Ok(reads)),
        Sees { own, also, nodes }
        self
        self
        self
        self
        self,
        self,
        self.0
        self.abandon_prepared();
        self.add_assumed_definition_with_cost(&mut TaskCost::default(), name, level_params, ty)
        self.add_data_with_cost(&mut TaskCost::default(), sig)
        self.add_definition_with_cost(&mut TaskCost::default(), name, level_params, ty, body)
        self.add_record_with_cost(&mut TaskCost::default(), sig)
        self.add_without_a_body(cost, name, &[], None, DefBody::Symbol(bound))
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Assumed)
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Sealed)
        self.add_without_a_body(cost, name, level_params, Some(ty), DefBody::Withheld)
        self.all[at].0.read().expect(POISONED)
        self.block
        self.chosen.set(chosen);
        self.chosen.set(chosen);
        self.close_a_leaked_region();
        self.close_a_leaked_region();
        self.close_a_leaked_region();
        self.close_a_leaked_region();
        self.close_a_leaked_region();
        self.close_a_leaked_region();
        self.datas().get(d.0 as usize)
        self.debug_check_mentions(item);
        self.debug_check_mentions(ItemRef::Def(id));
        self.decl.id
        self.defs().get(d.0 as usize)
        self.derived.is_ok()
        self.discard_open_terms();
        self.foretold.set(id);
        self.groups.clear();
        self.groups.is_empty() && self.promise.is_none()
        self.groups.push(self.own.order.len());
        self.id
        self.id
        self.in_task_with_cost(&mut TaskCost::default(), f)
        self.install(ItemRef::Def(id), false).expect("a new name");
        self.is_clean_under::<Globals>()
        self.judge_with(&mut TaskCost::default(), &[], level_params, statement)
        self.last = None;
        self.last = Some(item.header().bound);
        self.marks.fetch_add(1, Ordering::Relaxed)
        self.named.read(Shelves::of(name))
        self.named.write(shelves, gives).expect(POISONED)
        self.names_of(item, |x, its| forget(named.shelf(x), (x, its), item));
        self.names_of(item, |x, new| match named.shelf(x).entry(x.clone()) {
        self.one_shot(cost, "Globals::add_data", 1, |g| {
        self.one_shot(cost, "Globals::add_definition", 0, |g| {
        self.one_shot(cost, "Globals::add_record", 2, |g| {
        self.one_shot(cost, door, 0, |g| {
        self.own.named(name).is_some()
        self.own.tables.behind.as_ref()?.seconded()
        self.own.tables.datas.reach(issued.datas);
        self.own.tables.defs.reach(issued.defs);
        self.own.tables.natives.set()
        self.own.tables.records.reach(issued.records);
        self.own_mut().withdraw_from(since);
        self.poisoned.load(Ordering::Relaxed)
        self.prepare_def(name, &[], None, DefBody::Symbol(bound))
        self.prepare_def(name, level_params, Some(ty), DefBody::Assumed)
        self.prepare_def(name, level_params, Some(ty), DefBody::Checked(body))
        self.prepare_def(name, level_params, Some(ty), DefBody::Sealed)
        self.prepare_def_at(place, name, level_params, ty, body)
        self.prepared += 1;
        self.promise = Some(promise);
        self.records().get(r.0 as usize)
        self.refuse_apart("Globals::add_owing");
        self.refuse_apart("Globals::give_body");
        self.refuse_apart("Globals::promise");
        self.refuse_apart(door);
        self.refuse_foreign("Worker::admit_trusted", &item);
        self.refuse_foreign("Worker::check", &item);
        self.refuse_in_a_group("Globals::begin");
        self.refuse_in_a_group("Globals::bind_native_literals");
        self.refuse_in_a_group("Globals::bind_native_op");
        self.refuse_in_a_group("Globals::done");
        self.refuse_under_a_promise("Globals::add_owing");
        self.refuse_under_a_promise("Globals::begin");
        self.refuse_under_a_promise("Globals::begin_checking");
        self.refuse_under_a_promise("Globals::give_body");
        self.refuse_under_a_promise("Globals::prepare_data");
        self.refuse_under_a_promise("Globals::prepare_record");
        self.refuse_under_a_promise("Globals::promise");
        self.refuse_while_prepared("Globals::begin", None);
        self.refuse_while_prepared("Globals::begin_group", None);
        self.refuse_while_prepared("Globals::bind_native_literals", None);
        self.refuse_while_prepared("Globals::bind_native_op", None);
        self.refuse_while_prepared("Globals::done", None);
        self.refuse_while_prepared("Globals::end_group", None);
        self.refuse_while_prepared("Globals::give_body", None);
        self.refuse_while_prepared("Globals::hand", None);
        self.refuse_while_prepared("Globals::keep", None);
        self.refuse_while_prepared("Globals::promise", None);
        self.refuse_while_prepared(door, Some(kind));
        self.reserved.borrow_mut()[k].push(id);
        self.settled += 1;
        self.show_what_stands()?;
        self.statement
        self.tables_mut().carried = Some(it);
        self.tables_mut().names = Some(write);
        self.tables_mut().natives = crate::native::NativeBindings::unbound(natives);
        self.tables_mut().natives.bind(bound);
        self.tables_mut().natives.bind_op(crate::native::NativeOp {
        self.tables_mut().prelude = Some(p);
        self.tables_mut();
        self.task_limits
        self.task_limits = limits;
        self.task_over(limits, &mut TaskCost::default(), f)
        self.task_over(self.task_limits, cost, f)
        self.terms.close_block(&[]);
        self.terms.close_region();
        self.terms.reset();
        self.terms.reset();
        self.terms.settle();
        self.terms.settle();
        self.terms.settle();
        self.token.id()
        self.trust_report().on_trust.len()
        self.unfold_rank
        self.unfold_rank = rank;
        self.view().showing(self.limits().stack)
        self.withdraw_from(0);
        serial: u64,
        set_aside.or_else(|| self.fresh(k))
        sig: &DataSig,
        sig: &RecordSig,
        Some(&**self.own.tables.behind.as_ref()?)
        Some(ConRef {
        Some(it) if *it == its => _ = names.remove(name),
        Some(match item {
        Some(match self {
        Some(Named::Cons(all)) => all.retain(|c| ItemRef::Data(c.data) != item),
        Some(self.view(self.last?).showing(self.limits.stack))
        sort: crate::syntax::SortRef,
        st.met.begin(Block { start: 0, end: 0 });
        st.met.begin(decl.block);
        st.met.begin(decl.block);
        st.met.begin(self.block);
        st.task = task;
        st.task = TaskState::new(view.token.id());
        st.task.keep_no_trace();
        statement: Statement,
        statement: Statement,
        statement: Statement,
        std::mem::replace(&mut self.home, prefix as u32) as usize
        std::mem::replace(self.own_mut(), nothing)
        Store::run(for_a_walk(self.limits), |st| {
        t.behind = Some(Arc::new(kernel));
        t.decided_by = Some((std::any::TypeId::of::<K>(), std::any::type_name::<K>()));
        Table(&self.own.tables.datas, &[], self.sees(), u32::MAX)
        Table(&self.own.tables.defs, &self.own.kept, self.sees(), u32::MAX)
        Table(&self.own.tables.records, &[], self.sees(), u32::MAX)
        taken
        task.keep_no_trace();
        TaskState::new(self.session())
        terms.push((universe, Place::Term, Vars { all: 0, dims: 0 }));
        TrustReport {
        ty: Option<TmId>,
        ty: Option<TmId>,
        ty: Option<TmId>,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        u64,
        use antt_appendvec::ReserveError::NoRoom;
        use crate::syntax::Tm;
        use crate::{data::FieldKind, native::Field, syntax::Tm};
        Vec<RwLockWriteGuard<'t, Names>>,
        verdict.unwrap_or_else(|panic| resume_unwind(panic))
        View {
        View {
        view: View<'_>,
        view: View<'_>,
        walk(st)
        was.datas,
        was.defs,
        was.records,
        while let Some((of, left, may)) = todo.last_mut() {
        while let Some(m) = queue.pop_front().filter(|_| !left.is_empty()) {
        while let Some(r) = todo.pop() {
        while let Tm::Pi(_, dom, cod) = self.terms.get(ty) {
        Worker {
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
        } => (name, levels, vec![(ty, body)]),
        } else if self.publishes_at_once() {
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
        }))
        }))
        }));
        });
        });
        });
        });
        });
        })?;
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
    #[cold]
    #[cold]
    #[cold]
    &'t Shelves,
    (
    )
    ) -> DefId {
    ) -> Header {
    ) -> PreparedDef {
    ) -> PreparedDef {
    ) -> PreparedDef {
    ) -> PreparedDef {
    ) -> PreparedDef {
    ) -> PreparedDef {
    ) -> Result<(), Error> {
    ) -> Result<(), Error> {
    ) -> Result<(), Error> {
    ) -> Result<bool, Error> {
    ) -> Result<DataId, Error> {
    ) -> Result<Def, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<DefId, Error> {
    ) -> Result<Id, Error> {
    ) -> Result<Option<Judged>, Error> {
    ) -> Result<Option<Judged>, Error> {
    ) -> Result<R, Error> {
    ) -> Result<R, Error> {
    ) -> Result<R, Error> {
    ) -> Result<R, Error> {
    ) -> Result<R, ResourceLimitExceeded> {
    ) -> Result<RecordId, Error> {
    ) -> Result<Result<Trace, Trace>, Error> {
    ),
    *cost = answer.cost;
    // (a copy: under mimalloc `shrink_to_fit` may keep the block, and the list lives as long as the item)
    // ---- installation: a checked item enters the session's tables and name maps, and its
    // block is PUBLISHED in the arena (it is final: docs/parallelism.md "the session arena") ----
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
    ///   or the session has no kernel.
    ///   them equal. That is no judgment: the kernel does not say that they are unequal.
    /// "a definition", "a data type", "a record", "a constructor of `X`" (`X` the declaration's
    /// # Handles
    /// # Handles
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
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// # Panics
    /// ([`Admission::Assumed`]). An admission on trust does not check the type either
    /// ([`Admission::Trusted`]).
    /// ([`Admission::Trusted`]). Either way the definition is a rigid head wherever it is met, and
    /// ([`crate::native::ScalarLiterals::shape`]), and the extension's witness a literal that opens
    /// ([`crate::native`]) — what
    /// ([`Globals::abandon_prepared`]): an item with a serial up to this is dead, whatever its id
    /// ([`Globals::add_assumed_definition`]), items installed without a check
    /// ([`Globals::bind_native_op`]), in binding order.
    /// ([`Globals::prepare_withheld_definition`]), and [`Globals::give_body`] makes it `Checked`, once; or it OWES its body ([`Globals::add_owing`]). No rule sees this
    /// ([`Globals::trace_within_mentions`]).
    /// ([`Globals::try_with_limits`] reports those instead).
    /// ([`StackBudget::at_thread_entry`], taken by the thread itself; [`StackBudget::UNLIMITED`] for no probe).
    /// ([`Worker::admit_trusted`]), and the native extensions enabled ([`Globals::with_natives`]).
    /// ([`Worker::admit_trusted`]).
    /// (`antt_text::print::Printer::writing_names`). The kernel takes any string for a name;
    /// (`crate::trust::Admission`).
    /// (`crate::trust`; each item's own [`Admission`] says which). Zero unless a driver holding a
    /// (`docs/kernel/lowering-contract.md`). Nothing is published on error, and the arena nodes
    /// (`docs/kernel/sealed.md`).
    /// (`docs/kernel/sealed.md`, "A sealed native operation"). `def` must have a body or be sealed,
    /// (`docs/parallelism.md`, stage two). `Err` names one read that is none of these.
    /// (`finish_checking` installs by position in this list, and an item's names and check are
    /// (`Globals::add_sealed_definition`). Its type is `A [ψ ↦ u]` with `ψ` a conjunction of
    /// (`InvalidSignature`, saying which rule).
    /// (`std::mem::forget`, which is safe Rust). It is dropped here, as the guard's own end would have
    /// (`trace::ReadKind::Answer`): definitions, then data declarations (by their first sort), then
    /// (every checking task reads the shared arena through a snapshot taken after this), and
    /// (Only where the ids of a kind have ended does a call take none: then no later item gets one either.)
    /// (What is written often lies in boxes, off the cache lines that every task reads.)
    /// - `Err(_)`: a term is ill scoped or ill typed, the check ran past one of the session's limits,
    /// - `Ok(None)`, of an equality only: both sides are well typed, and conversion does not find
    /// - `Ok(Some(_))`: it holds.
    /// [`Behind::binds`]
    /// [`Behind::seconded`] of the kernel behind.
    /// [`crate::native::ScalarLiterals::ops`]) to the admitted definition `def`, which must bear
    /// [`Globals::abandon_prepared`], the one-shot doors and the doors that bind a native extension
    /// [`Globals::add_assumed_definition_with_cost`], [`Globals::add_sealed_definition`] and
    /// [`Globals::add_assumed_definition`], reporting what the type's check took into `cost`.
    /// [`Globals::add_data`], reporting what the check's task took into `cost`.
    /// [`Globals::add_definition`], or with no body [`Globals::add_assumed_definition`], in the place of the first definition that owes its body. `ty` must be the promised type as it was
    /// [`Globals::add_definition`], reporting what the check's task took into `cost` (zero if
    /// [`Globals::add_definition`]. Every door that takes a prepared definition takes it. An admission
    /// [`Globals::add_definition`]. Every door that takes a prepared definition takes it. An admission
    /// [`Globals::add_record`], reporting what the check's task took into `cost`.
    /// [`Globals::add_symbol`].
    /// [`Globals::before`]
    /// [`Globals::bind_native_literals`] does. No preparation reads an operation's binding, but a
    /// [`Globals::carrying`]
    /// [`Globals::datas`] and [`Globals::records`] a row is `None` if its id went to an item that was
    /// [`Globals::duplicate`] for a name held by something only the caller can describe — an
    /// [`Globals::finish_checking`] installs the items up to the first not admitted, and only what
    /// [`Globals::hand_apart`]: then all names stay in `passing`
    /// [`Globals::in_task`] under `limits` instead of the session's.
    /// [`Globals::in_task`], reporting what the task took into `cost`, on either outcome.
    /// [`Globals::judge`], reporting what the task took into `cost`, on either outcome. Where conversion meets two different
    /// [`Globals::next_is`], of a definition and of a record
    /// [`Globals::on`]'s, is [`Limits::on`]'s).
    /// [`Globals::prepare_definition`] for a definition with or WITHOUT a body (the block then
    /// [`Globals::set_home`]
    /// [`Globals::trace_within_mentions`] for every published item.
    /// [`Globals::trust_report`] lists it under `assumed`, as it lists what
    /// [`Globals::writing_names`]
    /// [`Limits::on`]'s limits: `stack` is the budget of the thread that the session is used on.
    /// [`PreparedData`]).
    /// [`TrustedAdmission`] loaded something. (The kernel's own count; `antt check`'s printed totals
    /// [`TrustReport::is_clean_under`] no kernel at all: true only of a session that holds nothing but what is built in.
    /// `--allow-native-ext` selected, or the empty set it starts with. The set is part of
    /// ```
    /// ```
    /// ```
    /// ```
    /// ```text
    /// ```text
    /// ```text
    /// ```text
    /// `a ≡ b : ty`, and both are of the type `ty`.
    /// `a ≡ b`, and both are types or pretypes.
    /// `add_assumed_definition` installs; one admitted on trust is under `on_trust` too.
    /// `body` and all they reach lie below its end, in it or in an older block (`syntax::Block`).
    /// `bound` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `bound` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `def` applied to literals unfolds to the extension's answer, and to its checked body on
    /// `DefId(i)` is row `i`. In this table and the next two a row whose id went to an
    /// `docs/kernel/signatures.md`) and, only if it says yes, publish the declaration atomically — sorts,
    /// `InvalidSeal` unless `bound` is so written. It has no level parameters, no proof and no
    /// `InvalidSeal` unless `ty` is so written. Nothing unfolds the constant. A reference `name {ℓ̄}` is
    /// `item`'s row is written, by a load or by a door of this hand.
    /// `name {ᾱ} : ty` with its body withheld ([`DefBody::Withheld`]). Only [`Worker::admit_trusted`] admits it. `rests_on`: the definitions with no
    /// `name` is not in scope in `ty` or `body` — there is no `DefId` for it yet — so recursion is
    /// `prepare_…` calls made them, each once, starting after the session's installed items
    /// `prepared` as of the last time every outstanding id was spent
    /// `tm : ty`, and `ty` is a type or a pretype.
    /// `ty` and `body` must be handles that THIS session's arena issued. A handle names no session.
    /// `ty` and `body` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `ty` must be this session's own ([`Globals::add_definition`], "Handles").
    /// `Υ` and its name. What it holds is its BOUND, a conjunction of symbols declared before it:
    /// A [`Worker`] for this load on the CURRENT thread, whose stack budget is `stack`
    /// A bit for each shelf on which a name of `items` lies.
    /// a body against a type, by name: definitions admitted by their type alone
    /// A body that is NOT HERE YET. Either the definition came in on trust by its type alone
    /// A call that takes `&mut self` holds the session exclusively, so no guard of the arena's scratch
    /// A fresh task context for one check against this table (`trace.rs`), with its own trace.
    /// a front end whose language cannot spell every string bare says here how it spells the rest,
    /// a half-declared sort). That what is installed says what `sig` says is trusted of `data::derive`.
    /// A hand whose items never settle: it alone sees them and knows their names. If another hand takes such a name later, this one goes on finding its own item.
    /// A name a CONSTRUCTOR may not take: a definition's, a sort's or a record's. (Another
    /// A name a definition, sort or record may not take: one anything published bears — a
    /// A native extension is bound for good, so not to what may yet be withdrawn, or never settles.
    /// A new id of the kind `k` (0 definition, 1 data, 2 record) for an item to come ([`Globals::next_is`]). No other item gets it, whatever comes of it.
    /// A one-shot door: refused while anything is outstanding; then the item is prepared (`prepare`, which takes an id of
    /// A second hand on this session, for another thread: it sees what is published, and has every door. What wants the session alone (binding a native
    /// A share of the preparing session's token: the item's terms are indices into THAT session's
    /// A share of the session's token, so that its id stays this session's alone while the
    /// A table holding only the built-in prelude (`prelude.rs`: `Fiber`, `IsContr`, `Equiv`),
    /// A task for the scope pass of an item that is taken on trust ([`for_a_walk`]). It records no
    /// A verdict cache is keyed on this.
    /// a zero-field record is a unit type with η), each field an ambient type over the parameters and the earlier fields (so never recursive) —
    /// address is not reissued while one of them lives.
    /// Admit one prepared item WITHOUT CHECKING IT and publish it into the board, where later
    /// Admits a SEALED constant ([`DefBody::Sealed`]; `docs/kernel/sealed.md`).
    /// admits by it a declaration whose signature checked but whose body has holes, so that
    /// Admitted (and published into the board), or why not. `Ok` speaks of this item given the
    /// admitted.
    /// admitted.
    /// After a second gift, or if `d` rests on an id that was spent, the session admits nothing more.
    /// again, and its end would install them all the same): finish it first.
    /// against spine; η at its type applies as to any neutral).
    /// All of `item`'s names, or none if another hand has come first.
    /// all the way down to constructors. Called by whoever admitted the extension's module (the
    /// an empty trace, [`Admission::Trusted`] — and no
    /// an enumeration (one plain sort without parameters or level parameters whose constructors have
    /// an enumeration's constructors stand in the order in which the extension counts them.
    /// An id of the kind `k` that nobody has had ([`Tables::ids`]).
    /// an item already in hand) — and cannot, for any arena whose ids fit `u32`, which is all of them.
    /// an item installed on trust, which had no check here (see `on_trust`).
    /// and a trusted verdict is not this session's to re-validate), and [`Admission::Trusted`].
    /// and bound say. `begin_checking` refuses it. (It does not move while a
    /// and likewise an arena with no room for the prelude. (Wherever the arena fills, the process's
    /// and publish the nominal type former atomically, or nothing. Literals and projections at
    /// and published under `name`. What is admitted is true, but it is not what the caller meant.
    /// another session, before ids were last spent, or under an id that lies within its own bound or an earlier item's ([`Globals::next_is`]); or if `items` is not a run of prepared items in the order the
    /// any of these fires.
    /// anything else. A SEALED `def` applied to anything else is stuck where its face does not hold
    /// are spent: the tables' lengths count them, and no later
    /// are summed from the modules it reports as loaded on trust.)
    /// arena, and a load of any other session refuses it.
    /// As [`Globals::on`], with each task under `limits` — a smaller
    /// As [`Globals::with_limits`], reporting an arena that cannot be reserved instead of panicking,
    /// assumed, and is stuck elsewhere. It is not an assumption, so [`Globals::trust_report`] does
    /// at once, for the checks of the group's later items and for every query. A group may be
    /// back when the check consumes it. Must
    /// Begin Phase B of a two-phase load (`docs/parallelism.md`, stage two) for `items`, the
    /// behind it until [`Globals::before`]. Each `Globals` has an identity of its own.
    /// below it is the usual cause) — with the operating system's reason — or has no room for the
    /// Bind operation `op` of the enabled extension `ext` (an index into
    /// Bind the enabled extension `ext`'s scalar literals to the data type they inhabit:
    /// block. A signature without that shape is closed off as it is and derives nothing; it is not an
    /// body (bound indices, known items at their level arity, levels in scope and small, no
    /// body to which the body leads, by the caller's word. Until the body comes they count among what the definition mentions.
    /// bound native operation.
    /// boundary checks ([`Admission::Trusted`] says what then rests on it).
    /// by a comparison. An id on the
    /// by kind, what [`Globals::reserve`] has given this handle and [`Globals::next_is`] has not taken
    /// Call it on the thread whose stack budget the session carries (`Limits::with_stack`), like
    /// can also decide which of several convertible solutions is found.
    /// canonical form of that sort — it infers the sort as its type, and every rule that matches
    /// Change the limits later tasks open with and later data and record declarations are prepared under: a
    /// check does: what is held is to be checked in the session it was prepared in.
    /// check establishes that `ty` is a type or pretype, and there is no body to check
    /// check of the signature's typing, the boundaries or the derived terms. A signature whose
    /// Check one prepared item and, if it is admitted, publish it into the board. The verdict
    /// check reads it. It gives the length that held until now.
    /// check refuses it).
    /// check, and once the worker has gone on to [`Worker::admit_trusted`], which empties the arena too.
    /// checked and nothing published; `name` is not yet taken.
    /// checking any of it (`docs/parallelism.md`, stage two, Phase A): close the candidate's terms
    /// Close off whatever a driver left half-built in the arena's open segment (a text loader
    /// Close the group that was opened last. With `keep`, what it admitted stands as if that group had
    /// Closes the one open group, of definitions alone, and publishes them as PROVISIONAL: only a hand that has taken a promise up sees them, until they are installed.
    /// comparison costs, and so what meets a limit. With a metavariable open it
    /// constructors and eliminators together, or nothing (`soundness-ledger.md` I4: no context ever holds
    /// constructors' fields exactly the extension's declared shape
    /// dead nodes.
    /// Debug builds hold every admission to [`Globals::trace_within_mentions`].
    /// declaration is prepared).
    /// declaration is submitted. Likewise one whose boundaries are too large or too deeply nested
    /// declaration's are derived from its signature's shape (one whose shape allows no derivation
    /// declaration's constructor may bear it; its own declaration's names it may not repeat, which
    /// declaration's own boundary terms (which apply its earlier constructors) must bake in. If a
    /// declaration): none is taken in what `own` sees named, and, in a load, none is declared by an EARLIER item of `board`, which knows
    /// declarations as negative signatures") — parameters, one universe, its fields (possibly none:
    /// Declares a PROPOSITION SYMBOL ([`DefBody::Symbol`]; `docs/kernel/sealed.md`, "The symbol").
    /// definition ([`DefBody::Assumed`]) — a rigid head wherever it is met, typed by `ty`,
    /// definition (always published first). The parallel checker's readiness rule rests on this
    /// definition (the built-in prelude's among them), a sort, a record or a constructor.
    /// definition of that name (`UnknownDefinition`); its body or type not as above
    /// definitions it unfolds one of `first` before one that is not. That is advice on cost. It can move an answer to or from a
    /// Definitions whose body has not come ([`DefBody::Withheld`]). Of one that is in `on_trust`, what the body rests on is in `assumed` by the word of whoever withheld it.
    /// Definitions with NO body, admitted by their type alone: assumptions. (One installed on trust,
    /// Definitions, data declarations (by their first sort) and records installed WITHOUT a check
    /// derivation in the theory extended by the constant `name : ty`; since nothing unfolds it,
    /// Does `statement` hold, under the level parameters `level_params`? The word of the kernel behind the
    /// dropped it, so that a leak costs the caller its scratch handles and not the session.
    /// Drops what the hand made.
    /// earlier items, through this worker's arena.
    /// Either choice only unfolds a definition. For terms with nothing open in them the number decides only what a
    /// elaborator, after `Prim/Native/<Name>.antt`), once.
    /// empty trace, [`Admission::Trusted`], and no other check.
    /// empty trace. What the CALLER answers for, as for `check`: everything it mentions is
    /// End Phase B: INSTALL the board's items into
    /// entry of this kind the kernel has. A front end makes one for a declared axiom (`axiom f : T`, in
    /// equation. It is not an assumption, so [`Globals::trust_report`] does not list it.
    /// error here — the signature check reports it, in its own words and order, when the prepared
    /// Errors: `ext` not enabled or not bound to a sort, no such operation, or the operation or
    /// Errors: `ext` not enabled or without scalar literals, or already bound, or the sort bound
    /// every constructor a plain recursive field (the sort itself), of a sort bound earlier, or a
    /// Every door that takes a prepared definition takes it, and each installs an assumption. A
    /// every front door. On another thread it panics if the session has a stack budget.
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    /// Every handle in `sig` must be this session's own ([`Globals::add_definition`], "Handles").
    /// Every installed constructor named `name`, in installation order: one, usually; several
    /// Every other item its terms mention — what must be published before it can be checked.
    /// Every other item this definition's terms mention ([`ItemRef`]): its static dependencies,
    /// Every other item this definition's terms mention, each once, in id order.
    /// Every published item: the definitions in the order of their ids, then the data declarations,
    /// every such derivation (the admitted TERM) stays one for ANY later body of that type — but
    /// Everything prepared or published so far: the bound of the item prepared next.
    /// Everything this session has published, all of it in bound (`published.rs`).
    /// extension answers for ([`crate::native::ScalarLiterals`], "AGREES WITH THE DECLARATIONS"), and that
    /// extension) is refused while it lives.
    /// first sort).
    /// fix the declaration's [`DataId`] — the one [`Globals::next_data_id`] announced, which the
    /// fixed when it was prepared or given its body. What its check actually read (`trace`) stays within these,
    /// flight ([`Globals::load_in_flight`]), and installing an item takes `Arc::get_mut` ([`Globals::own_mut`]),
    /// For [`crate::prelude::install`].
    /// For [`crate::prelude::install`]: a definition that goes with the build, and that tests check.
    /// For a caller who takes the word of a `K`: nothing was assumed or taken on trust, and no native code runs.
    /// Forget every prepared item that was never submitted (a driver stopped at an error). Their ids
    /// formation type and close them off as its block, fixing its [`RecordId`]. Nothing
    /// Frees the names that `item` has in `named`.
    /// from then on. A call that panics leaves the id to nobody too: a `prepare_…` takes its id before it reads or
    /// front end that elaborates a prelude of its own before the user's file does so without the
    /// front end that gives every module a number that does not depend on what else the session holds, nor on the order
    /// gave some).
    /// Given another session's handle, this call panics if the handle is out of range here. In
    /// Gives the withheld definition `d` its body, on trust: the scope pass of [`Worker::admit_trusted`], and no check against the type. The body names items
    /// Globals ↦ Globals, name {ᾱ} : A [ψ ↦ u]   (sealed)
    /// Globals ↦ Globals, name {ᾱ} : ty   (assumed)
    /// Globals ↦ Globals, name {ᾱ} : ty = body
    /// Globals ↦ Globals, symbol name ≤ ψ          · ⊢ Υ name : 𝔽      Υ name ≤ ψ
    /// handed the id to nobody, but a caller can foretell it ([`Globals::next_data_id`]), and a term written on it must not come to
    /// have ended, and leaves it to nobody ([`Globals::next_data_id`]).
    /// have no level parameters, and have a type (for a sealed `def`, the type `A` of a reference to it)
    /// held by whoever gives a body or withdraws
    /// here —, the derived declaration as prepared,
    /// holds the type alone and the mentions are the type's). With no `ty`, the type is a symbol's sort `𝔽`.
    /// How it entered the session: checked, assumed by its type alone, or taken on trust
    /// How many items this session has prepared so far: each prepared item carries the count at
    /// How many of this session's installed items were admitted on trust rather than checked
    /// How much this hand held when each open group began ([`Globals::begin_group`]), the innermost last.
    /// If `checking` was begun on another session.
    /// If `d` is not held or not withheld, another hand gives its body meanwhile, a group is open, a promise is taken up, or something is prepared and not admitted.
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// If `item` was prepared by a session other than this load's, or is this session's but not
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    /// If a [`Checking`], a hand, a [`Promise`] or a [`Kept`] is alive on this session.
    /// If a client's item has already been admitted (or prepared) into this session.
    /// If a load is being checked, or a hand or a promise of this session is alive.
    /// If a load of this session is already being checked; if an item of `items` was prepared by
    /// If a load of this session is being checked (its items hold the ids this would hand out
    /// If a prepared item is outstanding or a load is being checked.
    /// If a term of the statement is a scratch handle ([`TmId::is_scratch`]), or names nothing in
    /// If no group is open, a prepared item is outstanding, a load is being checked, or what owes its body would settle.
    /// If one of `rests_on` was not prepared before.
    /// If the session's arena cannot be reserved, or has no room for the prelude
    /// If the session's term arena cannot be reserved (`limits.arena_capacity()`; an address-space limit
    /// impossible to express; data types and their eliminators are the only recursion
    /// In a group that [`Globals::promise`] closes: `name {ᾱ} : ty`, its type checked and its body owing ([`DefBody::Withheld`]). What asks for the body stops, with no answer.
    /// in as it is), and whatever else a printer over [`Globals::items`] prints, unless it is told otherwise
    /// in installation order
    /// in passing. All other names are claimed as their items are admitted.
    /// in the item's terms, evaluated, opened by `peel` or closed by `construct`
    /// in the order in which they were admitted
    /// in which that came in, makes what a comparison costs independent of both.
    /// In words, for the duplicate error.
    /// installed; every other prepared id is spent ([`Globals::abandon_prepared`]).
    /// interfaces it mentioned and the bodies it looked through.
    /// invisibility there is how positivity is enforced: positivity is that check's, not claimed
    /// is checked or published.
    /// is installed is the session's and in its [`Globals::trust_report`].
    /// is left is what the session held when the group was opened, which was checked without
    /// is no assumption: its type shows an element of itself, `in_s u`, once every symbol is read as ⊤
    /// is refused); its names are free (refused otherwise, with the words `check` uses); its
    /// is the one the one-shot door gives. The terms that a refusal names or shows ([`Error::parts`]) may be handles of this
    /// is the signature's to say — [`DataSig::first_unavailable_name`].)
    /// It admits nothing but on trust until a kernel stands behind it ([`Globals::before`]).
    /// it mentions, and that may be stuck at closed arguments: one that has no checked body and is no
    /// it records [`Admission::Trusted`] and an
    /// It says whether the group was kept. The outermost one is withdrawn in spite of `keep` if another hand has taken one of its names.
    /// It speaks of what this handle sees: items that a load, another hand or a promise has not installed yet are not in it. Call it when the work is done.
    /// it, `axiom f : T`. Under `antt check --allow-holes` the elaborator also
    /// it: an item mentions only items admitted before it (`soundness-ledger.md`, I1).
    /// item is named by a term that was built for one of these. Their blocks stay in the arena as
    /// item of a load not yet installed —, in the words the kernel uses for installed holders:
    /// item that was refused, abandoned or withdrawn ([`Globals::end_group`]) never settles: an id is issued
    /// item's mentions are computed from the bindings when it is prepared, so one prepared before
    /// items read it exactly as if [`Worker::check`] had admitted it (`crate::trust` says what
    /// its context line would read `Nat : Nat.ℕ`.
    /// its making as its SERIAL, which tells it from every other item this session ever prepared,
    /// its sorts, constructors and eliminators and close everything off as the declaration's
    /// Its term arena is sized for this process (`ArenaCapacity::for_this_process`); a
    /// its type unchecked, is in `on_trust` too.) Also those in view that owe their bodies.
    /// its witness, the sort is left unbound.
    /// judged against what was before it when it was prepared). Nothing has been written when
    /// keeps the serials of the items it was begun with, and its workers take no other.
    /// kernel's (`soundness-ledger.md`, I11). [`Globals::trust_report`] names every such entry.
    /// kind: what asks for the body stops as at a limit ([`DefBody::term`]), with no answer.
    /// known: a refusal past another limit carries its steps and not its toil.
    /// levels in scope, no metavariable — refused otherwise, in a check's words);
    /// limit sizes them itself ([`Globals::with_limits`], `Limits::with_arena`). Its tasks run under
    /// limit, and otherwise not: which of two definitions is unfolded first does not change what is decided
    /// list holds no id). In every build, before the door reads or writes a term. So a one-shot door's item is the next in
    /// list that names nothing, or an item that was withdrawn, is met by no comparison.
    /// load is being checked: `abandon_prepared` refuses then.)
    /// load is in flight (a `Checking` is owned: it can outlive its `Globals`).
    /// load's [`Checking`] and every [`Judged`] holds a share of it ([`SessionToken`]), so the
    /// load's [`Worker::check`] both come here: no other code makes a row for a checked item. ([`Globals::keep`] adds a body to a row that is already there.)
    /// load's earlier ones, assumptions among them, and installs nothing:
    /// make the board under whose mark the checked items are written. Check them with [`Checking::worker`].
    /// Making one takes the shared tables' reader handles once; checking with it then writes one shared
    /// memory budget, or the stack budget of
    /// metavariable), and no other check; then an EMPTY trace (what the scope pass read is not a check's evidence,
    /// must be one it mentions, directly or through what it mentions, or a built-in prelude
    /// name as its items carry it (`Nat` for `Nat.add`).
    /// name the extension gives ([`crate::native::ScalarLiterals::sort`]). From then on a literal of `ext` is a closed
    /// name the next item. (A preparation takes its id before it reads or writes a term, unless the ids have ended: then no item
    /// name ∉ Globals    · ⊢ A [ψ ↦ u] pretype    ψ ::= Υ d | ⊤ | ψ ∧ ψ  (as written)
    /// name ∉ Globals    · ⊢ ty type        (under parameters α₁ … αₙ, rigid)
    /// name ∉ Globals    · ⊢ ty type    · ⊢ body ⇐ ⟦ty⟧        (under parameters α₁ … αₙ, rigid)
    /// name ∉ Globals    ψ ::= Υ d | ⊤ | ψ ∧ ψ  (as written), each d a symbol of Globals
    /// name; `None` if the sort is not installed or has no such constructor.
    /// names it and a cache of verdicts must key on it — and the admitted sorts
    /// names —, in the order the front doors consider them.
    /// needs ([`crate::data::check_shape`]: pure syntax, nothing is typed or evaluated), derive
    /// no admitted term of the session can hold a literal.
    /// No body either, and the same rigid head: a SEALED constant
    /// No body: a PROPOSITION SYMBOL (`Globals::add_symbol`), an element of `𝔽` that is written
    /// No body: the definition was admitted by its TYPE alone (`Globals::add_assumed_definition`;
    /// no fields).
    /// no process-wide counter and nothing for the host to supply. Every prepared item, every
    /// no-op when nothing is open.
    /// not been opened: for good (on a [`Globals::hand_apart`], for that hand), or, inside another group, until that one is closed. Without, all
    /// not list it.
    /// not panic (the pool's threads make theirs outside the `catch_unwind` that turns a check's panic into the item's fate, with
    /// not settled, a body was kept twice, or another hand has taken one of its names: then the promise comes back. It gives what was admitted, in order.
    /// NOT tested, and on trust, as the extension's Rust is: that `def` is the definition that the
    /// nothing here does: not the type's sort, not the body against it, not the signature or
    /// nothing vouches for `ty` being inhabited, so consistency is the caller's lookout, not the
    /// Number of prenex level parameters `n`; references supply exactly `n` level arguments.
    /// of [`Globals::add_definition`]: `name {ᾱ} : ty` with NO body, its block the type alone.
    /// Of `item`'s row, if that is written.
    /// Of a promise: how many bodies have been kept for it, and whether one has had a second. Then it is not installed, so an id names one body.
    /// of any kind holds an id, or a call that panicked has kept one, or a load is being checked (one begun with an empty
    /// of it is WITHDRAWN: nobody sees its rows, its names are free again, and its ids are spent,
    /// Of the kernel behind this session, if it has one, the calls that tell it nothing.
    /// Of this hand's promise: the first definition that still owes its body, and all after it.
    /// off as its block, final from here on, and fix its [`DefId`], the next in file order. Nothing is
    /// on a hand that had taken a promise up: a body that it read may yet give way to another
    /// on each parameter and field type in its context and on its universe,
    /// on every term of the signature at its context's depth (as for a definition; indices in
    /// On rejection, or a panic out of the preparation or the check, which is raised again afterward, the candidate's id is spent. The door
    /// on the sort's constructors peels literals. The declaration must have the shape that makes a
    /// on trust holds the bound to the scope pass and to the shape, which is all that a check does.
    /// on trust holds the type to the scope pass and to the shape, and does not type it
    /// once, so a term that was built for such an item never comes to name another.
    /// one of the items the load was begun with.
    /// one of the items the load was begun with.
    /// one-shot call refuses that declaration the id is spent, and terms written on it name nothing
    /// Open a group: what is admitted from here to the [`Globals::end_group`] that closes it goes in
    /// opened inside a group.
    /// order, and the ids that it spends when it ends in an error ([`Globals::one_shot`]) are its own.
    /// outstanding with no item: the one-shot calls, the groups' two calls and the binding calls refuse in words, and what is
    /// own terms pass the scope pass (bound indices, known items at their level arity,
    /// panic hook is called before the `Err` comes back.)
    /// panic, as the other contract violations at these doors are: a bug in the caller, not a
    /// parameters, no parameters, no indices, no constructor with dimensions, every field of
    /// peeled layer a well-typed constructor term, with nothing else to check but its proof fields' types: ONE sort, no level
    /// picks one ([`Globals::con_of_sort`], the text format's `X.c`).
    /// prelude; a driver that wants to report that and exit uses [`Globals::try_with_limits`].
    /// prepare it after this returns. (No [`Worker`] is left by then: each borrows
    /// prepared after it is refused where it is submitted, until [`Globals::abandon_prepared`] or the end of a load spends it.
    /// prepared by this session, so its terms are final and a data
    /// prepared items in file order: close whatever is left open in the arena and PUBLISH it
    /// process that keeps several sessions open under an address-space
    /// promised definitions, with the bodies that it has checked ([`Globals::keep`])
    /// promised. (The term arena needs no such discipline: checking tasks only read it, through
    /// proof field ([`crate::native::Field::Proof`]) whose type reaches no definition that may be
    /// property of the input. `id`: the kind ([`Tables::ids`]) of the id that a one-shot door's candidate was to get; `None` for a door
    /// proposition symbols, so `out_s` of it is `u` where they are assumed and stuck elsewhere. A
    /// published; and — for this door only — that something else has TYPED the terms, because
    /// Puts a judgment that is written as a part to the kernel behind, and gives the reads of a yes, or as the inner `Err` those on which it rests that the sides differ. It is no [`Judged`]: it does not say of what it is a yes, or
    /// Puts the item, over `view`, to the kernel behind, and writes its row under `mark` if it passes. A one-shot door and a
    /// Puts what is held under the mark `to`, each item after what it mentions, and with it the rows of the promise that it keeps. A body
    /// range it names whatever this arena holds at that index, in silence: that node is then checked
    /// read as `out_s` of it, `ψ` and `u` taken from `ty`: it has the type `A`, is `u` where `ψ` is
    /// Read by every task on every thread like the
    /// reads or writes a term: a panic after this leaves the id to nobody ([`Globals::next_data_id`]).
    /// reads, so its trace must not be taken, and it reports no cost.
    /// records, each in admission order. Not listed: an item that only mentions one of these, and
    /// reference count per item and no other — the item's own share of the session's token, given
    /// REFERENCE to it is read as that `out_s`, and has the type `A`. It
    /// references while item i waits for its check (`docs/parallelism.md`, stage two, Phase A).
    /// Refuse a one-shot front door, or a door that binds a native extension, while a prepared item
    /// refuse.
    /// refused, abandoned or withdrawn (an id is issued once), or that another hand has not published.
    /// Refused, and the group withdrawn, if another hand has taken one of its names.
    /// Refuses another session's item (the load's [`Checking`] keeps the session's identity its alone), and an item of this
    /// refuses duplicates before submitting anything (`docs/parallelism.md`, stage two, Phase A)
    /// region can be alive when one is entered: a region found OPEN belongs to a guard that was leaked
    /// rest of these tables. With no flag the set is empty and nothing is ever bound, and then
    /// Rows of toil taken: the work that steps do not count ([`crate::store::Resource::Toil`]). `None` where it is not
    /// Runs `f` in a task that counts its steps and records what it reads. `Err`: it ran past one of the session's limits.
    /// same): the nodes become dead scratch and the next builder starts from a clean tail. A
    /// says it in the kernel's words.
    /// says yes, publish it (`docs/kernel/interface.md` `add_definition`; `soundness-ledger.md` I1).
    /// scope are already a condition of its shape) and on its universe, with the declaration's own
    /// session that the load was not begun with; both in every build.
    /// session's handle that is in range here names this session's node at that index, in silence.
    /// session, and nothing is installed. The terms are trusted no more than a candidate definition's:
    /// shape did not allow deriving is refused (the check would have rejected it: nothing can
    /// signature (`docs/kernel/eliminators.md`), put the signature to the kernel behind the session (R1–R6 of
    /// signature's own boundary terms already use — and, if the signature has the SHAPE derivation
    /// snapshots of what was published when the load began.)
    /// so a term that names one of them is refused as one that names an id never issued. What
    /// so that what is printed for its users reads back. It bears on printed text and nothing else.
    /// sorts visible throughout — more than the signature check allows in external positions, whose
    /// stand in for the declaration), as is one whose preparation stopped at a limit (as the
    /// Steps taken: all of them if the task finished, the count at the refusal if it was refused past a limit.
    /// stuck at closed arguments, the
    /// taken unchecked and occupying the first [`DefId`]s and names. (Installed up front rather than on first
    /// that came in after `d`, so it is refused if what it mentions leads back to `d`.
    /// That node is then judged, and the `Judged` is true of it: it is not what the caller meant.
    /// that shape, or a witness that does not open (`InvalidSignature`, saying which rule).
    /// that stopped inside an item and will not reach [`Globals::begin_checking`], which does the
    /// that was kept goes to the definition that owes it. Refused if another hand has taken one of the names.
    /// the `Checking` that this call consumes.)
    /// The admitted items in whose OWN check an extension's code answered
    /// the admitted sort `sort`, which must bear the
    /// The answer of [`Globals::judge_with`] alone. It outlives nothing, so the terms may be scratch.
    /// The body the kernel checked against the type (`Globals::add_definition`).
    /// the bound operations for which `reduce`'s answer was taken in place of the body
    /// The built-in prelude's handles (`prelude.rs`); `None` only inside [`Globals::try_with_limits`] while
    /// the candidate used simply stay unused.
    /// The checked body, if there is one. Where it is withheld, this unwinds as at a limit ([`crate::store::Resource::Body`]).
    /// The constructor names it declares (none but for a data declaration).
    /// The constructor of sort `sort` named `name` — the one `X.c` denotes for `X` the sort's
    /// the data declarations (by their first sort) of which the check met a literal: one written
    /// The data declarations that this handle sees, by id.
    /// the definition already bound (`Internal`: the caller's bug); `def` not an admitted
    /// The definition, sort and record names it declares — those that must be unique among all
    /// The definitions prepared from now on get `rank` for their [`Def::unfold_rank`]; until the first call they get 0. A
    /// The definitions that take an extension's answer on literal arguments
    /// The definitions that this handle sees, by id. Here and in
    /// The derived declaration, or why there is none.
    /// The display's question, with [`Self::name_taken`]: a binder so named is told apart, or
    /// The enabled set together with the sorts bound to it so far.
    /// The error every front door gives a name that is taken — exposed so that a driver which
    /// The final range of the term arena that was open when this definition was prepared, or was given its body. `ty`,
    /// The first half of [`Globals::add_assumed_definition`], as [`Globals::prepare_definition`] is
    /// The first half of [`Globals::add_data`] (Phase A, see [`Globals::prepare_definition`]):
    /// The first half of [`Globals::add_definition`], for a driver that builds a whole file before
    /// The first half of [`Globals::add_record`] (Phase A): derive the record's telescope and
    /// The first half of [`Globals::add_sealed_definition`], as [`Globals::prepare_definition`] is of
    /// The first half of [`Globals::add_symbol`], as [`Globals::prepare_definition`] is of
    /// The front door for a definition WITHOUT a body: ask the kernel behind whether `ty` is a type (or pretype)
    /// The front door: put `name {α₁ … αₙ} : ty = body` to the kernel behind the session and, only if it
    /// The header of an item whose block has been closed and whose terms are reached from `roots`. `own` is left out of its mentions.
    /// the id that a hand has set aside for its next data declaration ([`Globals::next_data_id`])
    /// The id, set aside from now on, that this handle's next prepared data declaration will get — what a front end building that
    /// The ids that the next PREPARED definition (0), data declaration (1) and record (2) get: drawn before anything is checked, so that a front end can build item i+1's
    /// The item's id.
    /// The item's names are free (`docs/kernel/signatures.md`, "Names"; `DataSig::first_unavailable_name` states the rule for a data
    /// The items before this one in file order: what its check may refer to (`published.rs`).
    /// the items THEY mention, transitively, and the built-in prelude
    /// the kind `kind`), its names are found free, and it is checked and installed.
    /// the last list of level names that a definition was prepared with: the next mostly has the same, and shares it
    /// The level parameters that the statement stands under. A term refers to one by its position:
    /// The limits each task of this session opens with.
    /// The limits of each task ([`Globals::with_limits`]; the default,
    /// the mark on the rows that are its own
    /// the mark that the next holder of rows gets
    /// The most bytes that the task's values took.
    /// The most that the task's memory limit was held against.
    /// the name is taken: that is refused before the check runs).
    /// The name of a definition that `t` reaches, through the bodies and types of the definitions that
    /// the name the extension gives for its literals' sort (`UnknownData`); the declaration not of
    /// the name the extension gives it. From then on
    /// The names among which `name` would be.
    /// the names are the question's own, for printing.
    /// The names of `item`, whose row is written.
    /// The names of the definitions that its doors checked. They are claimed as they are published, so two hands may hold one
    /// The names of the items prepared from now on begin with `prefix`, their module's name and a dot. Each keeps its length, for whoever must tell `x.y` of `m` from `y` of `m.x`; no
    /// The native extensions enabled in the session.
    /// The native extensions this session has enabled ([`Globals::with_natives`])
    /// The native extensions this session has enabled (empty unless [`Globals::with_natives`]
    /// the new type are the core's `record {…}` and `.f`, typed through the declared telescope.
    /// The next id of the kind `k`, unless they have ended: first the one that was set aside.
    /// The next item of the kind `k` gets `id`. It has to go in by a one-shot door: [`Globals::begin_checking`] refuses an item that it or an earlier one could name.
    /// the nodes are counted before `terms` takes its first snapshot
    /// the prelude is being installed.
    /// The prelude's handles.
    /// the promise that this hand has taken up ([`Globals::begin`])
    /// The rank that the definitions prepared from now on get.
    /// The record declarations that this handle sees, by id.
    /// The record of this definition as admitted with `trace`.
    /// The record to publish, if the kernel takes it. `keeps`: it is the body that its id owes.
    /// The right to give bodies if `gives`, and then the shelves whose bits are set, the lower first. `None`: poisoned.
    /// The second front door: derive the formation types, constructor telescopes and eliminators of a data
    /// The serial of the item being prepared (one more than the last), what was issued before it, and its id, of the kind `k`. They are taken before anything
    /// the serial of the last item that was installed or abandoned
    /// the session's identity, so it is fixed before anything but the built-in prelude is
    /// the session's tables in file order, up to the first one that was not admitted — exactly
    /// The session's tables, and what this hand holds in them. A two-phase load's [`Checking`] has a second handle while it is in
    /// The shelf of `name`, which is held.
    /// The signature this declaration was prepared from.
    /// The sort or record a name denotes, if a data or record declaration introduced it.
    /// the surface language and in core text), and the elaborator also for a declaration with holes
    /// the table a sequential load stopping at its first error leaves — or, but on a [`Globals::hand_apart`], whose name another hand has taken since. Returns how many were
    /// The tables, for what wants the session alone.
    /// The term arena, for building candidate terms to submit and for reading admitted ones.
    /// The term that the entry holds beside its type: a checked body, or a symbol's bound.
    /// The terms must be this session's own ([`Globals::add_definition`], "Handles"). Another
    /// the terms that the kernel's refusals show (a name that a message states directly is put
    /// The third front door: put a record signature to the kernel behind the session (`docs/kernel/signatures.md`, "record
    /// the thread this session's front doors will run on (`Limits::with_stack`; a session is
    /// the type checked, unless the definition was installed on trust) and is a rigid head wherever it is met — nothing
    /// The type of the kernel behind the session ([`Globals::before`]), with the compiler's name for it.
    /// Their names as declared — for printing only; positions are what count.
    /// their scalar literals have been bound to ([`Globals::bind_native_literals`]).
    /// then the records. (Not every id below a table's length is one: [`Globals::defs`].)
    /// they are checked in the empty context, and of an equality each side is checked first.
    /// this call would lack the mention of its literals' data type. If the extension's code panics over
    /// This declaration's record as admitted ON TRUST (`crate::trust`): the scope pass
    /// This definition's record as admitted ON TRUST (`crate::trust`): the SCOPE pass on its type and
    /// This hand lays its promise down. If a body is still owing, the promise comes back, and what the hand has admitted for it is withdrawn.
    /// This hand takes `promise` up, and publishes nothing until it is [`Globals::done`].
    /// this is for and why it asks for a grant). What this door guarantees of it: the item was
    /// This is the kernel's one axiom-shaped entry (`docs/kernel/interface.md`). Both languages write
    /// This record's declaration as admitted ON TRUST (`crate::trust`): the scope pass
    /// This session with `it` carried for its front end, which finds it by [`Items::carried`]. This crate never looks into it.
    /// This session with `kernel` behind it ([`crate::behind`]). Its yes is taken unchecked, so this asks for the grant, and the trust report names its type.
    /// This session with `natives` as its enabled native extensions
    /// This session with `write` as the way names are written in whatever is printed over its items:
    /// this session's arena ([`Terms::get`]).
    /// This session's identity token: a heap byte kept for at least the session's whole life,
    /// to another extension or a bound operation's result (`Internal`); `sort` not a sort bearing
    /// to read or derive from within this session's step limit and stack ([`Globals::limits`]), or
    /// True for a definition that a one-shot door made without a body. A check may find a withheld body only then.
    /// two with one number the one that was prepared later. The number is the caller's ([`Globals::set_unfold_rank`]).
    /// under `antt check --allow-holes` (`docs/kernel/interface.md`).
    /// under the level parameters and, only then, publish `name {ᾱ} : ty` as an ASSUMED
    /// unfolding to nothing, compared by the variable rule (itself at the same levels, spine
    /// unfolds it, conversion compares it by the variable rule. The one
    /// Unless this handle's [`Globals::reserve`] gave `id` and no call has taken it since.
    /// use, so that what a front door admits never depends on what was admitted before it.) It has no kernel
    /// used on the thread whose budget it carries — checked when a task opens and when a data
    /// user's step limit and byte budget and sets them afterward; a test lowers a budget mid-session.
    /// valid, and a candidate begun there is still open: a driver may build the next item's terms
    /// Verifies an item already published: each item that was read while checking it (its trace)
    /// What a door or a task of this session sees: its arena and its tables (`published.rs`).
    /// What a published item's terms mention ([`ItemRef`]).
    /// What an item prepared against `bound` may see: the session's tables and the board's
    /// What checking this definition read of other admitted items (`docs/parallelism.md`): the
    /// what depends on it is still checked. What is admitted AGAINST such a definition is a
    /// what every item declares, whatever order they are checked in. `items` is read for the refusal's words alone.
    /// What it takes to print what a refusal of one of this session's admitting calls shows.
    /// What it takes to print what a refusal of this worker's last [`Worker::check`] shows. `None` before the first
    /// What the check's task took.
    /// What the definitions prepared from now on get for their [`Def::unfold_rank`].
    /// what the item checked last might see ([`Worker::last_check`])
    /// what the session's [`Globals::load_in_flight`] counts
    /// What the task that judged it read of admitted items, as an admitted item's own trace says what its check read.
    /// What this hand has admitted and not yet published, in order.
    /// What this hand holds settles, unless a group is open or a promise is taken up.
    /// What this session has INSTALLED through the three doors that do not have its kernel check
    /// What was promised, and what was admitted for it, stand from now on like anything that a door admits; unless some of it mentions or has read what has
    /// What would settle on another hand leaves [`Globals::tail`] all the same. It makes no promise, takes none up, gives no body and binds no native extension.
    /// whatever entails the symbol entails the bound (`docs/kernel/sealed.md`, "The symbol").
    /// Whatever the session built in its own arena while the load ran is KEPT, every handle
    /// whatever their ids. A load's [`Checking`]
    /// when constructors of different declarations share the name (`docs/kernel/signatures.md`, "Names")
    /// Where conversion meets two different definitions, it unfolds first the one with the greater number here, and of
    /// Where the ids have ended it unwinds with that limit.
    /// Where the task's bytes went, by table, if that was reported.
    /// Whether `d` is one of the built-in prelude's definitions rather than one a client
    /// Whether `g` is the session or hand that judged it, and did so under no promise.
    /// Whether `item` was admitted with its body owing.
    /// Whether `name` is the first segment of some published item's dotted name — a module's
    /// Whether a load that this handle began is being checked (its [`Checking`] is alive): then
    /// whether it rests on a promise.
    /// Whether no group is open and no promise taken up.
    /// Whether nothing but the kernel's built-in prelude has been admitted or prepared.
    /// whether something unwound out of a [`Naming`]
    /// Whether the signature's shape and the session's limits allowed deriving (see
    /// Whether this is a [`Globals::hand`].
    /// which is how "a hand installs nothing while a load of its own is being checked" is enforced rather than
    /// Which of its session's prepared items this is ([`Globals::prepared`]'s count at its making).
    /// While a prepared item is outstanding or a load is being checked, as
    /// While a prepared item is outstanding or a load is being checked, as a one-shot door does: an
    /// while this load's are being checked (unpublished — the checking tasks never see them) and
    /// whole or not at all. Inside it every door works as outside, and what it admits is in view
    /// whose address is the [`SessionId`] — distinct among live sessions by construction, with
    /// whose derived terms pass the step limit: submitting it is refused as a resource limit.
    /// Why the binding doors: their own docs. A
    /// will ever get it.) What the door wrote in the arena stays, as dead nodes that no item names.
    /// with no candidate (the binding doors, the groups' two calls). The refused call takes that id all the same, unless the ids
    /// worker's arena, which it lends until its next call ([`Worker::last_check`]).
    /// writes a term, and a one-shot call that is refused at its entry takes the id that its candidate was to get. Such an id is
    /// written `S₁ → … → Sₖ → R`: at least one argument, each of a bound sort, and `R` either a bound sort or
    /// written, but for the names of variables, since the kernel and all who have used the promise go by that. Neither it nor `body`, nor anything that this hand has admitted so far, can name that definition or a later one of the promise.
    /// — a front end reading the bare name then has an ambiguity to report, and the sort's name
    /// — part of the session's identity: the report
    /// ──────────────────────────────────
    /// ─────────────────────────────────────────────────────
    /// ─────────────────────────────────────────────────────────────────────────
    /// ─────────────────────────────────────────────────────────────────────────────
    abandoned: u64,
    all: [Shelf; SHELVES],
    apart: bool,
    asked: Asked<'_>,
    Assumed,
    behind: Option<Arc<dyn Behind>>,
    block: Block,
    board: Board,
    bodies: (usize, bool),
    body: DefBody,
    body: DefBody,
    bool,
    bound: Bound,
    Checked(TmId),
    chosen: Cell<[Option<u32>; 3]>,
    Cons(Vec<ConRef>),
    cost: &mut TaskCost,
    cost: &mut TaskCost,
    crate::scope::scope_ok_at(&ev, st, ty, of_type, closed, levels)
    Data(DataId),
    Data(PreparedData),
    decided_by: Option<(std::any::TypeId, &'static str)>,
    decl: RecordDecl,
    Def(DefId),
    Def(DefId),
    Def(PreparedDef),
    def.body == DefBody::Withheld && !def.admission.is_trusted()
    derived: Result<DataDecl, NotDerived>,
    e.after(format!("in the {part} of `{name}`: "))
    ended.ok()?.err().filter(|it| it.limit.is_none())
    Equal { ty: TmId, a: TmId, b: TmId },
    EqualTypes { a: TmId, b: TmId },
    Error {
    Error::new(ErrorKind::DuplicateDefinition, why)
    f: impl for<'v> FnOnce(&mut Store<'v>) -> R,
    fn add_without_a_body(
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<DataDecl, Error> {
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<Def, Error> {
    fn admit_trusted<'v>(self, view: View<'_>, st: &mut Store<'v>) -> Result<RecordDecl, Error> {
    fn admitted(
    fn binds(&mut self, ext: crate::native::ExtIx, op: Option<usize>, to: ItemRef) -> bool {
    fn check_into(
    fn claim(&self, item: ItemRef) -> Result<(), Error> {
    fn close_a_leaked_region(&mut self) {
    fn debug_check_mentions(&self, item: ItemRef) {
    fn describe(self, items: Items<'_>) -> Option<String> {
    fn draw(&self, k: usize) -> Option<u32> {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn finish(self, trace: Trace) -> Def {
    fn forget(&self, named: &mut Naming<'_>, item: ItemRef) {
    fn fresh(&self, k: usize) -> Option<u32> {
    fn header(
    fn header(&self) -> &Header {
    fn ids_have_ended(&self, k: usize) -> ! {
    fn install(&mut self, item: ItemRef, loaded: bool) -> Result<(), Error> {
    fn is_poisoned(&self) -> bool {
    fn mark(&self, item: ItemRef) -> Option<&AtomicU64> {
    fn names_free(&self, own: &Held, board: Option<&Board>, items: Items<'_>) -> Result<(), Error> {
    fn names_of(&self, item: ItemRef, mut each: impl FnMut(&Arc<str>, Named)) {
    fn naming(&self, shelves: u64, gives: bool) -> Naming<'_> {
    fn new_mark(&self) -> u64 {
    fn next_item(&mut self, k: usize) -> (u64, Bound, u32) {
    fn nothing(tables: &Arc<Tables>) -> Held {
    fn of(name: &str) -> usize {
    fn one_shot<Id>(
    fn owed(&self, item: &ItemRef) -> bool {
    fn owing(&self) -> &[ItemRef] {
    fn own_mut(&mut self) -> &mut Held {
    fn prepare_def(
    fn prepare_def_at(
    fn prepared_bound(&self) -> Bound {
    fn publish(&mut self, to: u64, promised: &[ItemRef]) -> Result<(), Error> {
    fn reaches_what_may_be_stuck(&self, t: TmId) -> Option<Arc<str>> {
    fn read(&self, at: usize) -> RwLockReadGuard<'_, Names> {
    fn refuse_apart(&self, door: &str) {
    fn refuse_foreign(&self, door: &str, item: &PreparedItem) {
    fn refuse_in_a_group(&self, door: &str) {
    fn refuse_under_a_promise(&self, door: &str) {
    fn refuse_while_prepared(&mut self, door: &str, id: Option<usize>) {
    fn run_scope_task<R>(
    fn sees(&self) -> Sees {
    fn shelf(&mut self, name: &str) -> &mut Names {
    fn shelves_of(&self, items: &[ItemRef]) -> u64 {
    fn show_what_stands(&mut self) -> Result<(), Error> {
    fn tables_mut(&mut self) -> &mut Tables {
    fn take_own(&mut self) -> Held {
    fn task_over<R>(
    fn trace_of(&self, item: ItemRef) -> &Trace {
    fn view(&self, bound: Bound) -> View<'_> {
    fn withdraw_from(&mut self, since: usize) {
    fn write(&self, which: u64, gives: bool) -> Option<Naming<'_>> {
    foretold: Cell<Option<u32>>,
    giving: Mutex<Closed>,
    groups: Vec<usize>,
    header: Header,
    header: Header,
    header: Header,
    Holds { ty: TmId, tm: TmId },
    home: u32,
    home: u32,
    id: DataId,
    id: DefId,
    ids: Box<[AtomicU32; 3]>,
    if let Some(held) = body.held() {
    is_a_hand: bool,
    last: Option<Bound>,
    let (name, levels, all) = match asked {
    let (of_type, of_held) = places(body);
    let answer = kernel.ask(view.showing(limits.stack), limits, asked);
    let closed = Vars { all: 0, dims: 0 };
    let ended = Store::run(for_a_walk(limits), |st| {
    let ev = view.ev_in(st);
    let held = |tm: Option<TmId>| tm.map_or(DefBody::Assumed, DefBody::Checked);
    let kind = match p.item() {
    let levels = levels.len() as u32;
    let mut out: Vec<ItemRef> = Vec::new();
    let mut reads = Trace::default();
    let r = Store::run(limits, |st| {
    let reads = (answer.reads.iter()).map(|&(item, kind)| crate::trace::Read::of(item, kind));
    let reads = Trace {
    let Some(kernel) = &view.items.tables.behind else {
    let was = p.header().bound;
    let why = if crate::prelude::NAMES.contains(&name) {
    level_names: Arc<[Arc<str>]>,
    level_params: Arc<[Arc<str>]>,
    levels: u32,
    limits.stack.check_thread();
    limits.with_max_steps(limits.max_steps.max(Limits::DEFAULT_MAX_STEPS))
    limits: Limits,
    limits: Limits,
    limits: Limits,
    limits: Limits,
    limits: Limits,
    load: &'g Checking,
    low: u32,
    mark: u64,
    marks: Box<AtomicU64>,
    match (body, ts.get(ty)) {
    match answer.said {
    match body {
    match names.get_mut(name) {
    match r {
    mentions: Vec<ItemRef>,
    name: &str,
    name: Arc<str>,
    named: Box<Shelves>,
    named_last: std::cell::RefCell<Arc<[Arc<str>]>>,
    natives: &crate::native::NativeBindings,
    order: Vec<ItemRef>,
    out.as_slice().to_vec()
    out.dedup();
    out.sort_unstable();
    owing: bool,
    own: Arc<Held>,
    own: Arc<Held>,
    own: Option<ItemRef>,
    panic!(
    passing: Names,
    poisoned: AtomicBool,
    prepared: u64,
    promise: Option<Promise>,
    provisional: bool,
    pub admission: Admission,
    pub assumed: Vec<Arc<str>>,
    pub block: Block,
    pub body: DefBody,
    pub cost: TaskCost,
    pub decided_by: Option<(std::any::TypeId, &'static str)>,
    pub fn abandon_prepared(&mut self) {
    pub fn add_assumed_definition(
    pub fn add_assumed_definition_with_cost(
    pub fn add_data(&mut self, sig: &DataSig) -> Result<DataId, Error> {
    pub fn add_data_with_cost(
    pub fn add_definition(
    pub fn add_definition_with_cost(
    pub fn add_owing(
    pub fn add_record(&mut self, sig: &RecordSig) -> Result<RecordId, Error> {
    pub fn add_record_with_cost(
    pub fn add_sealed_definition(
    pub fn add_symbol(
    pub fn admit_trusted(&mut self, _: TrustedAdmission, item: PreparedItem) -> Result<(), Error> {
    pub fn admitted_on_trust(&self) -> usize {
    pub fn before<K: Behind + 'static>(mut self, _: TrustedAdmission, kernel: K) -> Globals {
    pub fn begin(&mut self, promise: Promise) {
    pub fn begin_checking(&mut self, items: &[&PreparedItem]) -> Checking {
    pub fn begin_group(&mut self) {
    pub fn behind(&self) -> Option<&dyn crate::behind::Copies> {
    pub fn bind_native_literals(
    pub fn bind_native_op(
    pub fn block(&self) -> Block {
    pub fn board(&self) -> &Board {
    pub fn carrying(mut self, it: Box<crate::published::Carried>) -> Globals {
    pub fn check(&mut self, item: PreparedItem) -> CheckOutcome {
    pub fn con_of_sort(&self, sort: SortRef, name: &str) -> Option<ConRef> {
    pub fn cons_named(&self, name: &str) -> Vec<ConRef> {
    pub fn data(&self, d: DataId) -> Option<&DataDecl> {
    pub fn datas(&self) -> Table<'_, DataDecl> {
    pub fn def(&self, d: DefId) -> Option<&Def> {
    pub fn defs(&self) -> Table<'_, Def> {
    pub fn derived(&self) -> bool {
    pub fn discard_open_terms(&mut self) {
    pub fn done(&mut self) -> Result<Kept, Promise> {
    pub fn duplicate(&self, name: &str) -> Error {
    pub fn duplicate_held_by(&self, name: &str, held_by: &str) -> Error {
    pub fn end_group(&mut self, keep: bool) -> bool {
    pub fn finish_checking(&mut self, checking: Checking) -> usize {
    pub fn give_body(&mut self, _: TrustedAdmission, d: DefId, body: TmId) -> Result<(), Error> {
    pub fn hand(&mut self) -> Globals {
    pub fn hand_apart(&mut self) -> Globals {
    pub fn held(self) -> Option<TmId> {
    pub fn holds(
    pub fn holds_only_prelude(&self) -> bool {
    pub fn id(&self) -> DataId {
    pub fn id(&self) -> DefId {
    pub fn id(&self) -> RecordId {
    pub fn in_small_task<R>(
    pub fn in_task<R>(
    pub fn in_task_with_cost<R>(
    pub fn install(self) -> Result<Vec<ItemRef>, Promise> {
    pub fn into_promise(self) -> Promise {
    pub fn is_assumed(self) -> bool {
    pub fn is_clean(&self) -> bool {
    pub fn is_clean_under<K: 'static>(&self) -> bool {
    pub fn is_of(&self, g: &Globals) -> bool {
    pub fn is_prelude(&self, d: DefId) -> bool {
    pub fn item(&self) -> ItemRef {
    pub fn item_refs(&self) -> impl Iterator<Item = ItemRef> + '_ {
    pub fn items(&self) -> Items<'_> {
    pub fn judge(
    pub fn judge_with(
    pub fn judge_written(
    pub fn keep(
    pub fn last_check(&self) -> Option<Showing<'_>> {
    pub fn level_params(&self) -> &[Arc<str>] {
    pub fn limits(&self) -> Limits {
    pub fn load_in_flight(&self) -> bool {
    pub fn lookup(&self, name: &str) -> Option<DefId> {
    pub fn lookup_data(&self, name: &str) -> Option<DataName> {
    pub fn mentions(&self) -> &[ItemRef] {
    pub fn mentions(&self) -> &[ItemRef] {
    pub fn mentions_cover_traces(&self) -> Result<usize, String> {
    pub fn mentions_of(&self, item: ItemRef) -> &[ItemRef] {
    pub fn name_heads_an_item(&self, name: &str) -> bool {
    pub fn name_taken(&self, name: &str) -> bool {
    pub fn name_taken_for_con(&self, name: &str) -> bool {
    pub fn names(&self) -> Vec<&str> {
    pub fn native_bindings(&self) -> &crate::native::NativeBindings {
    pub fn natives(&self) -> crate::native::NativeSet {
    pub fn next_data_id(&self) -> DataId {
    pub fn next_is(&self, k: usize, id: u32) {
    pub fn on(stack: StackBudget) -> Globals {
    pub fn prelude(&self) -> &crate::prelude::Prelude {
    pub fn prepare_assumed_definition(
    pub fn prepare_data(&mut self, sig: DataSig) -> PreparedData {
    pub fn prepare_definition(
    pub fn prepare_record(&mut self, sig: &RecordSig) -> PreparedRecord {
    pub fn prepare_sealed_definition(
    pub fn prepare_symbol(&mut self, name: &str, bound: TmId) -> PreparedDef {
    pub fn prepare_withheld_definition(
    pub fn promise(&mut self) -> Result<Promise, Error> {
    pub fn publishes_at_once(&self) -> bool {
    pub fn reads(&self) -> &Trace {
    pub fn record(&self, r: RecordId) -> Option<&RecordDecl> {
    pub fn records(&self) -> Table<'_, RecordDecl> {
    pub fn reserve(&self, k: usize) -> u32 {
    pub fn seconded(&self) -> Option<[u64; 2]> {
    pub fn set_home(&mut self, prefix: usize) -> usize {
    pub fn set_limits(&mut self, limits: Limits) {
    pub fn set_unfold_rank(&mut self, rank: u128) {
    pub fn showing(&self) -> Showing<'_> {
    pub fn sig(&self) -> &DataSig {
    pub fn statement(&self) -> Statement {
    pub fn tail(&self) -> &[ItemRef] {
    pub fn term(self) -> Option<TmId> {
    pub fn terms(&self) -> &Terms {
    pub fn trace_within_mentions(&self, item: ItemRef) -> Result<(), String> {
    pub fn trust_report(&self) -> TrustReport {
    pub fn try_with_limits(limits: Limits) -> Result<Globals, antt_appendvec::ReserveError> {
    pub fn unfold_rank(&self) -> u128 {
    pub fn with_limits(limits: Limits) -> Globals {
    pub fn with_natives(mut self, natives: crate::native::NativeSet) -> Globals {
    pub fn worker(&self, stack: StackBudget) -> Worker<'_> {
    pub fn writing_names(mut self, write: crate::published::NameWriter) -> Globals {
    pub home: u32,
    pub item: Arc<str>,
    pub level_names: Arc<[Arc<str>]>,
    pub level_params: u32,
    pub literals: Vec<Arc<str>>,
    pub mentions: Vec<ItemRef>,
    pub name: Arc<str>,
    pub native_answers: Vec<NativeAnswers>,
    pub native_extensions: Vec<&'static str>,
    pub native_operations: Vec<Arc<str>>,
    pub on_trust: Vec<Arc<str>>,
    pub operations: Vec<Arc<str>>,
    pub peak_charged_bytes: u64,
    pub peak_store_bytes: u64,
    pub steps: u64,
    pub store_census: Vec<crate::store::TableCensus>,
    pub toil: Option<u64>,
    pub trace: Trace,
    pub ty: TmId,
    pub unfold_rank: u128,
    pub verdict: Result<(), Error>,
    pub withheld: Vec<Arc<str>>,
    pub(crate) carried: Option<Box<crate::published::Carried>>,
    pub(crate) datas: Rows<DataDecl>,
    pub(crate) defs: Rows<Def>,
    pub(crate) fn add_built_in(
    pub(crate) fn con_names(&self) -> Vec<&str> {
    pub(crate) fn named(&self, name: &str) -> Option<Named> {
    pub(crate) fn named(&self, name: &str) -> RwLockReadGuard<'_, Names> {
    pub(crate) fn new_task(&self) -> TaskState {
    pub(crate) fn session(&self) -> SessionId {
    pub(crate) fn set_prelude(&mut self, p: crate::prelude::Prelude) {
    pub(crate) fn view(&self) -> View<'_> {
    pub(crate) kept: Vec<(u32, Def)>,
    pub(crate) names: Option<crate::published::NameWriter>,
    pub(crate) natives: crate::native::NativeBindings,
    pub(crate) prelude: Option<crate::prelude::Prelude>,
    pub(crate) records: Rows<RecordDecl>,
    pub(crate) tables: Arc<Tables>,
    reads: Trace,
    Record(PreparedRecord),
    Record(RecordId),
    Record(RecordId),
    reserved: std::cell::RefCell<[Vec<u32>; 3]>,
    roots: &[TmId],
    rows.get(id as usize).unwrap_or_else(|| {
    seal_ok(view.terms, ty, body).map_err(|e| in_def(name, "type", e))
    Sealed,
    sees: Sees,
    serial: u64,
    session: SessionToken,
    session: SessionToken,
    settled: u64,
    shared: Arc<crate::syntax::SharedTerms>,
    sig: DataSig,
    Sort(SortRef),
    st: &mut Store<'v>,
    statement: Statement,
    Symbol(TmId),
    task: TaskState,
    task_limits: Limits,
    terms.for_each_reachable_mostly_from(low, roots, |_, node| {
    terms: &Terms,
    terms: Terms,
    terms: Terms,
    token: SessionToken,
    token: SessionToken,
    ty: TmId,
    ty: TmId,
    Type(DataName),
    unfold_rank: u128,
    unfold_rank: u128,
    use crate::syntax::Tm;
    use crate::syntax::Tm;
    view: View<'_>,
    view: View<'_>,
    view: View<'_>,
    walk: impl for<'v> FnOnce(&mut Store<'v>) -> Result<(), Error>,
    walked(view, limits, |st| {
    Withheld,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    })
    });
    });
    });
    };
    };
    };
    };
    };
#[cfg(test)]
#[cold]
#[cold]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, Default)]
#[inline(never)]
#[repr(align(128))]
) -> Option<Error> {
) -> Result<(), Error> {
) -> Result<R, Error> {
) -> Result<Result<Trace, Trace>, Error> {
) -> Vec<ItemRef> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`docs/soundness-ledger.md` I1: one front door, atomic admission), with the doors like it.
//! `Globals` — a session's state and its doors (`docs/kernel/interface.md`).
//! a candidate to the kernel behind the session and publishes it immutably or not at all
//! The tables of admitted items, the term arena they are built in, and `add_definition`, which puts
///
///
///
///
///
/// # fn f(j: antt_terms::globals::Judged, s: antt_terms::globals::Statement) {
/// # }
/// ([`Globals::trust_report`]): names, by door.
/// (`docs/parallelism.md`, stage two: an item is ready to check when everything it mentions is
/// (`zero` of ℕ and of Bin): a term addresses a constructor by declaration and index, never
/// (A power of two, and no more than a `u64` has bits.)
/// (which can name items that do not exist). `own` is left out. A native literal mentions the
/// [`Globals::add_assumed_definition`] or [`Globals::add_sealed_definition`],
/// [`Globals::begin_checking`]'s refusal of a list that is not its items in the order prepared.
/// [`Globals::finish_checking`] consumes it and installs what was checked.
/// [`Globals::prepare_record`] makes one.
/// [`Worker::check`] is one task; on success the item's row is written under the
/// ```
/// ```compile_fail,E0451
/// `Arc`s — reference counts that every thread's readers also point at — so each such write
/// `name {α₁ … αₙ} : ty` with no body. Immutable once published, but for [`Globals::give_body`].
/// A closed judgment: what [`Globals::judge`] is asked, and what a [`Judged`] says. Its terms are
/// A data declaration whose signature terms are built, whose shape has been looked at and — if
/// A definition whose terms are built, whose block is closed and whose id is fixed,
/// A record declaration derived and frozen into its block, not yet checked (Phase A). Only
/// A session's state: every admitted definition, by `DefId` and by name, and the arena
/// A task ran past one of its limits — memory, stack, steps, toil, a table's row capacity — or the
/// A task under `limits`, for the duration of `f`. `Err`: it was refused past a limit, and its reads are in the error. Either way what it
/// already DERIVED and frozen into its block, not yet checked (Phase A). One that met a limit
/// An admitted (or prepared) item by its position in this session's tables: what a prepared
/// An admitted definition `name {α₁ … αₙ} : ty = body` — or, admitted through
/// and a board that lists the prepared items — everything a [`Worker`] reads,
/// and installs it.
/// begins ([`Terms::for_each_reachable_mostly_from`]); `u32::MAX` keeps every mark in the hash set.
/// binding or a published item.
/// board's mark, where later tasks read it. The caller (the driver's scheduler) promises that everything an item mentions is
/// by name, and the printer writes `X.c` where the bare name would be ambiguous. All other names are unique.
/// carries the refusal, which submitting it reports. Only [`Globals::prepare_data`] makes one.
/// comparing it read that declaration's interface; a literal whose
/// constructor name may denote several constructors: [`Globals::cons_named`].)
/// data declaration its extension's literals are bound to (`natives`): typing it, peeling it and
/// definition", "a constructor of `ℕ`", …: [`Named::describe`]).
/// Definitions that are published, some of them with their bodies owing ([`Globals::promise`]). Dropped, it is withdrawn: its names come free, and its rows never settle.
/// exactly what the item's terms reach, never the unreachable scratch its block may also hold
/// extension is unbound mentions nothing and is refused by the scope pass anyway. `low`: where the item's own block
/// For the scope pass on trust, which takes a step a node: what passed a check under a low step limit is not refused for its size.
/// Frees `name`, if `item` has it in `names`.
/// gives it per item ([`CheckOutcome`]); the one-shot doors and [`Globals::in_task`] through their `_with_cost` forms.
/// hand one out, so its id and block are the session's own; a load ([`Globals::begin_checking`]) checks
/// handle that began it installs nothing; its arena can be written (the checking tasks' snapshots cover what was prepared);
/// handles into one session's arena. They may mention that session's admitted items and the
/// has the measurement).
/// having it checked ([`Worker::check`]).
/// holding their terms (and any candidate terms a client is building).
/// installed on trust and native extensions ([`Globals::trust_report`]); no `unsafe` in the caller.
/// invalidates a cache line other threads are reading (`docs/parallelism.md`, stage two, landed,
/// It also lists what its task read of admitted items ([`Judged::reads`]), for a front end's cache.
/// It rests on what an admission rests on: the kernel behind the session; the session's assumed definitions, items
/// item's terms MENTION — its static dependencies, a superset of the items its check can read
/// Items that lead to no withheld definition. They never will: only a withheld one's mentions change.
/// Its task arena is emptied before each item ([`Terms::reset`]) rather than built and dropped per item.
/// let _ = antt_terms::globals::Judged { statement: s, ..j };
/// name, with the built-in prelude's handles: everything a task reads of the session besides the term arena. `Send + Sync` (asserted in `lib.rs`).
/// names none, it holds of what is left, which is all that its check could read.
/// not yet checked: the first half of [`Globals::add_definition`] (`docs/parallelism.md`, stage
/// Of a definition or a judgment.
/// One made inside a group that is then withdrawn ([`Globals::end_group`]), or promised and never installed, is a yes about the
/// One prepared item of any kind: what a two-phase driver holds between preparing a file and
/// One thread's means of checking the items of a load. It never waits for an item or for another task's work. Each
/// Only [`Globals::judge`] and [`Globals::judge_with`] make one: the fields are private. So code that must have
/// OWNED, so that it is `Send + Sync + 'static` and a driver may hand it (in an `Arc`) to threads
/// passes.
/// Phase B of a two-phase load, begun by [`Globals::begin_checking`]: a second handle on the
/// pretype and a term; for a proposition symbol the sort `𝔽`, which the door writes, and a cofibration.
/// proposition symbol ([`Globals::add_symbol`]) is held to the same grammar. Any other definition
/// published before its check starts.
/// published).
/// question's level parameters, and no variable.
/// Row `id`, which the caller knows to hold an item: it has the id from a name table, a native
/// session as it stood. If its statement names a withdrawn item, it names nothing any more. If it
/// session's tables, a handle on its shared term arena (everything prepared is published in it),
/// sets ([`Globals::writing_names`]). Compare handles, or print with names of your own keeping.
/// term arena past its capacity.
/// term in the session that judged ([`Judged::is_of`]); there it names the same term for as long as
/// that outlive the load, taking it back when they are done with it. While it exists the
/// The error every front door gives a name that is taken, `held_by` saying by what ("a
/// The items mentioned by the terms reachable from `roots` —
/// the kernel's word asks for a `Judged` in its signatures. To write one by hand does not compile:
/// The kernel's yes to a [`Statement`], worth what an admission into the same session is worth.
/// The point is not the allocation: an arena per item clones and drops the shared tables'
/// The reads on which the kernel's yes to `asked` rests, or as `Err` those on which it rests that two sides differ.
/// the session lives. How that term is printed is up to the session's name writer, which the caller
/// The session's names, divided by their hashes, so that hands seldom wait for each other.
/// The session's tables: every admitted definition, data declaration and record, by id and by
/// the shape and the session's limits allow it — whose sorts, constructors and eliminators are
/// The shape rule for a sealed constant ([`Globals::add_sealed_definition`]): its type is, as
/// The statement is handles, and nothing printed from it is the kernel's word. A handle names its
/// The walk of a definition's type and of what it holds.
/// took is in `cost`.
/// true when every symbol is read as ⊤, and `u` is then a total element of `A`. The bound of a
/// two, Phase A). Only [`Globals::prepare_definition`] and the four calls like it
/// What [`Shelves::write`] holds, and whether the thread was unwinding by then.
/// What a data-declared TYPE name denotes: a sort of a data declaration, or a record. (A
/// What a hand has made of a promise ([`Globals::done`]).
/// What a prepared item of any kind carries ([`Globals::header`]).
/// What a session admitted other than by its kernel's check of a body against a type
/// What a walk for the words of a refusal finds.
/// What an extension's code answered in one item's check ([`TrustReport::native_answers`]).
/// What bears a name (`docs/kernel/signatures.md`, "Names"). Constructors of different declarations may share one
/// What checking one item came to ([`Worker::check`]).
/// What one hand has admitted and not yet published, or what a [`Promise`] has published. What it holds when it is dropped nobody sees again.
/// What one task took. Of a check, the kernel behind reports it ([`crate::behind::Answer::cost`]). The parallel checker
/// What stands behind a definition's name when it is unfolded.
/// What the walk asks of an entry's type and of the term that it holds beside it: a type or a
/// Whether `def` came in by its checked type, and its body is still to come.
/// written, `A [ψ ↦ u]` with `ψ` built from proposition symbols, `⊤` and `∧` alone. So `ψ` becomes
const POISONED: &str = "a panic left this session's tables half changed, so it admits nothing more: report the first panic";
const SHELVES: usize = 16;
fn behind(
fn duplicate_error(name: &str, held_by: &str) -> Error {
fn for_a_walk(limits: Limits) -> Limits {
fn forget(names: &mut Names, (name, its): (&str, Named), item: ItemRef) {
fn held<T>(rows: Table<'_, T>, id: u32) -> &T {
fn in_def(name: &str, part: &str, e: Error) -> Error {
fn in_scope<'v>(
fn listed_out_of_place(p: &PreparedItem, before: Bound) -> ! {
fn mentions_in(
fn out_of_scope(view: View<'_>, limits: Limits, asked: Asked<'_>) -> Option<Error> {
fn owes(def: &Def) -> bool {
fn places(body: DefBody) -> (Place, Place) {
fn run_task_in<R>(
fn seal_ok(ts: &Terms, ty: TmId, body: DefBody) -> Result<(), Error> {
fn walked(
impl Checking {
impl DefBody {
impl Drop for Held {
impl Drop for Naming<'_> {
impl Globals {
impl Held {
impl Judged {
impl Kept {
impl Named {
impl Naming<'_> {
impl PreparedData {
impl PreparedData {
impl PreparedDef {
impl PreparedDef {
impl PreparedItem {
impl PreparedRecord {
impl PreparedRecord {
impl Shelves {
impl Tables {
impl TrustReport {
impl Worker<'_> {
mod tests;
pub enum DataName {
pub enum DefBody {
pub enum ItemRef {
pub enum PreparedItem {
pub enum Statement {
pub fn limit_error(limit: ResourceLimitExceeded) -> Error {
pub struct Checking {
pub struct CheckOutcome {
pub struct Def {
pub struct Globals {
pub struct Judged {
pub struct Kept(Promise, Held);
pub struct NativeAnswers {
pub struct PreparedData {
pub struct PreparedDef {
pub struct PreparedRecord {
pub struct Promise(Held);
pub struct TaskCost {
pub struct TrustReport {
pub struct Worker<'g> {
pub(crate) enum Named {
pub(crate) struct Held {
pub(crate) struct Tables {
struct Header {
struct Naming<'t>(
struct Shelf(RwLock<Names>);
struct Shelves {
type Closed = BTreeSet<ItemRef>;
type Names = BTreeMap<Arc<str>, Named>;
use crate::behind::{Asked, Behind, Said};
use crate::data::{DataDecl, DataSig, NotDerived};
use crate::error::{Error, ErrorKind};
use crate::eval::Ev;
use crate::published::{Board, Bound, IDS_END, Items, Rows, Sees, Showing, Table, View};
use crate::published::{NOBODY, PROMISED, SETTLED};
use crate::record::{RecordDecl, RecordSig};
use crate::scope::{Place, Vars};
use crate::stack::StackBudget;
use crate::store::Tables as _;
use crate::store::{FixedState, Limits, ResourceLimitExceeded};
use crate::syntax::{Block, ConRef, DataId, DefId, RecordId, SortRef, Terms, TmId};
use crate::trace::{TaskState, Trace};
use crate::trust::{Admission, TrustedAdmission};
use crate::value::Store;
use crate::value::{SessionId, SessionToken};
use std::cell::Cell;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::BuildHasher;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, RwLock, RwLockReadGuard, RwLockWriteGuard};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
