



































































                                && tc.builds(c, ty) =>
                            (tc.m.proj(p, label), tc.m.proj(t, label)),
                            [p, t].map(|ty| tc.m.entry_type(ty, FIELDS, k, |_, j| earlier[j]));
                            [tc.m.field_type(ours, p, k), tc.m.field_type(its, t, k)],
                            if let ty = tc.m.force(ty)
                            self.not_evaluated.get_or_insert(con);
                            Ty::Of(tc.m.entry_type(ty, k, j, |_, i| all.get(i)))
                        && let Some(part) = self.lowered(tc, part.0)
                        (1..=it.frames.len()).contains(&layers) && it.head.tag() != Tag::Call
                        );
                        .0,
                        .collect()
                        .find(|b| reads[fit[j].0][b.0] == reads[b.0][fit[j].0])?
                        .find(|it| !has_one_element(tc, self.cx, it.1))
                        .into_iter()
                        .iter()
                        .iter()
                        .labels(it.2)
                        .map(|&label| tc.m.proj(v, label))
                        _ => Ty::Unknown,
                        both.shown,
                        both.twice,
                        both.under_a_binder,
                        bound(tc, &mut self.cx, dom)
                        break None;
                        continue 'clauses;
                        earlier.push(self.binder(tc, (t, k as u32, Ty::Type), its));
                        if matches!(tc.m.view(ty), View::Data(d, ..) if self.listed.iter().any(|it| tc.m.con_ref(it.0).data == d))
                        lacks = part.or(lacks);
                        let (both, at) = (
                        let [ours, its] =
                        let before = tc.cut(it, k);
                        let part = tc.m.elim_part(tc.m.part(it, 1), Some(tc.m.aux(it)));
                        let ty = tc.m.force(ty);
                        let ty = tc.m.type_of(before);
                        lies &= self.lies_in(tc, part, to.of)?;
                        m.seen.or(&both.seen),
                        refused.get_or_insert(no);
                        self.fits(tc, m, (ours, its), TYPES)
                        self.fits(tc, m, both, at.map(Ty::Of))
                        tc.m.apps(part, tc.m.parts(it).from(2).iter())
                        tc.m.conv_ty(depth, its, ty) && tc.m.conv(depth, ty, it, v)
                        Ty::Of(ty)
                        typed(tc.m.along(ty, antt_values::Run::EMPTY, true))
                        Vec::from_iter((0..n).map(|_| bound(tc, &mut self.cx, Val::INTERVAL)));
                        {
                        {
                        }
                        }
                    && (0..fields.len()).all(|k| {
                    && matches!(frames.first(), None | Some(Frame::Elim(_)));
                    && self.fits(tc, m, (a.0, b.0), at)
                    && self.fits(tc, m, (a.1, b.1), at)
                    && stuck.is_some_and(|it| it.0 == from && it.1.is_empty()) =>
                    && tc.m.kind_of(dom) != Some(Kind::ProofSort)
                    && tc.m.type_of(head).some().is_some_and(|its| {
                    && tc.term_pi(ours).is_some() == tc.term_pi(its).is_some() =>
                    (m.shown, m.twice, m.seen, m.under_a_binder) = (
                    (tc.m.app(p, x), tc.m.app(t, x)),
                    (tc.m.app(w, x), tc.m.pi_cod(at, x))
                    (tc.m.ext_app(p, dims, ours), tc.m.ext_app(t, dims, its)),
                    (tc.m.ext_app(w, dims, at), tc.m.family(at, dims))
                    )
                    ..m.clone()
                    .all(|(k, &label)| {
                    .all(|it| it.2.is_some() || self.constant(tc, it.0).map(|x| it.0 = x).is_some())
                    .all(|it| it.2.is_some() || self.is_canonical(tc, it.0))
                    .enumerate()
                    .extend((!self.not_used.contains(&con)).then_some(con)),
                    .is_some_and(|it| it.1.iter().skip(1).any(|f| matches!(f, Frame::Elim(_))));
                    .iter()
                    .iter_mut()
                    .labels(a.2)
                    .m
                    .not_used
                    .terms
                    .then(|| tc.m.conv(depth, its, a, b))
                    // (it stands only if no later field gives the clause up)
                    [(ours, xs), (its, ys)].map(|(ty, all)| typed(tc.m.along(ty, all.to(k), true)));
                    [tc.m.family(ours, dims), tc.m.family(its, dims)],
                    [tc.m.pi_cod(ours, x), tc.m.pi_cod(its, x)],
                    _ => tc.m.force(wanted).as_universe().is_some(),
                    break it.map(|it| tc.cut(&it, it.frames.len() - layers));
                    clause.by = by;
                    clauses.push(clause);
                    constants.push(con)
                    continue 'clauses;
                    continue;
                    else {
                    ends_in_one_type(tc, self.cx, p),
                    ends_in_one_type(tc, self.cx, t),
                    Err(no) => {
                    Err(why) if taken_apart => listed_in_vain = Some(why),
                    fields.push(bound(tc, &mut self.cx, types[types.len() - 1]));
                    fit[..j]
                    fit[j].0,
                    fitted: Map::default(),
                    for (&ty, _) in types.iter().zip(&by).filter(|it| it.1.is_none()) {
                    goes_into_all: true,
                    if let Some((to, _)) = self.folds[by].clauses[n].by[j]
                    it
                    let [c, d] = [x, y].map(|it| {
                    let all = Vec::from_iter(fields.iter().enumerate().map(typed));
                    let at = [&ours, &its].map(|it| {
                    let at = [(at[0], ours), (at[1], its)].map(|(ty, all)| match ty {
                    let both = (tc.m.pi_cod(p, x), tc.m.pi_cod(t, x));
                    let dims =
                    let dims = tc.m.run_of(&dims);
                    let dom = tc.m.pi_dom(at);
                    let fold = known.map_or_else(|| self.fold(tc, call), Ok)?;
                    let it = tc.spine(w).filter(|it| {
                    let Some(it) = all
                    let t = r.written.of(tc, r.cx, (at, call.of), how);
                    let typed = |(k, field)| (field, tc.m.field_type(at, w, k));
                    let x = bound(tc, &mut self.cx, dom);
                    let x = self.binder(tc, (t, 0, Ty::Type), b.0);
                    m.under_a_binder = true;
                    Ok(Err(part)) => {
                    Ok(Ok(field)) => field,
                    return false;
                    return Val::STAR;
                    seen: BitSet::NONE,
                    self.fits(tc, m, (ours.get(j), its.get(j)), at)
                    self.fits(tc, m, (x, y), at)
                    self.fits(tc, m, both, TYPES)
                    self.folds[by].clauses[n].by[j] = Some((call, Some(fold)));
                    self.read(tc, fold, part)
                    tc.eliminator(x) == tc.eliminator(y) && self.constants(tc, m, c, d)
                    tc.m.parts(x).from(1).same(tc.m.parts(y).from(1))
                    tc.m.terms
                    times(tc, (t, 0), &mut Map::default()) == 1 && !r.names(tc, t, &levels)
                    Ty::Of(its) => tc.m.conv_ty(self.cx.depth as usize, its, wanted),
                    types.push(former.field(tc, &fields));
                    values => atoms = Some((con, types[0], values?)),
                    Vec::from_iter((0..n).map(|j| self.binder(tc, (t, j, at[1]), Val::INTERVAL)));
                    {
                    }
                    }
                    }
                    }
                    })
                    })
                    });
                    });
                    });
                    });
                    });
                    };
                && shown
                && tc
                &[]
                &names[..]
                (
                (
                ("computed", computed.flatten().map_or(Part::Absent, clipped)),
                ("not_used", Part::List(named(tc, &r.not_used))),
                ("taken", Part::List(taken)),
                (&Frame::App(x), &Frame::App(y)) => {
                (&Frame::Elim(x), &Frame::Elim(y)) => {
                (&Frame::ExtApp(x), &Frame::ExtApp(y)) => {
                (0..ours.len()).all(|j| {
                (self.at(tc, call, e), types)
                (self.folds[by].clauses[n].former.clone(), Vec::new(), None);
                (View::ExtLam(_), View::Ext(n, ..)) => {
                (View::Lam(..) | View::Function, View::Pi(..)) if is_an_introduction(tc, w) => {
                (View::Rec(_, fields), View::RecTy(..) | View::Record(..)) => {
                (x, y) => x == y,
                )
                )
                ) =>
                ))
                *outside = Some("HasAPrivateField");
                ..call
                .any(|how| {
                .count()
                .filter(|&&b| self.folds[by].reads[it.0][b])
                .filter(|&t| !self.names(tc, t, &levels))
                .filter(|it| tc.m.conv_ty(self.cx.depth as usize, it.1, call.of))
                .into_iter()
                .map_or(called == call, |(a, b)| self.stuck_alike(tc, [a, b]));
                .pop()
                .then_some(Some((call, None)))
                .unwrap_or(Part::Absent),
                .zip(call)
                // (a call that goes on to take a value apart may look up no value of its own type)
                [a, b, ..] => self.meet(tc, t, [a, b]),
                _ => {
                atoms.extend((n == atoms.len()).then_some(t));
                BitSet::NONE
                break;
                break;
                by: Vec::new(),
                c.2 == d.2 && self.constants(tc, m, c.0, d.0)
                continue;
                continue;
                entry.whole,
                Err(no)
                f == g
                false => self.cx = cx,
                fields.push(match field {
                fit.extend(lies.then_some((n, shown)));
                fit.push((n, shown));
                for (j, part) in shown.iter().enumerate().filter(|it| it.1.1 == Ty::Type) {
                for _ in &former.recursive {
                former,
                from,
                given.pop();
                head.neutral()
                if !match its {
                if known(tc, &given[given.len() - 1..]).is_some() =>
                if let (Some(Ok(a)), Some(Ok(b))) = (
                if let dom = tc.m.pi_dom(its)
                if self.cx.depth - self.base.depth > MOST_FIELDS {
                if stuck.is_some() || by.is_none() {
                it.0.into_iter()
                let (dom, handed) = (former.field(tc, &fields), self.folds[by].clauses[n].by[j]);
                let (head, depth) = (tc.m.force(it), outer.depth as usize);
                let (mut fields, mut types) = (Vec::new(), Vec::new());
                let (p, q) = (r.at(tc, a, x), r.at(tc, b, x));
                let (written, it) = (tc.m.quote(cx, it), tc.m.force(it));
                let at =
                let at = [Ty::Of(a.2), Ty::Of(b.2)];
                let atoms = self.lists[list].as_mut().expect("made with the fold");
                let dims =
                let dims = tc.m.run_of(&dims);
                let e = tc.m.con_value(con, &fields);
                let field = handed.map_or(Ok(Ok(part)), |(call, known)| {
                let field = tc.m.eval_with(at, &parts, field);
                let k = tc.m.con_ref(c).at;
                let lowered = self.lowered(tc, goal);
                let mut earlier = Vec::new();
                let mut lies = true;
                let n = known(tc, atoms).unwrap_or(atoms.len());
                let Some((_, its)) = tc.m.as_con(t).filter(|it| it.0 == c) else {
                let taken_apart = stuck_on(tc, call.call)
                let ty = tc.m.force(ty);
                let ty = tc.m.type_of(v);
                let value = tc.m.put(value, &mut puts, &mut Default::default());
                let wanted = handed.map_or(dom, |it| it.0.of);
                let x = self.binder(tc, (t, 0, at[1]), dom);
                list_of(tc, lists, &both),
                listed.push((c, entry.text, entry.at));
                m.shown[field] = Some((t, at[1], call));
                m.twice
                m.under_a_binder = true;
                match self.atoms(tc, call, (con, types[0])) {
                Match {
                matches!(tc.m.node(written), Node::App(..)) && is_an_introduction(tc, it)
                named = [t, of];
                named.push(l);
                None => self
                None if clause.former.recursive == [false]
                numeral(tc, types[0], 0).ok_or_else(|| no_constructor_for_atoms(entry, at))?;
                of: self.freed(tc, call.of, clause.from..self.cx.depth)?,
                Ok(())
                Ok(atom_number(tc, (*atom, *index), given.len() - 1))
                Ok(atom_number(tc, (atom, index), n))
                Ok(Values::For(list))
                Part::Absent
                Part::Val(cx, it.call.on)
                parts.push(self.opens(tc, field, paths, outside));
                paths.push((self.contracted(tc, call, of), t));
                Puts::default(),
                ref one => Ok(Ok(tc.m.con_value(one[0], &[t]))),
                return at[1] != Ty::Unknown
                return converts;
                return fits;
                return self.outside("NoList", Some(of_type));
                self.by_eta(tc, m, (p, t), at)
                self.by_frames(tc, m, p, t) || self.convert(tc, [p, t], at) == Some(true)
                self.cx,
                self.data.push((self.cx.depth, lowered.unwrap_or(goal)));
                self.fits(tc, m, (a.0, b.0), TYPES) && {
                self.fits(tc, m, (a.2, b.2), TYPES)
                self.fits(tc, m, (xs.get(k), ys.get(k)), at)
                self.outside("CountsOtherwise", Some(of_type))
                Some((
                Some(by) => {
                tc.m.con_ref(it.0).data != d || tc.m.con_of(it.0).2.sort != con.sort
                tc.m.conv(depth + 1, a.of, p, q)
                tc.m.conv(depth + 2, lists.1, value, x)
                tc.m.conv_ty(depth, ours, its)
                tc.m.record_fields(ty).map(|it| {
                tc.m.value_at(self.cx, level),
                tc.tree.at(entry.whole),
                true => {
                value,
                View::Con(..) | View::Nat(_) | View::Big | View::Char(_) | View::Str,
                View::Con(c, ours),
                work.push(tc.m.type_at(cx, l));
                {
                |tc: &mut Tc| tc.within(steps, |tc| self.fits(tc, &mut both, (p, t), at));
                || opens[1] && (p.neutral() || function(p) && function(t)) =>
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } {
                })
                })
                })
                });
                });
                },
                };
            "no_atoms_of",
            "not_evaluated",
            "reify-goal-is-outside-its-fragment",
            "reify-nothing-reads-a-term",
            "reify-path-does-not-hold",
            "reify-took-as-atoms",
            "reify-two-clauses-read-a-term",
            && (0..xs.len()).all(|k| {
            && (ours.frames.iter().zip(&its.frames).enumerate()).all(|(k, pair)| match pair {
            && let Some(fits) = self.shows_nothing(tc, m, (p, t), at)
            && let Some(n) = known(tc, &given[..given.len() - 1])
            && let Some(t) = self.constant(tc, t)
            && matches!(at[1], Ty::Of(ty) if has_one_element(tc, self.cx, ty))
            && on_a_field.as_ref().is_none_or(|it| !it.1.is_empty())
            && self.at_a_variable(tc, a.on, |r, tc, x| {
            && self.names_no_field(tc, m, p)
            && self.stuck_alike(tc, heads)
            && tc.m.conv_ty(depth, a.of, b.of)
            && tc.m.force(of).as_universe().is_some();
            && tc.m.levels_at(c) == tc.m.levels_at(d)
            (
            (&Some((atom, index, Values::For(list))), Some(t)) => {
            (0..fit.len()).find_map(|j| {
            (_, t) => Err(lacks.or(t.map(|t| (t, by)))),
            (before, number) = (Some(value), tc.m.con_value(next.con, &[number]));
            (m.seen, m.twice) = (m.seen.or(seen), m.twice.or(seen));
            (None, _) if self.folds[by].listed_in_vain.is_some() => Err(lacks),
            (recurs || self.is_a_fold(tc, call, later.end..later.end + 1))
            (self.cx.depth, bound(tc, &mut self.cx, atom.1), None);
            (Some((atom, index, Values::Given(given))), _)
            (Vec::new(), Vec::new(), None, None);
            (View::Ext(..), View::Ext(..))
            (View::Ext(n, ..), View::Ext(k, ..)) if n == k => {
            (View::Pi(..), View::Pi(..))
            (View::RecTy(f, fields), View::RecTy(g, _)) => {
            ) => {
            ));
            );
            );
            *outside = Some("NamesAField");
            .0;
            .collect();
            .entry(key)
            .find(|&n| self.one_function(tc, call, self.folds[n].call))
            .find(|it| it.recursive == [true]);
            .flatten()
            .into_iter()
            .is_none_or(|it| it.0 < clause.from)
            .is_some_and(|it| it.sort == sort && it.doms == 0)
            .iter()
            .kids(at.0)
            .lowered(tc, t)
            .map(|(part, more)| times(tc, (part, at.1 + more), known))
            .map(|by| clauses.iter().map(|it| read(by, it)).collect())
            .map_or(Part::Absent, |t| Part::Val(self.base, t));
            .mentions(t, self.cx.depth - levels.end, self.cx.depth - levels.start)
            .min(2);
            .opened
            .or_else(|| without(How::From(levels.start)).and_then(|_| without(How::From(0))))?;
            .or_insert_with(|| bound(tc, &mut self.cx, ty))
            .rev()
            .shows(tc, (clause.from, types.len(), clause.value), again, its.of)?
            .sum::<u32>()
            .then_some(())?;
            .then_some(())?;
            .with("both", Part::List(named(tc, &both)))
            .with("term", term))
            // (the call names no variable of the clause but its own argument)
            // (the type of `p` may name a field, and so it may show one after all)
            // (told only if nothing else finds fault with the call)
            // (two parts under two binders are alike only if they name neither)
            [How::Folded, How::From(levels.start)]
            [Ty::Of(ours), Ty::Of(its)] => {
            [Ty::Type, Ty::Type] => Some(tc.m.conv_ty(depth, a, b)),
            ],
            _ => None,
            _ => None,
            _ => return self.convert(tc, [p, t], at) == Some(true),
            _ => self.convert(tc, [p, t], at) == Some(true),
            _ if let (Some(a), Some(b)) = (tc.term_pi(p), tc.term_pi(t)) => {
            _ if let (Some(c), Some(d)) = (tc.constant(p), tc.constant(t)) => {
            _ if let Some(&known) = self.canonical.get(&v) => return known,
            _ if opens[0] && (t.neutral() || p.tag() == t.tag())
            _ if p.neutral() && t.neutral() => {
            _ if v.neutral() => {
            all.iter()
            atoms,
            atoms.map(|all| Part::List(all.into_iter().map(|it| Part::Val(cx, it)).collect())),
            call,
            call,
            Class::CallIllFormed,
            Class::CallIllFormed,
            Class::NothingFound,
            Class::NothingFound,
            clauses,
            computed.into_iter().find(|&it: &Val| {
            con: ConId(con),
            constants,
            continue;
            cx,
            earlier[j]
            else {
            else {
            Err(None) => return r.outside("NamesAField", None),
            Err(Some(part)) => lacks.get_or_insert(part).0,
            fitted: Map::default(),
            for &field in fields {
            for (j, (part, its, _)) in shown.into_iter().enumerate() {
            for (n, shown) in std::mem::take(&mut fit) {
            formers(tc, ty)?;
            found.next().expect("one for each field that is data"),
            from,
            given.push(self.at(tc, call, e));
            goal,
            goes_into_all: false,
            if !named.contains(&l) && matches!(tc.m.entry_at(cx, l), Entry::Var | Entry::Let) {
            if (0..shown.len()).all(|j| !twice.has(j) || self.lowered(tc, shown[j].0).is_some())
            if before.is_some_and(|it| tc.m.conv(self.cx.depth as usize, call.of, it, value)) {
            if con.dims == 0 && matches!(info.recs[..], [None]) && listed.iter().all(another) {
            if fits.is_some() {
            if it.atoms.is_none() {
            if let (Is::Name(names), false) = (&entry.is, entry.back) {
            if let Some(&(_, entry, at)) = self.listed.iter().find(|it| it.0 == con) {
            if let Some(converts) = tc.within(steps, |tc| self.convert(tc, [p, t], at)) {
            if let Some(Err(_)) = no.open {
            if m.under_a_binder {
            if matches!(tc.m.view(head), View::Record(r, ..) if (0..fields.len() as u32).any(|k| tc.field_hidden(r, k)))
            if stuck_on(tc, value).is_none_or(|it| it.0 != level) {
            it.tag() == Tag::Lam
            layers += 1;
            let (con, from) = (former.con, self.cx.depth);
            let (cx, mut both) = (
            let (d, _, con, info) = tc.m.con_of(c);
            let (former, mut fields, mut refused) =
            let (later, call) = (clause.from..self.cx.depth, Call::of(tc, ty, call)?);
            let (level, of_type) = self.data[list];
            let (second, depth) = (self.at(tc, call, second), self.cx.depth as usize);
            let (two, x, mut puts) = (
            let (w, at) = (tc.m.force(part.0), tc.m.force(part.1));
            let [(value, types), (again, _)] = [(); 2].map(|()| {
            let another = |it: &(ConId, _, _)| {
            let at = r.at(tc, call, x);
            let both = [0, 1].map(|k| tc.m.var(depth + k, lists.1));
            let by = self.handed_on(tc, &clause, &types, again, call);
            let call = (!frames.is_empty()).then_some(p);
            let call = Call {
            let call = Call::of(tc, ty, call)?;
            let call = self.at(tc, call, x);
            let call = self.freed(tc, call, later.clone())?;
            let calls = called
            let counts = [given[0], second].into_iter().zip(both).all(|(value, x)| {
            let e = atom_number(tc, atom, given.len());
            let e = tc.m.con_value(atom.0, &[number]);
            let field = level.checked_sub(m.from)? as usize;
            let field = tc.m.eval_with(at, &values, field);
            let fits = crate::tc::not_too_deep(tc, |tc| tc, into_both).flatten();
            let into_both =
            let it = &self.folds[by].clauses[n];
            let mut clause = Clause {
            let mut parts = Vec::new();
            let opened = std::mem::take(&mut self.opened);
            let reads = &r.folds[by].reads;
            let recurs = replayed(tc, its.call, x) == call.call;
            let second = atom_number(tc, atom, 1);
            let shown = self.shows(tc, (by.from, by.by.len(), by.value), it.value, call.of);
            let Some((mut shown, twice)) = self.shows(tc, (it.from, it.by.len(), it.value), t, of)
            let Some((there, was, called)) = met else {
            let Some(c) = tc.constructor(name) else {
            let Some(call) = call else { return Some(None) };
            let Some(lists) = nil_and_cons(tc, of_type)
            let stuck = stuck_on(tc, value).filter(|it| it.0 >= self.base.depth);
            let t = tc.reading(self.cx, p);
            let ty = self.lowered(tc, ty)?;
            let value = self.at(tc, call, e);
            let x = bound(tc, &mut self.cx, ty);
            listed.len(),
            listed_in_vain,
            lowered => lowered,
            m.fitted.insert(key, m.seen.clone());
            m.seen.add(field);
            m.shown.into_iter().collect::<Option<_>>()?,
            m.twice.add(field);
            match by {
            match fits.is_some() && !both.seen.is_empty() {
            named(tc, r.not_evaluated.as_slice())
            None => {
            of,
            of: tc.m.type_of(call).some()?,
            Ok(read) => read,
            on,
            p = self.contracted(tc, p, ty);
            p = tc.m.force(p);
            part = match (tc.m.view(w), tc.m.view(at)) {
            parts.push(built(tc, field, found)?);
            puts.add(tc.m, x, two);
            read: Map::default(),
            reads,
            recursive: info.recs.iter().map(again).collect(),
            Refusal::NoProofFound,
            Refusal::NoProofFound,
            Refusal::TacticRefused,
            Refusal::TacticRefused,
            return a.2 == b.2
            return Err(no_constructor_for_atoms(
            return Err(why);
            return false;
            return false;
            return fits;
            return if counts {
            return match self.folds[by].constants[..] {
            return Ok(had);
            return Ok(Ok(atom_number(tc, (*atom, *index), n)));
            return r.outside("NamesItsExpressionAgain", None);
            return r.outside("NoPlainData", Some(ty));
            return r.outside("NothingTells", Some(r.data[at].1));
            return r.outside("TwoPathsTell", Some(ty));
            return read.clone();
            return refused.map_or_else(|| Ok(Ok(tc.m.con_value(former.con, &fields))), Err);
            return self.convert(tc, [there, t], [was, at[1]]) == Some(true) && calls;
            return self.meet(tc, t, [a, b].map(|n| self.folds[by].clauses[n].former.con));
            return Some(v);
            return tc.m.record_value(labels, &parts);
            return true;
            return true;
            seen: BitSet::NONE,
            self.at,
            self.at,
            self.lists[list].get_or_insert_default();
            self.opened = opened;
            shown.is_some_and(|it| {
            shown: vec![None; fields],
            Some((field, frames, *m.shown.get(field)?))
            Some(Err(())) => *outside = Some("LineVaries"),
            Some(Ok((call, t, of))) => {
            Some(self.written.of(tc, self.cx, (v, Val::NONE), how))
            Some(t) if found_for && !self.lies_in(tc, t, of)? => None,
            steps *= 4;
            t.is_some_and(|t| !self.names(tc, t, &(m.from..m.from + m.shown.len() as u32)))
            tc.at,
            tc.at,
            tc.at,
            their_types_are_known(tc, t)?;
            tw = self.contracted(tc, tw, ty);
            tw = tc.m.force(tw);
            twice: BitSet::NONE,
            under_a_binder: false,
            values.push(tc.m.later_in(cx.env, parts[parts.len() - 1]));
            vec![
            View::Con(_, all) | View::Rec(_, all) => Some(all.to_vec()),
            View::Nat(_) | View::Big | View::Char(_) | View::Str => return true,
            View::Var(level) if level >= self.base.depth => return true,
            {
            {
            {
            {
            {
            {
            |&it: &Val| {
            |tc: &mut Tc, atoms: &[Val]| atoms.iter().position(|&it| tc.m.conv(depth, of, it, t));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            })
            })
            })
            })
            })
            })
            });
            });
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
        !self.written.may_name(tc, p, m.from) || {
        "reify-no-constructor-for-atoms",
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        'clauses: for (n, shown) in fit {
        (from, fields, value): (u32, usize, Val),
        (p, t): (Val, Val),
        )
        )
        )
        )
        ))
        ))
        )),
        );
        );
        );
        );
        *self
        .about(open))
        .collect()
        .collect(),
        .collect::<Vec<_>>()
        .cons
        .enumerate()
        .filter(|it| found[it.0].is_none())
        .filter_map(|&c| tc.item_of(c).map(Part::Item))
        .into_iter()
        .iter()
        .with(
        .with("look_up_is_shut", Part::Flag(r.look_up_is_shut)));
        .with("not_used", Part::List(named(tc, &r.not_used)))
        .with("path", Part::Val(cx, path))
        .with("refusal", Part::Open(Part::Val(tc.cx, ty).into(), what))
        .with("term", Part::Val(cx, term));
        .with("why", why))
        .zip(&data.info().cons)
        .zip(data.first_con.0..))
        // (a clause that hands a type to an evaluator of another universe does not fit: asked only if two clauses meet)
        // (at a type with one element a call shows nothing of its parts)
        // (no call waits for a level alone)
        // (one by one, until the look-up does not wait on the rest of the number, or is as it was at the number before)
        // (so the run for words makes the call again)
        // (the most special first: it reads the fewest of the others)
        [nil.con, cons.con],
        again: Val,
        at,
        at: [Ty; 2],
        at: tc.at,
        base: cx,
        bound(tc, &mut self.cx, goal)
        canonical: Map::default(),
        Class::EntryUnusable,
        Class::NotDeterminedYet,
        clause: &Clause,
        code,
        computed.extend(atoms.iter().flatten());
        cons.field(tc, &[empty][..usize::from(cons.recursive[0])]),
        cons.recursive[0],
        const TYPES: [Ty; 2] = [Ty::Type; 2];
        cx,
        data: Vec::new(),
        Err(())
        Err(no
        Err(No::new(
        fit.sort_by_key(|it| {
        fits
        folds: Vec::new(),
        for &field in fields {
        for former in formers(tc, call.on).expect("asked") {
        for l in Vec::from_iter(tc.m.free(t, false).map(|x| cx.depth - 1 - x)) {
        for n in 0..self.folds[by].clauses.len() {
        for name in names {
        found[at] = Some(list_of(tc, lists, atoms.as_deref().unwrap_or_default()));
        found[at] = Some(match r.read(tc, by, t)? {
        goal: Val,
        if !lies {
        if !m.goes_into_all
        if !r.is_a_fold(tc, call, level..level + 1) {
        if !self.folds[by].constants.is_empty()
        if fits {
        if found[at].is_some() {
        if let (Some(a), Some(b)) = (tc.m.record_fields(ours), tc.m.record_fields(its)) {
        if let (true, Ty::Of(ty)) = (is_an_introduction(tc, p), at[0]) {
        if let (true, Ty::Of(ty)) = (p.neutral() && is_an_introduction(tc, tw), at[1]) {
        if let Some((a, b)) = meeting(self, &fit) {
        if let Some((at, fields, labels)) = tc.m.record_fields(head) {
        if let Some((atom, index, Values::Given(given))) = &self.folds[by].atoms
        if let Some((field, frames, met)) = on_a_field {
        if let Some(had) = (0..self.folds.len())
        if let Some(list) = self.field(tc, given[0]) {
        if let Some(read) = self.folds[by].read.get(&key) {
        if let Some(seen) = m.fitted.get(&key) {
        if let Some(why) = r.folds[by].listed_in_vain.take() {
        if levels.is_empty() || !self.written.may_name(tc, v, levels.start) {
        if listed.len() == had {
        if meeting(self, &fit).is_some() {
        if outside.is_none() && named.iter().any(|&it| self.lowered(tc, it).is_none()) {
        if p.neutral()
        is
        it
        it.as_ref()
        it.filter(is).unwrap_or(v)
        its: Call,
        known.or_else(|no| {
        let ((ours, xs), (its, ys)) = (tc.m.function(c), tc.m.function(d));
        let (both, at) = match (tc.m.view(ours), tc.m.view(its)) {
        let (had, names) = (
        let (level, mut number, mut before) =
        let (level, ty) = r.data[at];
        let (mut clauses, mut constants, mut atoms, mut listed_in_vain) =
        let (mut p, mut tw) = (tc.m.force(p), tc.m.force(t));
        let (mut parts, mut values) = (Vec::new(), Vec::new());
        let (of, depth) = (self.folds[by].call.of, self.cx.depth as usize);
        let (opens, function) = ([p, t].map(|it| is_an_introduction(tc, it)), |it: Val| {
        let (ours, its) = (tc.m.force(ours), tc.m.force(its));
        let (outer, mut part, mut layers) = (self.cx, (v, ty), 0);
        let (Some(ours), Some(its)) = (tc.spine(p), tc.spine(t)) else {
        let [Ty::Of(ours), Ty::Of(its)] = at else {
        let all = Vec::from_iter(fit.iter().map(|it| it.0));
        let around = std::mem::take(&mut m.seen);
        let at = both.map(|it| typed(tc.m.type_of(it)));
        let by = r.fold(tc, call)?;
        let call = tc.m.force(call);
        let clipped = |it| Part::Clipped(Part::Val(cx, it).into(), 80);
        let computed = tc.for_a_note(TO_LOOK_AT_THE_ATOMS, |tc| {
        let depth = self.cx.depth as usize;
        let depth = self.cx.depth as usize;
        let doing = std::mem::replace(&mut tc.doing, Part::Word("reify-reading-off-values"));
        let first = atom_number(tc, atom, 0);
        let fits = self.by_forms(tc, m, (p, tw), at);
        let found_for = matches!(self.folds[by].atoms, Some((.., Values::For(_))))
        let head = tc.m.force(goal);
        let heads = [&ours, &its].map(|it| tc.cut(it, 0));
        let is =
        let is = parts.is_some_and(|all| all.into_iter().all(|x| self.is_canonical(tc, x)));
        let it = &r.folds[by];
        let it = it.and_then(|it| self.freed(tc, it, outer.depth..self.cx.depth));
        let it = loop {
        let it = work(self, tc, x);
        let key = (p, tw, at[1]);
        let key = tc.m.force(t);
        let known =
        let known = is_known(tc, ty, "the type of a variable that the goal names");
        let later = antt_tree::call::Remark::Later;
        let level = stuck_on(tc, v)?.0;
        let lies = tc.check(self.base, term, of).is_ok();
        let lowered = match self.lowered(tc, t) {
        let meeting = |r: &Self, fit: &[(usize, Vec<Shown>)]| {
        let most = ("most", Part::Number(MOST_FIELDS.into()));
        let mut fit = Vec::new();
        let mut given = vec![self.at(tc, call, first)];
        let mut lacks = None;
        let mut m = Match {
        let mut named = [goal; 2];
        let mut read = |by: &Clause, it: &Clause| {
        let mut steps = 1024;
        let mut without = |how| {
        let next = formers(tc, atom.1)
        let no = No::new(
        let no = No::new(
        let of_type = of_type.map(|ty| ("of_type", Part::Val(self.base, ty)));
        let on_a_field = stuck_on(tc, p).and_then(|(level, frames)| {
        let one = |(&ty, (.., call)): (&Val, Shown)| {
        let outer = self.cx;
        let parts = match tc.m.view(v) {
        let read = self.read_anew(tc, by, t);
        let reads = clauses
        let shown = self
        let Some(at) = r.field(tc, call) else {
        let Some(call) = formers(tc, ty).and_then(|_| Call::of(tc, ty, call)) else {
        let Some(lists) = nil_and_cons(tc, r.data[at].1) else {
        let t = tc.m.quote(cx, v);
        let t = without(How::Folded)
        let term = self
        let term = tc.m.quote(self.base, t);
        let ty = tc.m.type_at(tc.cx, l);
        let v = tc.m.force(v);
        let value = replayed(tc, call.call, e);
        let x = bound(tc, &mut self.cx, on);
        listed,
        lists: Vec::new(),
        look_up_is_shut: false,
        loop {
        m.seen = m.seen.or(&around);
        m.under_a_binder = true;
        m: &mut Match,
        match (tc.m.view(p), tc.m.view(t)) {
        match at {
        match ends_in_one_type(tc, self.cx, goal) {
        No::new(
        None => Ok(tc.m.quote_at(
        not_evaluated: None,
        not_used: Vec::new(),
        of: Val,
        Ok(lies)
        Ok(match (&self.folds[by].atoms, lowered) {
        Ok(path)
        Ok(self.folds.len() - 1)
        Ok(Values::Given(given))
        on: Val,
        opened: Map::default(),
        ours.frames.len() == its.frames.len()
        outside: &mut Option<&'static str>,
        own.map(|((_, info), con)| Former {
        paths: &mut Vec<(Val, Val)>,
        read
        Refusal::RewriteUndetermined,
        Refusal::TacticRefused,
        return e;
        return Err((no.with(
        return known;
        return None;
        return Ok(());
        return Ok(tc.mk(Node::Rec(labels, &parts)));
        return r.outside(why, None);
        return r.outside_for(Part::Form("TooManyFields", vec![most]));
        return Some(Val::nat(n as u64));
        return u32::from(tc.m.terms.var(at.0) == Some(at.1));
        self.at_a_variable(tc, call.on, |r, tc, x| {
        self.canonical.insert(v, is);
        self.contracted(tc, value, call.of)
        self.convert(tc, both, at) == Some(true)
        self.cx = outer;
        self.cx = outer;
        self.data.iter().position(|it| it.0 == level)
        self.fits(tc, &mut m, (value, t), [Ty::Of(of); 2])
        self.fits(tc, m, both, at.map(Ty::Of))
        self.folds.push(Fold {
        self.folds[by].read.insert(key, read.clone());
        self.freed(tc, v, self.base.depth..self.cx.depth)
        self.is_canonical(tc, v).then(|| self.lowered(tc, v))?
        self.look_up_is_shut |= self.lowered(tc, given[0]).is_none();
        self.outside_for(Part::Form(why, Vec::from_iter(of_type)))
        Some((
        Some(_) => tc.refl(cx, goal).ok_or(goal),
        Some(Call {
        Some(tc.m.eval_in(self.cx.env, t))
        stuck_on(tc, call)?;
        stuck_on(tc, clause.value)
        t: Val,
        taken.extend(
        tc.at,
        tc.doing = doing;
        tc.ends(ty)?,
        tc.later.push((later, (tc.at, "", Vec::new())));
        tc.m.con_value(cons, &if rest_first { [rest, x] } else { [x, rest] })
        tc.m.conv_ty(depth, a.on, b.on)
        tc.m.deeper();
        tc.m.deeper();
        tc.m.deeper();
        tc.m.deeper();
        tc.m.entry_type(self.of, tc.m.con_ref(self.con).at, earlier.len(), |_, j| {
        tc.m.force(ty),
        tc.m.meter.enters();
        tc.m.meter.leaves();
        tc.m.run_of(&[Val::dim(cx.depth)]),
        tc.m.terms
        tc.m.terms
        tc.m.view(v),
        tc.note(
        tc.note(tc.at, "reify-others-read-the-term", Vec::new());
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        tc: &mut Tc,
        their_types_are_known(tc, goal)?;
        their_types_are_known(tc, goal)?;
        types.iter().zip(shown).map(one).collect()
        types: &[Val],
        View::Lam(..) | View::Rec(..) | View::ExtLam(_)
        while let Some(next) = &next {
        work: impl FnOnce(&mut Self, &mut Tc, Val) -> T,
        written: Written::default(),
        xs.len() == ys.len()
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
        })
        })
        })
        })
        })
        })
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
    (*cx, x) = tc.m.assume(*cx, ty);
    )
    )
    ) -> Option<(Vec<Shown>, BitSet)> {
    ) -> Option<bool> {
    ) -> Option<Vec<Option<(Call, Option<usize>)>>> {
    ) -> T {
    ) -> Val {
    ) || tc.m.kind_of(v) == Some(Kind::Line)
    ))
    );
    );
    .filter(|it| it.0.0.sort == sort);
    .with("entry", crate::rules::quoted(entry))
    /// `None`: they are not known to have one type.
    /// Binds a variable for each field of the goal that is no record, and gives what stands for an element of it.
    /// by their numbers; the last is usually the look-up's default
    /// for each two clauses, whether the first reads whatever the second does
    /// Made of constructors, record values, literals and the reader's own variables alone, up to η.
    /// Of a `p` that names no field. Conversion and going into both take turns, with four times the steps in each round.
    /// Of two functions, records or paths, by what they give.
    /// the evaluator to which it hands each field, and the number of its fold once that is known
    /// the fields of the goal that are data, by level and type; of those that hold values, the atoms so far
    /// the fields shown beneath the pair in hand, and those shown more than once
    /// the listed constructor, the type of its field, and the values
    /// The stuck value of which `v` is the η-expansion; else `v`.
    /// The value, or one that converts with it, that names no variable at these levels.
    /// the variable for a binder of a term, by the term, the binder's number and the type
    /// those whose clause is their one field
    /// to be found, for this field of the goal
    /// To what the clause hands each field, if each stands under a head that does not compute. `again`: the clause at other variables, which it has to read.
    /// Two type formers or eliminators of one name, with their levels and arguments.
    /// What `t` shows for each field of a clause; and the fields shown more than once, if that may name a variable that `t` binds.
    /// What `work` gives of the call at a new variable.
    /// Whether `t` is an instance of `p`, by normal forms and η, or by conversion where `p` names no field.
    /// Whether it is a function of its expression by its frames alone.
    /// Whether the type lies in the universe. That may turn on the type of a variable, which is still open.
    all
    all.iter()
    at: Place,
    atoms: Option<(ConId, Val, Values)>,
    base: Cx,
    by: Vec<Option<(Call, Option<usize>)>>,
    call: Call,
    call: Val,
    canonical: Map<Val, bool>,
    clauses: Vec<Clause>,
    clippy::disallowed_methods,
    con: ConId,
    constants: Vec<ConId>,
    cx: Cx,
    data: Vec<(u32, Val)>,
    Err(no
    fitted: Map<(Val, Val, Ty), BitSet>,
    fn at(&mut self, tc: &mut Tc, call: Call, e: Val) -> Val {
    fn at_a_variable<T>(
    fn atoms(&mut self, tc: &mut Tc, call: Call, atom: (ConId, Val)) -> Res<Values> {
    fn binder(&mut self, tc: &mut Tc, key: (Val, u32, Ty), ty: Val) -> Val {
    fn by_eta(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
    fn by_forms(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
    fn by_frames(&mut self, tc: &mut Tc, m: &mut Match, p: Val, t: Val) -> bool {
    fn constant(&mut self, tc: &mut Tc, v: Val) -> Option<Val> {
    fn constants(&mut self, tc: &mut Tc, m: &mut Match, c: Val, d: Val) -> bool {
    fn contracted(&mut self, tc: &mut Tc, v: Val, ty: Val) -> Val {
    fn convert(&self, tc: &mut Tc, [a, b]: [Val; 2], at: [Ty; 2]) -> Option<bool> {
    fn field(&self, tc: &mut Tc, earlier: &[Val]) -> Val {
    fn field(&self, tc: &mut Tc, v: Val) -> Option<usize> {
    fn fits(&mut self, tc: &mut Tc, m: &mut Match, (p, t): (Val, Val), at: [Ty; 2]) -> bool {
    fn fold(&mut self, tc: &mut Tc, call: Call) -> Res<usize> {
    fn freed(&mut self, tc: &mut Tc, v: Val, levels: Range<u32>) -> Option<Val> {
    fn handed_on(
    fn is_a_fold(&mut self, tc: &mut Tc, call: Call, levels: Range<u32>) -> bool {
    fn is_canonical(&mut self, tc: &mut Tc, v: Val) -> bool {
    fn lies_in(&self, tc: &mut Tc, t: Val, of: Val) -> Res<bool> {
    fn lowered(&mut self, tc: &mut Tc, v: Val) -> Option<Val> {
    fn meet<T>(&mut self, tc: &mut Tc, t: Val, both: [ConId; 2]) -> Res<T> {
    fn names(&self, tc: &Tc, t: Tm, levels: &Range<u32>) -> bool {
    fn names_no_field(&mut self, tc: &mut Tc, m: &Match, p: Val) -> bool {
    fn of(tc: &mut Tc, on: Val, call: Val) -> Option<Call> {
    fn one_function(&mut self, tc: &mut Tc, a: Call, b: Call) -> bool {
    fn opens(
    fn outside<T>(&self, why: &'static str, of_type: Option<Val>) -> Res<T> {
    fn outside_for<T>(&self, why: Part) -> Res<T> {
    fn read(&mut self, tc: &mut Tc, by: usize, t: Val) -> Res<Read> {
    fn read_anew(&mut self, tc: &mut Tc, by: usize, t: Val) -> Res<Read> {
    fn shows(
    fn shows_nothing(
    fn stuck_alike(&self, tc: &mut Tc, both: [Val; 2]) -> bool {
    folds: Vec<Fold>,
    for (at, atoms) in std::mem::take(&mut r.lists)
    for (call, t) in paths {
    for entry in given.list.iter().flatten() {
    For(usize),
    former: Former,
    from: u32,
    from: u32,
    Given(Vec<Val>),
    goes_into_all: bool,
    if !may_name(tc.m, at.0, at.1) || tc.m.terms.var(at.0).is_some() {
    if !tc.m.is_frame(frame) {
    if let Some(&known) = known.get(&at) {
    if let Some((at, fields, labels)) = tc.m.record_fields(head) {
    if let Some((term, by)) = lacks {
    if let Some(why) = outside {
    if made.is_err() {
    if matches!(tc.m.view(ty), View::Data(d, ..) if tc.m.literal_sort(Extension::Nat) == Some(d)) {
    if r.cx.depth - cx.depth > MOST_FIELDS {
    if tc.advises() {
    if tc.read_by_others() || tc.stands.unfoldable {
    is_known(tc, goal, "the goal")?;
    items.iter().rev().fold(empty, |rest, &x| {
    known.insert(at, all);
    let (cx, goal, mut listed) = (tc.cx, tc.goal, Vec::<(ConId, TmId, Place)>::new());
    let (cx, mut named, mut work) = (tc.cx, Vec::new(), vec![v]);
    let (head, cx) = (tc.m.force(goal), tc.cx);
    let (mut found, mut lacks) = (vec![None; r.data.len()], None);
    let (mut paths, mut outside) = (Vec::new(), None);
    let (mut taken, mut computed) = (Vec::new(), Vec::new());
    let (nil, cons) = (with(&[])?, with(&[false, true]).or(with(&[true, false]))?);
    let (path, ty, i) = (
    let (zero, suc) = (tc.m.con_value(zero?.con, &[]), suc?.con);
    let [x, y] = [0, 1].map(|k| tc.m.variable(cx.depth + k, ty).1);
    let [zero, suc] = [&[][..], &[true]].map(|fields| all.iter().find(|it| it.recursive == fields));
    let again = |it: &Option<antt_values::data::RecInfo>| {
    let all =
    let all = formers(tc, ty).filter(|it| it.len() == 2)?;
    let all = formers(tc, ty).filter(|it| it.len() == 2)?;
    let below = tc.m.open(tc.m.part(frame, 0));
    let code = "reify-goal-is-not-determined";
    let data = Some(tc.m.data(d)).filter(|it| it.info().plain)?;
    let empty = tc.m.con_value(nil, &[]);
    let empty = tc.m.con_value(nil.con, &[]);
    let it = tc.spine(v).filter(|it| it.head.tag() == Tag::Var)?;
    let made = built(tc, goal, &mut found.into_iter().flatten());
    let made = made.map_err(|path| {
    let mut r = Reader {
    let n = numeral(tc, index, n).expect("a type of numbers");
    let named_there = named_by(tc, goal);
    let no = No::new(
    let of = tc.m.force(ty);
    let on = replayed(tc, below, e);
    let own = (data
    let reach = std::mem::replace(&mut tc.reach, named_there);
    let Some(open) = tc.first_open(tc.cx, ty) else {
    let there = tc.m.family(ty, i);
    let ty = tc.m.force(ty);
    let v = tc.m.force(v);
    let View::Data(d, sort, ..) = tc.m.view(of) else {
    let with = |fields: &[bool]| all.iter().find(|it| it.recursive == fields);
    let x;
    listed: Vec<(ConId, TmId, Place)>,
    listed_in_vain: Option<Box<No>>,
    lists: Vec<Option<Vec<Val>>>,
    look_up_is_shut: bool,
    match tc.ends(goal) {
    matches!(
    named
    named_by(tc, v).into_iter().try_for_each(|l| {
    No::new(
    not_evaluated: Option<ConId>,
    not_used: Vec<ConId>,
    of: Val,
    of: Val,
    Ok(Made::of(made))
    on: Val,
    opened: Map<(Val, u32, Ty), Val>,
    r.lists = vec![None; r.data.len()];
    r.opens(tc, goal, &mut paths, &mut outside);
    read: Map<Val, Res<Read>>,
    reads: Vec<Vec<bool>>,
    reason = "bindings are in the key of the session"
    recursive: Vec<bool>,
    seen: BitSet,
    shown: Vec<Option<Shown>>,
    Some(
    Some((
    Some((0..n).fold(zero, |it, _| tc.m.con_value(suc, &[it])))
    Some((tc.m.aux(it.head), it.frames))
    Some(if tc.m.conv_ty(cx.depth as usize + 1, there, path.2) {
    tc.m.con_value(atom, &[n])
    tc.m.conv(cx.depth as usize + 2, ty, x, y)
    tc.m.deeper();
    tc.m.deeper();
    tc.m.meter.probe();
    tc.m.replay(frame, on)
    tc.reach = reach;
    tc.tells_what_is_open_in_reach(tc.at);
    twice: BitSet,
    ty.some().map_or(Ty::Unknown, Ty::Of)
    under_a_binder: bool,
    value: Val,
    while let Some(v) = work.pop().filter(|_| tc.m.open_blanks() != [0; 2]) {
    written: Written,
    x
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
    } else {
    } else {
    })
    })
    })
    })?;
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone, Copy)]
#[expect(
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `reify` (s4 §4.13): expressions that an evaluator takes to given terms. The goal is a record of data and of paths `run … e ≡ t`.
//! An evaluator is computed at each constructor, and `t` is read against those clauses.
//! The goal's fields and the constructors' are variables of one context over the call's.
/// `Err`: nothing reads this part, which this fold was to read; or it is no term of the call's context.
/// A clause held against a term.
/// A constructor of the data type `of`, and of each field whether it is an element of that type.
/// A goal with more fields is not taken apart to its end.
/// A type of lists: its two constructors, the type of the elements, and whether the rest comes first.
/// An evaluator at work: the type of its expressions, its call, which is stuck on a variable, and the type of its values.
/// For a field of a clause: the part of the term at its place, that part's type, and the clause's call on the field.
/// How often the term, as a tree, names the variable, up to two.
/// Of a data type with no index and no path constructor.
/// The element of the goal with what was found for the data; or the path whose ends are not equal.
/// The ends of a path type and their type; `Err`: the line varies.
/// The level of the variable on which `v` is stuck, or which it is, and the frames.
/// What an evaluator makes of a constructor at variables, from level `from` on, for its fields.
/// While anything is open: the variables of the call's context that the value names, and those that their types name.
const MOST_FIELDS: u32 = 1_000_000;
const TO_LOOK_AT_THE_ATOMS: u64 = 100_000;
enum Values {
fn atom_number(tc: &mut Tc, (atom, index): (ConId, Val), n: usize) -> Val {
fn bound(tc: &mut Tc, cx: &mut Cx, ty: Val) -> Val {
fn built(tc: &mut Tc, goal: Val, found: &mut dyn Iterator<Item = Val>) -> Result<Tm, Val> {
fn ends_in_one_type(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Result<(Val, Val, Val), ()>> {
fn formers(tc: &mut Tc, ty: Val) -> Option<Vec<Former>> {
fn has_one_element(tc: &mut Tc, cx: Cx, ty: Val) -> bool {
fn is_an_introduction(tc: &Tc, v: Val) -> bool {
fn is_known(tc: &mut Tc, ty: Val, what: &'static str) -> Res {
fn list_of(tc: &mut Tc, ([nil, cons], _, rest_first): Lists, items: &[Val]) -> Val {
fn named(tc: &Tc, all: &[ConId]) -> Vec<Part> {
fn named_by(tc: &mut Tc, v: Val) -> Vec<u32> {
fn nil_and_cons(tc: &mut Tc, ty: Val) -> Option<Lists> {
fn no_constructor_for_atoms(entry: TmId, at: Place) -> Box<No> {
fn numeral(tc: &mut Tc, ty: Val, n: usize) -> Option<Val> {
fn replayed(tc: &mut Tc, frame: Val, e: Val) -> Val {
fn stuck_on(tc: &mut Tc, v: Val) -> Option<(u32, Vec<Frame>)> {
fn their_types_are_known(tc: &mut Tc, v: Val) -> Res {
fn times(tc: &mut Tc, at: (Tm, u32), known: &mut Map<(Tm, u32), u32>) -> u32 {
fn typed(ty: Val) -> Ty {
impl Call {
impl Former {
impl Reader {
pub fn reify(tc: &mut Tc, given: Given) -> Res<Made> {
struct Call {
struct Clause {
struct Fold {
struct Former {
struct Match {
struct Reader {
type Lists = ([ConId; 2], Val, bool);
type Read = Result<Val, Option<(Val, usize)>>;
type Shown = (Val, Ty, Option<Val>);
use antt_tree::finding::Kind as Refusal;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::BitSet;
use antt_values::globals::Extension;
use antt_values::{ConId, Cx, Entry, FIELDS, Kind, Map, Node, Puts, Tag, Tm, Val, View};
use crate::added::*;
use crate::list::Is;
use crate::matcher::Frame;
use crate::no::{Class, Part};
use crate::simp::rounds::may_name;
use crate::walk::Ty;
use crate::written::{How, Written};
use crate::{Given, Made, No, Res, Tc};
use std::ops::Range;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
