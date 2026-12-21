






















































































































































































                                ..
                                contents: Some(held),
                            _ => return None,
                            ArgPat::Explicit(_) => ArgPat::Explicit(p),
                            ArgPat::Explicit(p) | ArgPat::Named(_, p) => p,
                            ArgPat::Named(x, _) => ArgPat::Named(*x, p),
                            Tm::Back(marked) => (name, back) = (*marked, true),
                            Tm::Head(Head::Global(g, _)) => return Some((name, *g, back)),
                            Tm::Head(Head::Hole {
                            todo.push((p, q));
                            todo.push((p, q));
                            true
                            x == y
                            }) => name = *held,
                        (ArgPat::Explicit(_) | ArgPat::Named(..), _) => false,
                        (ArgPat::Explicit(p), ArgPat::Explicit(q)) => {
                        (ArgPat::Named(x, p), ArgPat::Named(y, q)) => {
                        .collect();
                        .filter(Pat::nests),
                        .map(|(a, p)| match a {
                        .map(|a| match a {
                        ArgPat::Explicit(p) | ArgPat::Named(_, p) => Down(p),
                        Cof::And(a, b)
                        Cof::Or(a, b)
                        contents: None,
                        e
                        f(*ty);
                        f(ty);
                        let at = parts.first().copied().unwrap_or_else(|| self.span(r));
                        match self.get(name) {
                        name: *name,
                        None => TuplePat::Tuple(ps),
                        out.push((at, g, unfolded.clone()));
                        out.push((self.span(r), g, unfolded.clone()));
                        self.noted_as(contents, TmRef(r as u32));
                        Some(labels) => TuplePat::Record(labels.clone(), ps),
                        }
                        }
                        }
                        })
                        })
                    !matches!(p, Pat::Tuple(ps) if ps.is_empty()),
                    !ps.is_empty(),
                    "a nested pattern was taken out of the syntax tree a second time"
                    "a tuple pattern was taken out of the syntax tree a second time"
                    && pats.iter().zip(pats2).all(|args| match args {
                    (_, hole @ Tm::Head(Head::Hole { .. })) => (*at, hole),
                    (it.sort, std::mem::take(&mut it.passes), None, Some(it))
                    (own, &mut self.nodes[call.0 as usize].1)
                    (pats.drain(..))
                    *at,
                    ..
                    ..
                    .blocks
                    .iter()
                    .map(|(r, at)| (TmRef(r.0 + shift), *at)),
                    // (through a mark; and through a probe `{! S !}`, whose contents may be put in its place later)
                    [only] => Some(*only),
                    _ => None,
                    _ => std::slice::from_ref(arg),
                    all = all.max(&number.plus(small)?)
                    Arg::Explicit(x) | Arg::Named(_, x) => f(*x),
                    Arg::Explicit(x) | Arg::Named(_, x) => f(x),
                    Arg::Levels(_) => {}
                    Arg::Levels(_) => {}
                    ArgPat::Explicit(p) => leaf(p).map(ArgPat::Explicit),
                    ArgPat::Named(x, p) => leaf(p).map(|p| ArgPat::Named(*x, p)),
                    args,
                    con: con.clone(),
                    con: con2,
                    contents: Some(it), ..
                    done.push(Cof::Forall(*i, a));
                    done.push(if matches!(c, Cof::And(..)) {
                    done.push(Level::Max(a, b));
                    done.push(Level::Plus(a, *n));
                    done.push(match labels {
                    done.push(Pat::Con { con, span, pats });
                    done.push(Pat::Record(*span, labels.clone(), ps));
                    done.push(Pat::Tuple(ps));
                    e => {
                    f(*of);
                    f(of);
                    for g in named(head).into_iter().chain(lines(head)) {
                    for g in named(op).into_iter().chain(lines(op)) {
                    if let LamBinder::Typed { ty, .. } | LamBinder::Annotated { ty, .. } = lb {
                    if let LamBinder::Typed { ty, .. } | LamBinder::Annotated { ty, .. } = lb {
                    its.splice(..0, levels);
                    let (con, span) = (con.clone(), *span);
                    let (mut name, mut back) = (*e, false);
                    let a = pop(&mut done);
                    let a = pop(&mut done);
                    let a = pop(&mut done);
                    let a = pop(&mut done);
                    let b = pop(&mut done);
                    let b = pop(&mut done);
                    let copies = done.drain(done.len() - pats.len()..);
                    let number = Some(KLevel::constant(*n)).filter(KLevel::is_small)?;
                    let pats = (pats.iter().zip(copies))
                    let ps = done.split_off(done.len() - n);
                    let ps = done.split_off(done.len() - ps.len());
                    let ps = done.split_off(done.len() - ps.len());
                    levels.extend(std::iter::repeat_n(Level::Blank, own));
                    loop {
                    one(a, todo);
                    one(a, todo);
                    one(b, todo);
                    one(b, todo);
                    op: Head::Global(g, passes),
                    op: Head::Sibling(t),
                    out.push((parts.first().copied().unwrap_or_else(|| self.span(r)), *t))
                    parts,
                    pats,
                    pats: pats2,
                    return named;
                    span: *span,
                    span: span2,
                    Tm::App(self.push(span, head), Arg::Levels(levels))
                    Tm::Head(Head::Hole {
                    Tm::Tuple(items) => items.as_slice(),
                    todo.extend([Up(c), Down(b), Down(a)]);
                    todo.extend(pats.iter().rev().map(|a| match a {
                    todo.extend(ps.drain(..).filter(Pat::nests))
                    todo.extend(ps.iter().rev().map(Down));
                    todo.extend(ps.iter().rev().map(Down));
                    todo.extend(ps.iter().rev().map(Down));
                    todo.push(Up(p));
                    todo.push(Up(p));
                    todo.push(Up(ps.len(), None));
                    todo.push(Up(ps.len(), Some(labels)));
                    unfolded.extend(named.iter().map(|(_, g)| *g));
                    unreachable!("a leaf has no way up")
                    unreachable!("a leaf has no way up")
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    })
                    }));
                    }),
                    });
                    });
                "whose name stands in no text (number {n}, counting from 0, among such names of its table)"
                && !by_a_plugin(r)
                (at, ls, ps.len()) == (at2, ms, qs.len())
                (con, span, pats.len()) == (con2, span2, pats2.len())
                (head.passes().into_iter()).flat_map(|it| it.rows().map(GlobalId))
                ),
                ),
                );
                );
                ..
                ..
                ..g.clone()
                .as_ref()
                .collect::<Option<_>>()
                .filter(|n| KLevel::constant(*n).is_small())?;
                .is_some_and(|it| it.which.has_a_level_more());
                .map(|a| match a {
                .map(|pats| Pat::Con {
                .ok()
                // (contents that are a hole themselves: one place, so that it is one goal)
                // (located at the operator's first name part as written, not the whole application)
                // an opened operator's head holds the opened value (scope/ops.rs `rewrite_opened`)
                [*r, *s, *cap].into_iter().for_each(&mut *f);
                [*r, *s, *line, *cap].into_iter().for_each(&mut *f);
                [r, s, cap].into_iter().for_each(&mut *f);
                [r, s, line, cap].into_iter().for_each(&mut *f);
                _ => continue,
                _ => None,
                _ => {}
                _ => {}
                _ => {}
                _,
                _,
                all.insert(at, to);
                ArgPat::Explicit(p) | ArgPat::Named(_, p) => p.nests(),
                args,
                args.iter().flatten().for_each(|a| f(*a));
                args.iter_mut().flatten().for_each(&mut *f);
                assert!(
                assert!(
                Assoc::Left => antt_text::show::Assoc::Left,
                Assoc::Non => antt_text::show::Assoc::Non,
                Assoc::Right => antt_text::show::Assoc::Right,
                body,
                body,
                body,
                body,
                bs.iter().for_each(|b| f(b.ty));
                bs.iter_mut().for_each(|b| f(&mut b.ty));
                by: m.by.clone(),
                call = Tm::App(self.push(span, call), Arg::Explicit(operand));
                cap,
                cap,
                cases,
                cases,
                cases.iter().for_each(|c| f(c.body));
                cases.iter_mut().for_each(|c| f(&mut c.body));
                Cof::And(a, b) | Cof::Or(a, b) => todo.extend([&**b, &**a]),
                Cof::And(a, b) | Cof::Or(a, b) => {
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Eq(..) | Cof::Var(_) => {}
                Cof::Forall(_, a) => one(a, todo),
                Cof::Forall(_, a) => todo.push(a),
                con: con.clone(),
                con: PatHead::As(_, none),
                contents: Some(c),
                contents: Some(c),
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                deep::record(out, "Con", fields);
                deep::tuple(out, "Named", [Field(x), Tree(Part::Pat(p))]);
                deep::tuple(out, "Record", [Field(labels), Trees(ps.iter().collect())])
                deep::tuple(out, "Record", [Field(span), Field(labels), parts]);
                deep::tuple(out, "Tuple", [Trees(ps.iter().map(Part::Pat).collect())]);
                dim: _,
                dim: _,
                dim: _,
                dim: _,
                Down(c @ (Cof::And(a, b) | Cof::Or(a, b))) => {
                Down(c @ Cof::Forall(_, a)) => todo.extend([Up(c), Down(a)]),
                Down(Cof::Eq(r, s)) => done.push(Cof::Eq(*r, *s)),
                Down(Cof::Var(x)) => done.push(Cof::Var(*x)),
                Down(l @ Level::Max(a, b)) => todo.extend([Up(l), Down(b), Down(a)]),
                Down(l @ Level::Plus(a, _)) => todo.extend([Up(l), Down(a)]),
                Down(Level::Blank) => done.push(Level::Blank),
                Down(Level::Num(n)) => done.push(Level::Num(*n)),
                Down(Level::Param(k)) => done.push(Level::Param(*k)),
                Down(p @ (Pat::Tuple(ps) | Pat::Record(.., ps))) => {
                Down(p @ Pat::Con { pats, .. }) => {
                Down(Pat::Anon(t)) => done.push(Pat::Anon(*t)),
                Down(Pat::Hyp(x, h)) => done.push(Pat::Hyp(*x, *h)),
                Down(Pat::Var(x)) => done.push(Pat::Var(*x)),
                Down(TuplePat::Anon(t)) => done.push(TuplePat::Anon(*t)),
                Down(TuplePat::Name(t)) => done.push(TuplePat::Name(*t)),
                Down(TuplePat::Record(labels, ps)) => {
                Down(TuplePat::Tuple(ps)) => {
                f(*a);
                f(*a);
                f(*b);
                f(*body);
                f(*by);
                f(*c);
                f(*of);
                f(*val);
                f(a);
                f(a);
                f(b);
                f(body);
                f(by);
                f(c);
                f(of);
                f(val);
                f,
                for lb in bs {
                for lb in bs {
                found.extend(entries.iter().filter_map(|e| {
                from: g.from + shift,
                from: m.from + shift,
                fs.iter().for_each(|(_, e)| f(*e));
                fs.iter().for_each(|fc| f(fc.body));
                fs.iter_mut().for_each(|(_, e)| f(e));
                fs.iter_mut().for_each(|fc| f(&mut fc.body));
                Head::Con(of_the_spelling) => match &of_the_spelling[..] {
                Head::Derived(it) => Some(it.sort),
                Head::Global(g, _) | Head::FromOutside(g) => Some(*g),
                i == j
                if !back {
                if let (Some(_), Tm::App(_, Arg::Levels(its))) =
                if let Head::ProjOf { of, .. } = op {
                if let Head::ProjOf { of, .. } = op {
                kids.push(r);
                kind: _,
                kind: _,
                let at = self.nodes[r].0;
                let entries = match self.get(*arg) {
                let fields = [("con", Field(con)), ("span", Field(span)), ("pats", pats)];
                let marked = self.push(at, Tm::Back(named));
                let named = self.push(at, Tm::Head(member.clone()));
                let parts = Trees(ps.iter().map(Part::Pat).collect());
                let pats = Trees(pats.iter().map(Part::Arg).collect());
                Level::Blank => return None,
                Level::Max(a, b) => todo.extend([(&**a, above), (&**b, above)]),
                Level::Max(a, b) => {
                Level::Num(_) | Level::Param(_) | Level::Blank => {}
                Level::Num(_) | Level::Param(_) | Level::Plus(..) | Level::Max(..) | Level::Blank,
                Level::Num(n) => {
                Level::Param(k) => all = all.max(&earlier.get(*k as usize)?.plus(small)?),
                Level::Plus(a, _) => one(a, todo),
                Level::Plus(l, n) => todo.push((l, above.checked_add(*n)?)),
                line,
                line,
                line,
                line,
                ls == ms && ps.len() == qs.len()
                m == n
                m.from < m.to
                m.to = m.to.min(len as u32);
                Maker::Antt(_) => None,
                Maker::Antt(at) => Some(*at),
                Maker::Plugin(_) => None,
                Maker::Plugin(by) => Some(by),
                marked
                match arg {
                match arg {
                members.iter().for_each(|x| f(*x));
                members.iter_mut().for_each(&mut *f);
                motives,
                motives,
                motives.iter().for_each(|m| f(*m));
                motives.iter_mut().for_each(&mut *f);
                name: _,
                name: _,
                None => head,
                op: Head::Local(x), ..
                out.extend(named.iter().copied());
                own,
                pat: _,
                pat: _,
                Pat::Con {
                Pat::Con { con, span, pats },
                Pat::Con { pats, .. } => todo.extend(
                Pat::Tuple(ps) | Pat::Record(.., ps) => {
                Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => {}
                pats,
                pats: pats.to_vec(),
                Probed::Bare => (
                Probed::Filled => match self.nodes[contents.0 as usize].clone() {
                Probed::Written => continue,
                ps.len() == qs.len()
                ps.len() == qs.len()
                r,
                r,
                r,
                r,
                return true;
                return true;
                s == t
                s,
                s,
                s,
                s,
                scrut,
                scrut,
                scrut.iter().for_each(|x| f(*x));
                scrut.iter_mut().for_each(&mut *f);
                self.children(part, &mut todo);
                self.children(r, &mut roots);
                self.replace(at, head);
                self.seldom_mut().brought.push(marked);
                self.seldom_mut().brought.push(named);
                self.seldom_mut().probes_dropped.push(at);
                shape,
                Some(own) => {
                Some(Pat::Tuple(std::mem::take(ps)))
                Some(std::mem::replace(p, Pat::Tuple(Vec::new())))
                span: self.con_span,
                tactic,
                theirs
                Tm::Back(it)
                Tm::Head(_) if entries.contains(&at) => continue,
                Tm::Head(head) if !by_a_plugin(r) => {
                Tm::Head(Head::Derived(mut it)) => {
                Tm::Head(Head::Global(g, passes)) => (g, passes, None, None),
                Tm::Head(Head::Sibling(t)) if toks.contains(t) => out.push((self.span(r), *t)),
                Tm::OpApp {
                Tm::OpApp {
                Tm::OpApp { op, parts, .. } if !by_a_plugin(r) => {
                Tm::Tuple(items) => todo.extend(items),
                Tm::Unfold(named, _) if !by_a_plugin(r) => {
                to: g.to + shift,
                to: m.to + shift,
                todo.append(ps);
                todo.extend([(&**a, &**c), (&**b, &**d)]);
                todo.extend([(&**a, &**c), (&**b, &**d)]);
                todo.extend(ps.iter().zip(qs));
                todo.extend(ps.iter().zip(qs));
                todo.extend(ps.iter().zip(qs));
                todo.extend(ps.iter().zip(qs));
                todo.push((&**a, &**b));
                todo.push((&**a, &**b));
                todo.push(std::mem::replace(c, Cof::Eq(Dim::Zero, Dim::Zero)));
                todo.push(std::mem::replace(l, Level::Num(0)));
                true
                true
                tubes,
                tubes,
                tubes.iter().for_each(|t| f(t.body));
                tubes.iter().for_each(|t| f(t.body));
                tubes.iter_mut().for_each(|t| f(&mut t.body));
                tubes.iter_mut().for_each(|t| f(&mut t.body));
                TuplePat::Name(_) | TuplePat::Anon(_) | TuplePat::Tuple(_) | TuplePat::Record(..),
                ty,
                ty,
                ty, repeats: false, ..
                ty.iter().for_each(|t| f(*t));
                ty.iter_mut().for_each(&mut *f);
                Up(c @ (Cof::And(..) | Cof::Or(..))) => {
                Up(Cof::Eq(..) | Cof::Var(_)) => unreachable!("a leaf has no way up"),
                Up(Cof::Forall(i, _)) => {
                Up(Level::Max(..)) => {
                Up(Level::Num(_) | Level::Param(_) | Level::Blank) => {
                Up(Level::Plus(_, n)) => {
                Up(n, labels) => {
                Up(Pat::Con { con, span, pats }) => {
                Up(Pat::Record(span, labels, ps)) => {
                Up(Pat::Tuple(ps)) => {
                Up(Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..)) => {
                val,
                val,
                written.insert(*f, at);
                {
                | Tm::Head(Head::Hole {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } if !args.contains(&None) => (g, passes, Some(args), None),
                } if toks.contains(t) => {
                })
                }) => todo.push(*it),
                }));
                }),
                },
                },
                },
                };
            "a short tree"
            "the plug-in that builds `{}` {what}: a bug in the plug-in ({}), not in this text",
            && self.level_bounds() == other.level_bounds()
            (
            (
            (
            (Cof::And(a, b), Cof::And(c, d)) | (Cof::Or(a, b), Cof::Or(c, d)) => {
            (Cof::Eq(..) | Cof::And(..) | Cof::Or(..) | Cof::Forall(..) | Cof::Var(_), _) => false,
            (Cof::Eq(r, s), Cof::Eq(t, u)) => (r, s) == (t, u),
            (Cof::Forall(i, a), Cof::Forall(j, b)) => {
            (Cof::Var(x), Cof::Var(y)) => x == y,
            (con, pats) => Pat::Con {
            (Level::Blank, Level::Blank) => true,
            (Level::Max(a, b), Level::Max(c, d)) => {
            (Level::Num(m), Level::Num(n)) | (Level::Param(m), Level::Param(n)) => m == n,
            (Level::Plus(a, m), Level::Plus(b, n)) => {
            (mine.blocks).extend(
            (mine.level_bounds).extend(theirs.level_bounds.iter().cloned());
            (mine.noted_above).extend(theirs.noted_above.iter().chain(&theirs.noted).cloned());
            (mine.unwritten).extend(theirs.unwritten.iter().map(|r| TmRef(r.0 + shift)));
            (mine.whole_paths).extend(theirs.whole_paths.iter().map(|r| TmRef(r.0 + shift)));
            (Pat::Hyp(x, h), Pat::Hyp(y, k)) => (x, h) == (y, k),
            (Pat::Record(at, ls, ps), Pat::Record(at2, ms, qs)) => {
            (Pat::Tuple(ps), Pat::Tuple(qs)) => {
            (Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) | Pat::Con { .. }, _)
            (Pat::Var(s), Pat::Var(t)) | (Pat::Anon(s), Pat::Anon(t)) => s == t,
            (PatHead::Rest, [ArgPat::Explicit(p)]) => p.clone(),
            (self.made.get_or_insert_default().0).insert(k, Made { from, to, by });
            (self.made.get_or_insert_default().0).push(Made {
            (TuplePat::Name(s), TuplePat::Name(t)) | (TuplePat::Anon(s), TuplePat::Anon(t)) => {
            (TuplePat::Record(ls, ps), TuplePat::Record(ms, qs)) => {
            (TuplePat::Tuple(ps), TuplePat::Tuple(qs)) => {
            ) => false,
            ) => false,
            ) => {
            ),
            );
            *mark |= Marks::UNWRITTEN * u8::from(by.is_some());
            .as_deref()
            .blocks
            .collect();
            .expect("a number or a parameter")
            .filter(|(_, it)| (at.start..at.end).contains(&it.start));
            .find(|it| it.0 == from)
            .iter()
            .iter()
            .iter()
            .map(|(member, back)| {
            .map(|it| (to, it.1));
            .map_or(&[][..], |few| &few.whole_paths);
            .position(|m| m.from <= from.0 && from.0 < m.to);
            .reduce(|a, b| Level::Max(Box::new(a), Box::new(b)))
            .runs()
            .seldom
            // (A constructor's name stands for every constructor of that spelling in scope, and the elaborator picks one by the type. Where there is one, it is that.
            // (a table numbers given and generated names in one sequence, so `n` tells them apart)
            // (and the definitions that list what the name passes)
            // (of what `seldom` holds, only `brought` and `level_bounds` are compared)
            // Where there are several, none is told here. A definition that antt derives for a data type is told as the type.)
            0 => Id::At(it as u32),
            0 => Level::Param(p.0),
            1 => Id::Given(it as u32),
            2 => Id::Generated(it as u32),
            [&[first], rest].concat()
            _ => false,
            _ => false,
            _ => false,
            _ => Id::None,
            _ => Level::Plus(Box::new(Level::Param(p.0)), *up),
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            all.extend_from_slice(more);
            all.push((LevelParam(*k), least));
            Arg(&'a ArgPat),
            assoc: match self.assoc {
            at,
            body = under;
            Coercion::Coe => crate::token::Rw::Coe,
            Coercion::Formal => crate::token::Rw::Fcoe,
            Coercion::Total => crate::token::Rw::Tcoe,
            Cof::And(..) | Cof::Or(..) | Cof::Forall(..) => {}
            Cof::And(a, b) => deep::tuple(out, "And", [Tree(&**a), Tree(&**b)]),
            Cof::Eq(r, s) => deep::tuple(out, "Eq", [Field(r), Field(s)]),
            Cof::Eq(r, s) => return Cof::Eq(*r, *s),
            Cof::Forall(i, a) => deep::tuple(out, "Forall", [Field(i), Tree(&**a)]),
            Cof::Or(a, b) => deep::tuple(out, "Or", [Tree(&**a), Tree(&**b)]),
            Cof::Var(x) => deep::tuple(out, "Var", [Field(x)]),
            Cof::Var(x) => return Cof::Var(*x),
            Derived::Ap(c) => format!("ap_{}", name_of(c)),
            Derived::Below => "below".to_string(),
            Derived::BelowTy => "Below".to_string(),
            Derived::Diag => "diag".to_string(),
            Derived::Discrete => "discrete_by_fields".to_string(),
            Derived::IsSet => "set_by_fields".to_string(),
            Derived::NoConfusion => "NoConfusion".to_string(),
            Derived::NoConfusionFn => "no_confusion".to_string(),
            Derived::RecBelow => "rec_below".to_string(),
            Derived::Tail(c, d) => format!("tail_{}_{d}", name_of(c)),
            Down(&'a Cof),
            Down(&'a Level),
            Down(&'a Pat),
            Down(&'a TuplePat),
            else {
            entries.insert(arg);
            false => unwritten.binary_search_by_key(&r.0, |u| u.0).is_ok(),
            few.blocks.retain(|(b, _)| (b.0 as usize) < len);
            few.brought.retain(|b| (b.0 as usize) < len);
            few.guests.retain(|g| g.to as usize <= len);
            few.unwritten.retain(|u| (u.0 as usize) < len);
            few.whole_paths.retain(|it| (it.0 as usize) < len);
            fn lines(head: &Head) -> impl Iterator<Item = GlobalId> {
            for arg in (at_a_list.filter_map(|(arg, list)| list.then_some(arg))).chain(own) {
            for operand in operands.into_iter().flatten().flatten() {
            from,
            from[m.from as usize..m.to as usize].fill(match &m.by {
            Head::Derived(it) => Some(&it.passes),
            Head::Global(_, passes) => Some(passes),
            Id::At(_) | Id::Inserted(_) | Id::None => None,
            Id::At(byte) => Some(byte),
            Id::At(byte) => u64::from(byte) << 1,
            Id::At(byte) => write!(f, "named at byte {byte} of this text"),
            Id::At(n) => (0, n),
            Id::Generated(n) => (2, n),
            Id::Given(_) | Id::Generated(_) | Id::Inserted(_) | Id::None => None,
            Id::Given(n) => (1, n),
            Id::Given(n) | Id::Generated(n) => Some(n),
            Id::Given(n) | Id::Generated(n) => u64::from(n) << 1 | 1,
            Id::Given(n) | Id::Generated(n) => write!(
            Id::Inserted(_) | Id::None => (3, 0),
            Id::Inserted(_) | Id::None => f.write_str("that has no name"),
            Id::Inserted(n) => 1 << 40 | u64::from(n),
            Id::None => u64::MAX,
            if !matches!(c, Cof::Eq(..) | Cof::Var(_)) {
            if !matches!(l, Level::Num(_) | Level::Param(_) | Level::Blank) {
            if !reached[r] && std::mem::replace(&mut self.nodes[r].1, Tm::I).is_a_probe() {
            if !std::mem::replace(&mut reached[r.0 as usize], true) {
            if binders.iter().any(|b| b.kind.is_implicit()) {
            if holds(c) {
            if last.replace(r) != Some(r) {
            if let (None, Some(call)) = (&operands, written.get(&at)) {
            if let (Ok(_), Err(at)) = (find(from), find(to)) {
            if let Tm::App(f, Arg::Levels(_)) = tm {
            if let Tm::Unfold(named, _) = self.get(r)
            if let TuplePat::Tuple(ps) | TuplePat::Record(_, ps) = &mut p {
            if levels.is_empty() || stay(at, g, &passes) {
            if seen.insert(part) {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
            if std::mem::replace(&mut seen[r.0 as usize], true) {
            instance: false,
            instance: kind == BinderKind::Instance,
            instances_aside,
            IsSet | Discrete | Ap(_) | Tail(..) => false,
            kids.clear();
            kids.clear();
            kids.clear();
            LamBinder::Implicit { name, .. } | LamBinder::Typed { name, .. } => Some(*name),
            LamBinder::Name(t) | LamBinder::Anon(t) => Some(*t),
            LamBinder::Tuple(_) | LamBinder::Record(..) | LamBinder::Annotated { .. } => None,
            LamBinder::Typed {
            lent,
            let (at, Tm::Head(Head::Hole { name, contents })) = &self.nodes[r] else {
            let (from, to) = (to.0, to.0 + 1);
            let (g, passes, operands, derived) = match tm {
            let (span, tm) = self.nodes[at.0 as usize].clone();
            let at_a_list = args.iter().zip(lists(*tactic, *shape));
            let find = |r: TmRef| all.binary_search_by_key(&r.0, |it| it.0);
            let first = Step::Levels(first.iter().map(|l| l.as_ref().map(one)).collect());
            let from = self.nodes.len();
            let head = Tm::Head(derived.map_or(Head::global(g), Head::Derived));
            let in_order = (mean.len()..levels).contains(&(*k as usize));
            let least = least.as_a_bound(&mean).filter(|_| in_order).ok_or(*k)?;
            let made = (from..self.nodes.len()).map(|new| (TmRef(new as u32), at));
            let mine = self.seldom_mut();
            let more = derived
            let mut call = match own {
            let mut levels = Vec::from_iter(passed);
            let mut tm = tm.clone();
            let named = |head: &Head| match head {
            let nodes = &mut all[guest.from as usize..guest.to as usize];
            let own = own(g, &passes).map(|own| own + usize::from(more));
            let passed = passes.levels().iter().flatten().map(Level::of_the_kernels);
            let runs = self.made.get_or_insert_default();
            let small = u32::try_from(above)
            let Some(contents) = *contents else { continue };
            let Tm::Tactic {
            level: self.level,
            Level::Blank => out.push(deep::Piece::Text("Blank")),
            Level::Blank => return Level::Blank,
            Level::Max(a, b) => deep::tuple(out, "Max", [Tree(&**a), Tree(&**b)]),
            Level::Num(n) => deep::tuple(out, "Num", [Field(n)]),
            Level::Num(n) => return Level::Num(*n),
            Level::Param(k) => deep::tuple(out, "Param", [Field(k)]),
            Level::Param(k) => return Level::Param(*k),
            Level::Plus(..) | Level::Max(..) => {}
            Level::Plus(a, n) => deep::tuple(out, "Plus", [Tree(&**a), Field(n)]),
            made,
            made: self.made.clone(),
            Maker::Antt(_) => None,
            Maker::Plugin(by) => Some(by),
            match c {
            match c {
            match l {
            match l {
            match p {
            match self.get(arg) {
            match self.get(r) {
            match self.get(r) {
            match step {
            match step {
            match step {
            match step {
            mean.extend((mean.len() as u32..*k).map(|j| KLevel::param(LevelParam(j), 0)));
            mean.push(KLevel::param(LevelParam(*k), 0).max(&least));
            mine.guests.extend(theirs.guests.iter().map(|g| Guest {
            name: name.into(),
            name: name.to_string(),
            names,
            NoConfusion | NoConfusionFn | Diag | BelowTy | Below | RecBelow => true,
            nodes,
            nodes.iter_mut().for_each(|mark| *mark |= Marks::GUEST);
            nodes: self.nodes[..len].to_vec(),
            of[m.from as usize..m.to as usize].fill(match &m.by {
            other.nodes.len() < (u32::MAX - shift) as usize,
            p => leaf(p),
            p => p,
            Part::Arg(ArgPat::Explicit(p)) => deep::tuple(out, "Explicit", [Tree(Part::Pat(p))]),
            Part::Arg(ArgPat::Named(x, p)) => {
            Part::Pat(Pat::Anon(t)) => deep::tuple(out, "Anon", [Field(t)]),
            Part::Pat(Pat::Con { con, span, pats }) => {
            Part::Pat(Pat::Hyp(x, h)) => deep::tuple(out, "Hyp", [Field(x), Field(h)]),
            Part::Pat(Pat::Record(span, labels, ps)) => {
            Part::Pat(Pat::Tuple(ps)) => {
            Part::Pat(Pat::Var(x)) => deep::tuple(out, "Var", [Field(x)]),
            Pat(&'a Pat),
            Pat::Anon(t) => Some(Pat::Anon(*t)),
            Pat::Con {
            Pat::Con { con, span, pats } => (pats.iter())
            Pat::Con { pats, .. } => !pats.is_empty(),
            Pat::Con { pats, .. } => pats.iter().any(|a| match a {
            Pat::Hyp(x, h) => Some(Pat::Hyp(*x, *h)),
            Pat::Tuple(_) | Pat::Record(..) | Pat::Con { .. } => None,
            Pat::Tuple(ps) => ps.iter().map(leaf).collect::<Option<_>>().map(Pat::Tuple),
            Pat::Tuple(ps) | Pat::Record(.., ps) => !ps.is_empty(),
            Pat::Tuple(ps) | Pat::Record(.., ps) => ps.iter().any(Pat::nests),
            Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => false,
            Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => false,
            Pat::Var(x) => Some(Pat::Var(*x)),
            return copy;
            return None;
            return Vec::new();
            return Vec::new();
            return Vec::new();
            return;
            return;
            return;
            return;
            roots.iter().map(|r| (*r, Vec::new())).collect();
            runs.0.push(Made { from, to, by });
            runs.0.retain_mut(|m| {
            seldom: _,
            seldom: self.seldom.clone(),
            self.children(r, &mut kids);
            self.children(r, &mut kids);
            self.children(r, &mut kids);
            self.export, self.plugin
            self.free_by_a_loop();
            self.nodes.push((*span, tm));
            self.nodes[r] = match how(*at) {
            self.replace(at, call);
            self.seldom_mut().instances_told = told;
            self.seldom_mut().made_for.extend(made);
            self.seldom_mut().noted.extend(said);
            stack.extend(kids.iter().copied());
            stack.extend(kids.iter().copied());
            stack.extend(kids.iter().map(|k| (*k, unfolded.clone())));
            std::sync::Arc<crate::scope::Told>,
            t = *rest;
            take(&mut c, &mut todo);
            take(&mut l, &mut todo);
            take(&mut p, &mut todo);
            tm.map_refs(&mut |r| r.0 += shift);
            Tm::App(a, arg) => {
            Tm::App(a, arg) => {
            Tm::Back(a) => f(*a),
            Tm::Back(a) => f(a),
            Tm::Brought { by, members } => {
            Tm::Brought { by, members } => {
            Tm::Coe {
            Tm::Coe {
            Tm::Cof(c) => Some(std::mem::replace(c, Cof::Eq(Dim::Zero, Dim::Zero))),
            Tm::Com {
            Tm::Com {
            Tm::Elim {
            Tm::Elim {
            Tm::Ext(_, a, fs) | Tm::Sub(a, fs) => {
            Tm::Ext(_, a, fs) | Tm::Sub(a, fs) => {
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Head(_)
            Tm::Head(_)
            Tm::Head(h) | Tm::OpApp { op: h, .. } => h.passes().is_some_and(|it| !it.is_empty()),
            Tm::Head(Head::Hole {
            Tm::Head(Head::Hole {
            Tm::Head(Head::Local(x))
            Tm::Head(Head::ProjOf { of, .. }) => f(*of),
            Tm::Head(Head::ProjOf { of, .. }) => f(of),
            Tm::Lam(bs, b) => {
            Tm::Lam(bs, b) => {
            Tm::Let {
            Tm::Let {
            Tm::OpApp { op, .. } => matches!(op, Head::ProjOf { .. }),
            Tm::OpApp { op, parts: _, args } => {
            Tm::OpApp { op, parts: _, args } => {
            Tm::PatNest(p) => {
            Tm::PatTuple(ps) => {
            Tm::Pi(bs, c) => {
            Tm::Pi(bs, c) => {
            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => f(*a),
            Tm::Proj(a, _) | Tm::ProjN(a, ..) | Tm::InS(a) | Tm::OutS(a) => f(a),
            Tm::Proj(of, _) => unwritten.binary_search_by_key(&of.0, |u| u.0).is_ok(),
            Tm::RecordLit(fs) => fs.iter().for_each(|(_, e)| f(*e)),
            Tm::RecordLit(fs) => fs.iter_mut().for_each(|(_, e)| f(e)),
            Tm::RecordUpdate(of, fs) => {
            Tm::RecordUpdate(of, fs) => {
            Tm::Sys(fs) => fs.iter().for_each(|fc| f(fc.body)),
            Tm::Sys(fs) => fs.iter_mut().for_each(|fc| f(&mut fc.body)),
            Tm::Tactic { args, .. } => Some(args),
            Tm::Tactic { args, own, .. } => args.iter().chain(own).for_each(|x| f(*x)),
            Tm::Tactic { args, own, .. } => args.iter_mut().chain(own).for_each(&mut *f),
            Tm::Times(bs) | Tm::RecTy(bs, _) => bs.iter().for_each(|b| f(b.ty)),
            Tm::Times(bs) | Tm::RecTy(bs, _) => bs.iter_mut().for_each(|b| f(&mut b.ty)),
            Tm::Tuple(es) => es.iter().for_each(|e| f(*e)),
            Tm::Tuple(es) => es.iter_mut().for_each(&mut *f),
            Tm::Unfold(_, e) => f(*e),
            Tm::Unfold(_, e) => f(e),
            Tm::V(a) => a.iter().for_each(|x| f(*x)),
            Tm::V(a) => a.iter_mut().for_each(&mut *f),
            Tm::Vin(a) | Tm::Vproj(a) => a.iter().for_each(|x| f(*x)),
            Tm::Vin(a) | Tm::Vproj(a) => a.iter_mut().for_each(&mut *f),
            to,
            told,
            tree: _,
            tree: self.tree,
            true => self.guest(r).is_none_or(|it| r.0 + 1 != it.to),
            TuplePat::Anon(t) => deep::tuple(out, "Anon", [Field(t)]),
            TuplePat::Anon(t) => return TuplePat::Anon(*t),
            TuplePat::Name(t) => deep::tuple(out, "Name", [Field(t)]),
            TuplePat::Name(t) => return TuplePat::Name(*t),
            TuplePat::Record(labels, ps) => {
            TuplePat::Tuple(_) | TuplePat::Record(..) => {}
            TuplePat::Tuple(ps) => deep::tuple(out, "Tuple", [Trees(ps.iter().collect())]),
            Up(&'a Cof),
            Up(&'a Level),
            Up(&'a Pat),
            Up(usize, Option<&'a Labels>),
            Vec<crate::scope::OpenedHere>,
            {
            | (Pat::Tuple(_) | Pat::Record(..), _) => false,
            | LamBinder::Annotated { ty, .. } => Some(*ty),
            | Tm::Cof(_)
            | Tm::Cof(_)
            | Tm::Dim(_)
            | Tm::Dim(_)
            | Tm::F
            | Tm::F
            | Tm::I
            | Tm::I
            | Tm::Numeral(_)
            | Tm::Numeral(_)
            | Tm::OpApp {
            | Tm::PatAnon(_)
            | Tm::PatAnon(_)
            | Tm::PatHyp(..)
            | Tm::PatHyp(..)
            | Tm::PatNest(_) => {}
            | Tm::PatNest(_) => {}
            | Tm::PatTuple(_)
            | Tm::PatTuple(_)
            | Tm::PatVar(_)
            | Tm::PatVar(_)
            | Tm::Prf(_)
            | Tm::Prf(_)
            | Tm::Refused(_)
            | Tm::Refused(_)
            | Tm::Text(_)
            | Tm::Text(_)
            | Tm::Type(_)
            | Tm::Type(_)
            || innermost.is_some_and(|m| matches!(m.by, Maker::Plugin(_)))
            || self.is_brought(r)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = tm
            } => *x == id,
            } => [*r, *s, *line, *body].into_iter().for_each(f),
            } => [r, s, line, body].into_iter().for_each(f),
            } => {
            } => {
            } => {
            } => {
            } => {
            } => {
            } if none.is_empty() => pats[0].pattern(),
            })
            }) => f(*c),
            }) => f(c),
            }));
            }),
            });
            });
            });
            });
            },
            },
            };
            };
            };
            };
            };
            };
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self.nodes[r.0 as usize].1
        &self.written
        (all, body)
        (all.get(all.partition_point(|g| g.to <= r.0))).filter(|g| g.from <= r.0)
        (few.brought.iter()).for_each(|r| all[r.0 as usize] |= Marks::UNWRITTEN | Marks::BROUGHT);
        (few.unwritten.iter()).for_each(|r| all[r.0 as usize] |= Marks::UNWRITTEN | rest);
        (from, at, instances_aside): (u32, Span, bool),
        (l.summands().1.iter().filter_map(up)).fold(l.clone(), |l, it| l.max(&it))
        (lent, told): (
        (made.binary_search_by_key(&t.0, |it| it.0.0)).map_or(t, |at| made[at].1)
        (nodes, made, self.brought()) == (&other.nodes, &other.made, other.brought())
        (number.into_iter().chain(over.iter().map(above)))
        (self.nodes.iter()).any(|(_, node)| match node {
        (self.nodes.iter()).any(|it| matches!(it.1, Tm::Head(Head::Hole { .. })))
        (self.seldom.as_deref()).is_some_and(|it| it.derives_nothing)
        (self.seldom.as_deref()).map_or(&[], |few| &few.instances_told)
        (self.seldom.as_deref()).map_or(&[], |few| &few.level_bounds)
        (self.seldom.as_deref()).map_or((&[], &[]), |few| (&few.noted, &few.noted_above))
        )
        ),
        );
        // (a leaf allocates nothing)
        // (a leaf allocates nothing)
        // (a leaf allocates nothing)
        // (a leaf and a pattern of leaves, as `suc n` is, are left to the drop glue, which goes one level
        // (a leaf stays in its box, as a level's does)
        // (a leaf stays in its box: only what nests goes on the list, so `ℓ + 1` allocates nothing)
        // (a run of such nodes may hold another, which has been noted already: an opened operator that stands for a `do` block's)
        // (a term shared between two places is walked once: a chain of terms each used twice by
        // (a variable, `_` or `(x → h)` allocates nothing, and a pattern of those, as `suc n` is, only what
        // (of the runs that hold a node the first noted is the innermost)
        // (only what nests goes on the list)
        // (outermost first, as above)
        // (outermost first, so that what lies inside overwrites it)
        // down)
        // it holds itself)
        // the next would otherwise cost two to the power of its length)
        /// one for each place of the shape that is no word, in the order written
        /// the options that the call gives ([`crate::tactic::Opt`]), in the order written: which of the tactic's options, and the number
        /// the set that the tactic names for itself ([`crate::tactic::Tactic::its_own_set`]), which no text writes
        /// the tactic's row
        /// where the tactic's name stands
        /// which of the tactic's shapes the call was read by
        [Step::Levels(first), rest @ ..] => {
        _ => steps.to_vec(),
        all
        all.binary_search_by_key(&r.0, |it| it.0).is_ok()
        antt_text::show::Fixity {
        args: Vec<Option<TmRef>>,
        args: Vec<TmRef>,
        assert!(
        begun.fold(at, |all, (_, it)| all.join(*it))
        BinderId(Id::At(at.start))
        BinderId(Id::At(offset))
        BinderId(Id::Generated(n))
        BinderId(Id::Given(n))
        BinderId(Id::Inserted(n))
        BinderId(match it >> 32 {
        binders: &[LamBinder],
        body: TmRef,
        body: TmRef,
        by: TmRef,
        cap: TmRef,
        cap: TmRef,
        cases: Vec<Case>,
        con: PatHead,
        contents: Option<TmRef>,
        copy
        copy.truncate(len);
        counts.then_some((binders, *body))
        crate::names::given_way(&plain, taken)
        deep::equal((self, other), |pair, todo| match pair {
        deep::equal((self, other), |pair, todo| match pair {
        deep::equal((self, other), |pair, todo| match pair {
        deep::equal((self, other), |pair, todo| match pair {
        deep::write(f, Part::Pat(self), |part, out| match part {
        deep::write(f, self, |c, out| match c {
        deep::write(f, self, |l, out| match l {
        deep::write(f, self, |p, out| match p {
        dim: TokIx,
        dim: TokIx,
        done.pop().expect("the root's copy")
        done.pop().expect("the root's copy")
        done.pop().expect("the root's copy")
        done.pop().expect("the root's copy")
        entries
        enum Part<'a> {
        enum Step<'a> {
        enum Step<'a> {
        enum Step<'a> {
        enum Step<'a> {
        false
        false
        false => all,
        few.blocks.extend(block);
        field: ArgLabel,
        fn one(c: &mut Cof, todo: &mut Vec<Cof>) {
        fn one(l: &mut Level, todo: &mut Vec<Level>) {
        fn take(c: &mut Cof, todo: &mut Vec<Cof>) {
        fn take(l: &mut Level, todo: &mut Vec<Level>) {
        fn take(p: &mut Pat, todo: &mut Vec<Pat>) {
        for (_, tm) in &self.nodes {
        for (at, (_, tm)) in (0..).map(TmRef).zip(&self.nodes) {
        for (k, least) in self.level_bounds() {
        for (mark, by) in all.iter_mut().zip(self.makers()) {
        for (span, tm) in &other.nodes {
        for all in [&mut few.unwritten, &mut few.whole_paths] {
        for at in (0..self.nodes.len() as u32).map(TmRef) {
        for guest in &few.guests {
        for m in other.runs() {
        for m in self.runs().iter().rev() {
        for m in self.runs().iter().rev() {
        for r in 0..self.nodes.len() {
        for r in foreign.into_iter().flatten().map(|r| r as usize) {
        format!(
        found
        from
        Head::Global(g, Passes::default())
        here.map(|(at, _)| at).chain(self.probes_dropped()).copied()
        if !built && self.made.is_none() {
        if !said.is_empty() {
        if !self.a_name_passes() {
        if !told.is_empty() || !self.instances_told().is_empty() {
        if deep {
        if from < to {
        if from >= to {
        if let Some((k, by @ Maker::Plugin(_))) = innermost.map(|k| (k, self.runs()[k].by.clone()))
        if let Some(copy) = flat {
        if let Some(few) = &mut self.seldom {
        if let Some(runs) = &mut self.made {
        if let Some(theirs) = &other.seldom {
        if self.made.is_none() && self.seldom.is_none() {
        if self.made.is_none() {
        if self.made.is_none() {
        ImplicitBinder {
        kind << 32 | u64::from(n)
        kind.is_implicit().then(|| ImplicitBinder {
        kind: Coercion,
        labels: Option<Labels>,
        let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = self;
        let (kind, n) = match self.0 {
        let (least, over) = l.summands();
        let (mut all, mut todo) = (KLevel::constant(0), vec![(self, 0u64)]);
        let (mut mean, mut all) = (Vec::new(), Vec::new());
        let (mut out, mut stack, mut kids) = (Vec::new(), roots.to_vec(), Vec::new());
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let (mut todo, mut done) = (vec![Down(self)], Vec::new());
        let (mut todo, mut seen) = (vec![r], crate::hash::Set::new());
        let (reached, all) = (self.reached_from(roots), 0..self.nodes.len() as u32);
        let (to, names, lent) = (self.nodes.len() as u32, names.into(), lent.into());
        let (TuplePat::Tuple(ps) | TuplePat::Record(_, ps)) = self else {
        let above = |(p, up): &(antt_terms::level::LevelParam, u64)| match up {
        let all = &self.seldom.as_deref()?.guests;
        let all = self
        let Ast {
        let at = self.span(name);
        let begun = blocks
        let block = few
        let blocks = self.seldom.as_deref().map_or(&[][..], |few| &few.blocks);
        let blocks = self.seldom.as_deref().map_or(&[][..], |few| &few.blocks);
        let by = self.push(at, self.get(name).clone());
        let by_a_plugin = |r: TmRef| makers.get(r.0 as usize).is_some_and(Option::is_some);
        let by_a_plugin = |r: TmRef| makers.get(r.0 as usize).is_some_and(Option::is_some);
        let calls = self.terms().filter_map(|t| match t {
        let counts = match or_nested {
        let deep = match self {
        let entries = self.among_the_arguments_of_tactics();
        let flat = match self {
        let foreign: Vec<_> = if built { vec![all] } else { runs.collect() };
        let guest = Guest {
        let here = self.nodes.iter().filter(|(_, tm)| tm.is_a_probe());
        let innermost = self
        let innermost = self.runs().iter().find(|m| m.from <= r.0 && r.0 < m.to);
        let leaf = |p: &Pat| match p {
        let made = self.seldom.as_deref().map_or(&[][..], |few| &few.made_for);
        let makers = self.makers();
        let makers = self.makers();
        let members = (members.iter())
        let mut all = binders.to_vec();
        let mut all = vec![0; self.nodes.len()];
        let mut copy = Ast {
        let mut entries = crate::hash::Set::new();
        let mut found = Vec::new();
        let mut from = vec![None; self.nodes.len()];
        let mut kids = Vec::new();
        let mut kids = Vec::new();
        let mut last = None;
        let mut of = vec![None; self.nodes.len()];
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut reached = vec![false; self.nodes.len()];
        let mut seen = vec![false; self.nodes.len()];
        let mut seen = vec![false; self.nodes.len()];
        let mut seen = vec![false; self.nodes.len()];
        let mut stack: Vec<(TmRef, Vec<GlobalId>)> =
        let mut stack: Vec<TmRef> = roots.to_vec();
        let mut todo = std::mem::take(ps);
        let mut todo = vec![self];
        let mut todo = Vec::from_iter(calls.flatten().copied());
        let mut todo = Vec::new();
        let mut todo = Vec::new();
        let mut todo = Vec::new();
        let mut written: crate::hash::Map<TmRef, TmRef> = Default::default();
        let number = (!said).then(|| Level::Num(u32::try_from(least).unwrap_or(u32::MAX)));
        let plain = match self {
        let pop = |done: &mut Vec<Cof>| Box::new(done.pop().expect("a child's copy"));
        let pop = |done: &mut Vec<Level>| Box::new(done.pop().expect("a child's copy"));
        let runs = self.runs().iter().map(|m| m.from..m.to);
        let said = over.iter().any(|it| it.1 >= least);
        let shift = self.nodes.len() as u32;
        let Some(few) = &mut self.seldom else { return };
        let Some(few) = &self.seldom else { return all };
        let Tm::Lam(binders, body) = self.get(r) else {
        let to = self.nodes.len() as u32;
        let to = self.nodes.len();
        let unwritten = &mut self.seldom_mut().unwritten;
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        let unwritten = self.seldom.as_deref().map_or(&[][..], |few| &few.unwritten);
        let up = |&(p, n): &(LevelParam, u64)| own_level(bounds, p.0).plus(u32::try_from(n).ok()?);
        let within = blocks.iter().filter(|(block, _)| seen.contains(block));
        let written = |p: &ArgPat| !matches!(p, ArgPat::Named(x, _) if x.tok.is_inserted());
        line: TmRef,
        line: TmRef,
        lists: &dyn Fn(GlobalId, u32) -> Vec<bool>,
        match &mut self.nodes[r.0 as usize].1 {
        match &mut self.nodes[r.0 as usize].1 {
        match &mut self.nodes[r.0 as usize].1 {
        match (&self.con, &self.pats[..]) {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.0 {
        match self.0 {
        match self.0 {
        match self.0 {
        match self.get(r) {
        matches!(self, BinderKind::Implicit | BinderKind::Instance)
        matches!(self, Tm::Head(Head::Hole { contents, .. }) if contents.is_some())
        matches!(self.0, Id::At(_) | Id::Given(_))
        matches!(self.0, Id::Generated(_) | Id::Inserted(_))
        matches!(self.0, Id::Inserted(_))
        matches!(self.get(r), Tm::OpApp { args, .. } if args.iter().any(Option::is_none))
        members: Vec<TmRef>,
        motives: Vec<TmRef>,
        mut body: TmRef,
        name: Option<TokIx>,
        name: TokIx,
        name: TokIx,
        name_at: Span,
        name_of: impl Fn(GlobalId) -> String,
        names: Vec<(BinderId, String)>,
        of
        Ok(all.into())
        op: Head,
        options: Vec<(u32, u64)>,
        or_nested: bool,
        or_nested: bool,
        out
        out
        out
        own: &dyn Fn(GlobalId, &Passes) -> Option<usize>,
        own: Option<TmRef>,
        p
        parts: Vec<Span>,
        parts: Vec<TuplePat>,
        pat: LetPat,
        pats.split_at(pats.iter().rposition(written).map_or(0, |k| k + 1))
        pats: Vec<ArgPat>,
        r: TmRef,
        r: TmRef,
        r: TmRef,
        r: TmRef,
        reached
        repeats: bool,
        return passes.clone();
        roots: &[TmRef],
        s: TmRef,
        s: TmRef,
        s: TmRef,
        scrut: Option<TmRef>,
        self,
        self.brought().binary_search_by_key(&r.0, |b| b.0).is_ok()
        self.get(t).for_each_ref(&mut |r| {
        self.made.as_ref().map_or(&[], |runs| &runs.0)
        self.name == spelled && self.instance == label.instance
        self.nodes.is_empty()
        self.nodes.iter().map(|(_, tm)| tm)
        self.nodes.iter_mut().map(|(_, tm)| tm)
        self.nodes.len()
        self.nodes.push((span, tm));
        self.nodes.truncate(len);
        self.nodes[r.0 as usize].0
        self.nodes[r.0 as usize].1 = tm;
        self.replace(name, Tm::Brought { by, members });
        self.runs().iter().filter_map(|m| match &m.by {
        self.seldom.as_deref().map_or(&[], |few| &few.brought)
        self.seldom.as_deref().map_or(&[], |few| &few.guests)
        self.seldom.as_deref()?.instances.as_deref()
        self.seldom.as_deref()?.refused_for_a_form.as_ref()
        self.seldom.as_ref().map_or(&[], |few| &few.probes_dropped)
        self.seldom.get_or_insert_default()
        self.seldom_mut().blocks.push((r, at));
        self.seldom_mut().derives_nothing = true;
        self.seldom_mut().guests.push(guest);
        self.seldom_mut().instances = Some(std::sync::Arc::new(instances));
        self.seldom_mut().level_bounds.push((k, least));
        self.seldom_mut().refused_for_a_form = Some((why, of));
        self.seldom_mut().whole_paths.push(r);
        self.terms().any(|t| match t {
        self.tree
        self.tree = tree;
        shape: u32,
        shift
        Some(all)
        span: Span,
        stay: &dyn Fn(TmRef, GlobalId, &Passes) -> bool,
        tactic: GlobalId,
        take(self, &mut todo);
        take(self, &mut todo);
        take(self, &mut todo);
        taken: impl Fn(&str) -> bool,
        TmRef(self.nodes.len() as u32 - 1)
        true
        true => all.by_way_of(&joined(passes.fewest())),
        tubes: Vec<Tube>,
        tubes: Vec<Tube>,
        ty: Option<TmRef>,
        ty: TmRef,
        ty: TmRef,
        unwritten.binary_search_by_key(&r.0, |u| u.0).is_ok()
        unwritten.extend((from..to).map(|r| TmRef(r as u32)));
        unwritten.truncate(unwritten.partition_point(|r| (r.0 as usize) < from));
        use antt_tree::syntax::Marks;
        use Derived::*;
        use Step::{Down, Up};
        use Step::{Down, Up};
        use Step::{Down, Up};
        use Step::{Down, Up};
        val: TmRef,
        while let Some((l, above)) = todo.pop() {
        while let Some((more, under)) = self.rest_of_a_lambda(body, or_nested) {
        while let Some((r, mut unfolded)) = stack.pop() {
        while let Some(arg) = todo.pop() {
        while let Some(c) = todo.pop() {
        while let Some(mut c) = todo.pop() {
        while let Some(mut l) = todo.pop() {
        while let Some(mut p) = todo.pop() {
        while let Some(mut p) = todo.pop() {
        while let Some(part) = todo.pop().filter(|_| !blocks.is_empty()) {
        while let Some(r) = roots.pop() {
        while let Some(r) = stack.pop() {
        while let Some(r) = stack.pop() {
        while let Some(step) = todo.pop() {
        while let Some(step) = todo.pop() {
        while let Some(step) = todo.pop() {
        while let Some(step) = todo.pop() {
        while let Tm::Pi(binders, rest) = self.get(t) {
        within.fold(self.span(r), |all, (_, at)| all.join(*at))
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
        } = self;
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
    #[inline(never)]
    #[inline]
    ) -> (Vec<LamBinder>, TmRef) {
    ) -> Option<(&[LamBinder], TmRef)> {
    ) -> String {
    ) -> Vec<(Span, GlobalId, Vec<GlobalId>)> {
    ) -> Vec<(TmRef, GlobalId, bool)> {
    ) {
    ) {
    // (one that is too large stays so, for the use to refuse)
    // ---- only while a left-hand side is being resolved (unreachable from a finished group's
    // roots, though the nodes stay in its arena): what an
    // unbound name, `_`, `(x → h)`, a tuple or a `{x = p}` argument become in pattern position,
    // until the resolved tree is read back as a [`Pat`] (a tuple's and a `{x = p}`'s are emptied then)
    /// ([`crate::names::given_way`]).
    /// ([`crate::token::Tokens::binder_id`]).
    /// ([`crate::token::Tokens::binder_id`]).
    /// (`crate::session::entry::Entry::term`), for the session to tell with the arena's group. Empty in a file's group, which its own scope
    /// (for the resolution table and hover), and one argument per hole of its pattern, left to
    /// (spec §2.4)
    /// [`Ast::as_built`]
    /// [`Ast::children`] walks by this table; [`Tm::map_refs`] is its in-place twin, by which
    /// [`Ast::graft`] shifts, and must visit the same places in the same order.
    /// [`Ast::instances_told`]
    /// [`Ast::instances`]. Arenas are compared without it, and no key is made of it
    /// [`Ast::level_bounds`]
    /// [`Ast::refused_for_a_form`]
    /// [`Ast::with_its_blocks`]: the node that each `do` block stands for, and the place of the whole block. Arenas are compared without it, and no key is made of it
    /// [`crate::build::Builder::group`] alone calls it.
    /// [`crate::session::entry::Built::derives_nothing`]
    /// [`LamBinder::Record`]
    /// [`Seldom::brought`].
    /// [`Self::terms`], to be changed in place.
    /// [`Tm::for_each_ref`]'s twin over a node being rebuilt: `f` may rewrite each reference in
    /// `((p , q) : A)` or `(record { x = p } : A)`: the parts and the type. `labels` is `None` for a tuple pattern; for a record's it has one label for each part, as in
    /// `(a : A) × B × …`: flat, n ≥ 2, the last component a binder like the others (its name,
    /// `(p , q , …)` at an argument or field of a `×` type: irrefutable itself (the record's
    /// `(x → h)`: a recursive field and its hypothesis
    /// `(ī : 𝕀) → A [sys]` with an `𝕀`-only telescope: the extension type (spec §4.3)
    /// `(φ)` — a cofibration where a term stands
    /// `.f` on a prefix; resolved against the prefix's type by the elaborator
    /// `.k`
    /// `?` / `?name` / `{! e !}`: the hole's name if written and its candidate contents if given
    /// `[φ]` as a domain: `ty` is a `Prf` node; anonymous
    /// `[φ]` standing as a type
    /// `_`
    /// `_`
    /// `_`, or `?ℓN` as antt prints a level that is not yet decided: a level that is left to inference
    /// `A [ φ ↦ u | … ]` elsewhere: the cubical subtype
    /// `ap_c` for the constructor this global is
    /// `at`, with each `do` block whole that begins in it.
    /// `binders` with those of the rest of their λ, and its body.
    /// `built`: a front end made all of the arena.
    /// `coe r s (i. A) a`: along a line of types
    /// `crate::plugin::Plugin::describe`
    /// `e` was made before the one around it, so it has been dealt with when `e` is put in that one's place.)
    /// `e`, as if the brackets were parentheses
    /// `fcoe r s (i. X p̄ ē) a`: between the indices of a data type, along a line in which its parameters do not vary
    /// `instance x`
    /// `None`: no instance is in scope, and the group marks and binds none.
    /// `noted` of the module telescopes that were grafted in ([`Ast::graft`])
    /// `record r { f = e; … }`: the value `r`, and the fields that are given anew
    /// `record { f : A; g as x : B f }`: a record type with no name. Each binder is named and explicit, none repeats, and it binds its field in the
    /// `record { x = p; y = q }`, as [`LamBinder::Record`]
    /// `record { x = p; y = q }`: the labels as written, and the part for each ([`TuplePat::Record`])
    /// `record { x = p; y = q }`: the labels in the order written, each a name or a numeral, and as many parts. It binds its names left to
    /// `record { x = p; y = q }`: where it stands, the labels in the order written, and as many parts, each as a tuple's
    /// `tail_c_d`: constructor `c`'s field tail after its dependent position `d`, moved into the
    /// `tcoe r s (i. X p̄) a`: along the parameters of a data type that has indices. The line is the data type applied to its
    /// `unfold ḡ in e` (spec §4.15): each `g` with where it is written, as on an `unfolding` line (`scope::Sealing`)
    /// `what` as this plug-in's fault, at the use.
    /// `Y.below`
    /// `Y.Below`, the course-of-values memo type
    /// `Y.discrete_by_fields`
    /// `Y.NoConfusion`, `Y.no_confusion`, `Y.diag`, `Y.ap_c`, `Y.tail_c_d`, `Y.Below`, `Y.below`,
    /// `Y.rec_below` — recursion through the memo (GMM's `rec`; named apart from a primitive
    /// `Y.rec_below`, `Y.set_by_fields`, `Y.discrete_by_fields` — a definition the elaborator derives
    /// `Y.set_by_fields`
    /// `{name : …}`
    /// `{x = e}` or `⦃x = e⦄`
    /// `{x}` or `{x = y}`, or either in `⦃ ⦄`: the implicit's label, and the name bound (the same token for a pun)
    /// `{ℓ, …}`
    /// `ℓ + n`; a written chain `ℓ + m + n …` is ONE node holding the (exact) sum, so its depth
    /// `← e`: an entry of a tactic's list under the mark
    /// `∀ i. φ` (binds `i` in `φ`)
    /// `⦃x : A⦄`
    /// `𝔽`
    /// `𝕀`
    /// A `module _` block around this place declares the sort, and the name is written with the module's whole path, `lib.Own.Y.no_confusion`: it is meant as [`Head::FromOutside`] means an item.
    /// a call of a tactic (spec §4.13; [`crate::tactic`])
    /// a constructor applied to patterns (`{x = p}` arguments named)
    /// A constructor pattern's arguments: those of the text, and behind them the names that antt gave the fields `⦃x⦄` which the text passes over.
    /// A copy of the nodes before `len`.
    /// a definition, sort, record or projection function (applied to parameters by ordinary
    /// a definition, sort, record or projection function that a `module _` block around this place declares, written by its module's whole path, `lib.Own.f`: it is meant as
    /// A definition: the pattern is what its call computes to (`crate::elab::written_out`).
    /// a function of an enclosing clause's `where` block, by the token of its signature's name:
    /// a hole with nothing in it
    /// a host's variable that lists the arguments for a module ([`crate::build::Var::gives`])
    /// a member of the group being scoped that the kernel has not admitted yet, by the token
    /// a name for each: the admitted ones in scope, then the group's `where`-bound ones
    /// A number of its own for each id but [`BinderId::NONE`], for a table keyed on ids.
    /// a numeral, always read as a number and never as an end of the interval: its decimal digits
    /// a plug-in, called for one use of its syntax
    /// a quoted text, in its one spelling, quotes and all (`antt_text::quoted::write`)
    /// A set's name in a tactic's list, written out (spec §4.13, "Named sets"): `by` is the name as it stands there, and `members`
    /// a system standing alone: a partial element
    /// a Π/λ/let/pattern/interval/cofibration-bound variable
    /// an interval expression where a term stands; `0` and `1` are an end of the interval or the
    /// an opened name heading an operator application: the field `.f` (by the token that names
    /// an operator application: the operator's head, the span of each name part as written
    /// an overloaded constructor name: every constructor so named in scope; elaboration picks
    /// and each is noted as it returns: so of the runs that hold a node the first noted is the
    /// and parameters as arguments
    /// and with whether it is marked `←`. The new nodes have the name's place. What refers to `name` goes on doing so.
    /// antt, which a plug-in or a host asked to read this stretch of the text as a term
    /// Append a copy of every node of `other`, its internal references shifted to their new
    /// application), and what the `use` line that brought its name passes to it
    /// application: to an explicit argument, an implicit one by name, or level arguments
    /// are the bare names of the set's members, which stand in its place, each perhaps under [`Tm::Back`]. The session makes it of
    /// are visited (not a group's module-telescope copies); constructors in patterns are not nodes.
    /// as an operator. The scope checker rewrites it into [`Head::ProjOf`] before the sequence is
    /// As one number, for [`antt_text::show::Step::Let`].
    /// binds several.
    /// builder too). No other arena of its entry, and so of its module, has it; 0 only in an arena that holds nothing. With a node's number it
    /// by the type checked against (spec §4.5)
    /// Call `f` on every reference this node holds to another node, in a fixed order.
    /// checker tells. It is no part of what the arena says: arenas are compared without it, and no key is made of it.
    /// declarations, so each field added to `Ast` makes such nests shallower (docs/elaborator/messages-as-data.md, section 6). A new list that is mostly empty goes in [`Seldom`].
    /// Drop the nodes from `len` on (nothing may refer to them).
    /// elaborated exactly as the postfix projection `of.f` is
    /// eliminator's usual `rec`)
    /// end gives `0` and `1` too (`Group::numeral`)
    /// error, matches §11.9), a sibling of a `mutual` block, a data sort or an earlier constructor inside
    /// Every name that an `unfold … in` below `roots` opens, with its place, in no particular order. A node that a plug-in made is passed over.
    /// Every node below `roots` that names a global as a head or as an applied operator (a section included), a constructor too: the node's span (an operator's first
    /// Every node below `roots` that names, as a head or as an applied operator (a section
    /// everywhere else
    /// For a derived name `own` and `stay` are asked of its data type. Left as they are: a name that passes terms, a section, a bare name among a tactic's arguments, which may be no term there, and the names that `stay`.
    /// for an anonymous binder (only), where the token that marks it stands (`→`, `×`, `[`)
    /// for data sort `Y` (spec §6.7, Appendix B): resolved by the sort; whether it exists for
    /// For each node its [`antt_tree::syntax::Marks`], as far as the arena's lists say them, and `rest` on those that antt made. Empty: none has any.
    /// For each node that antt read from a stretch of the text for a plug-in or a host, that stretch. Empty if no run of nodes is noted.
    /// For each node, the plug-in that made it, if one did. Empty if no run of nodes is noted.
    /// have any, and an arena is moved about inside its group.)
    /// if any, unused); a parenthesized `(B × C)` component stays a nested `Times`
    /// in the parameters of each `module _` block around, outermost first
    /// included), a pending sibling declared by one of `toks`: the node's span (an operator's first
    /// innermost.
    /// is never the chain's length (`scope::Scoper::level`)
    /// it has one.
    /// it in the `open`'s list) projected from the opened value `of`, rebuilt at this use —
    /// its contents are complete (mixfix resolution assembles `×` chains after its climb).
    /// Its left side as one pattern.
    /// Its value as a bound, where `earlier` are the parameters that it may name. `None`: it holds a blank, names another, or is larger than a text may write.
    /// Keeps `said`, which the scope checker noted in a term that it has just read into this arena for a front end.
    /// lists contribute none. A reference that equals the one before it is pushed once (the type of a group `(x y : A)`), so that a walk does not double at each nested group.
    /// made it.
    /// Make of each probe `{! e !}` what `how` says of its place ([`Probed`]). `e` in
    /// Makes of the node `name`, a set's bare name in a tactic's list, a [`Tm::Brought`] with these members, each as a text names it
    /// module telescope scoped once at its header is grafted into each group's arena this way.)
    /// name part) and that token, each node once, in no particular order. Only nodes below `roots`
    /// name part), the global, and what the `unfold … in`s around the node name. In no particular order. A node that stands in two places counts once, with the `unfold … in`s of
    /// name's.
    /// None: a case `x ↦ e` or `_ ↦ e`, whose one pattern is that name or blank.
    /// Note that the nodes from number `from` on were made while `by` was at work. The calls nest,
    /// Notes that `r` is what the `do` block at `at` stands for.
    /// Notes that the constructor `r` is meant as other modules see it, as [`Head::FromOutside`] means an item.
    /// Notes that the nodes from number `from` on are a [`Guest`]'s.
    /// Notes that the nodes from number `from` on were made for what the text means and does not write.
    /// number, by what is expected
    /// Of a group's first arena: its refusal, unless each `unfold … in` that other modules meet turns out to be one that they need not open; and what those open beyond the line.
    /// of a λ after a binder, and the value of an `open` line, built again at each use. Each has the place of the text that it was made for. It is no part of what the arena says: arenas are compared
    /// other modules see it. [`Head::Global`] stands for the item at the blocks' own variables; this takes the blocks' level parameters
    /// other node.
    /// Overwrite node `r`'s term, keeping its span: for a pass that must hand out a node before
    /// parameters alone: a family, not a type
    /// place (same places, same order).
    /// positions; returns the shift, to apply to any reference into `other` held outside it. (A
    /// record's component is no recursive field). With no component it is a `_` that no text has: where the call of a [`PatHead::Def`] has an argument again
    /// refusal as the error
    /// Replaces by `𝕀`, which refers to nothing, each node that a front end made, or had antt read, and then dropped. A group's key goes by what `roots` reach, and some passes go over the whole arena.
    /// returned (scope/ops.rs `resolve_seq`), so the elaborator never sees it.
    /// right as written, whatever the order of the type's fields
    /// right — `None` for a hole a *section* leaves open, over which the elaborator λ-abstracts
    /// scrutinee side's types (§6.7)
    /// shape, whether it stands at a list's place.
    /// Such a definition, written out, with the constructor that heads its value. With none it stands round a tuple or the empty record, its one argument. No text and no host makes one.
    /// tells the node from every other of the module, whatever their places: a host may build many nodes at one span. Whoever lays
    /// text can write, is left): the read-back consumes each such node once; moved, not copied, so
    /// text spells: a generated one is mentioned only through its `Var`.
    /// text that the scope checker refused, with its refusal: made only for a probe's contents (spec §4.7). Elaborating it gives the
    /// that a tuple pattern costs its size and not the square of its nesting depth. `None` for any
    /// that declares it: the function itself inside its own clauses (a structural call or an
    /// that sort (not for an indexed family or a HIT) is for elaboration to say
    /// The [`Guest`] that `r` is a node of.
    /// The arena's number in its module.
    /// The arena's number, which the builder that made it gave it ([`crate::build::Builder::group`]: antt's scope checker makes its arenas through a
    /// The arguments of tactics' calls, and the parts of the lists among them.
    /// The binder of a given name: the `n`-th, from 0, of its table's names that stand in no text
    /// The binder that antt inserts for a `⦃x⦄` of a signature or a constructor that the text does not name. `n`: its token's number ([`TokIx::is_inserted`]).
    /// The binder whose name is the `n`-th generated name of its table
    /// The binder whose name is written at `at`.
    /// The binder whose name is written at byte `offset`.
    /// The binder's number among its table's names that stand in no text (given or generated), if
    /// The binders and the body of `r`, if it is the rest of a λ: each binder, or group with one type, has a node ([`crate::build::Group::lam`]).
    /// The calls of plug-ins that made nodes here.
    /// The cofibration that node `r` holds, taken out of it.
    /// the constructors that are written by their module's whole path inside a block that declares them, in rising order. The text is in the key
    /// The constructors that have the name. With none: the empty record, where the call of a [`PatHead::Def`] has `tt`.
    /// the declaration's constructor types
    /// The direct subterms of node `t`, pushed onto `kids`; pattern nodes and `{ℓ̄}` level-argument
    /// the elaborator lifts it to a global over the clause's pattern variables and applies it to
    /// The entries of the lists of the arena's tactic calls that are bare names of globals: the name's node, its global, and whether
    /// the entry is marked `←`. `lists`: of a tactic and the number of one of its shapes, for each argument of a call by that
    /// the export's own name
    /// the first place met. A node that a plug-in made is passed over, and what antt read for the plug-in below it is not: that is the author's text.
    /// the group declares something `pub`
    /// the group's binders in `⦃ ⦄`, and those of `let instance`
    /// the host lists instances for it, and it is not read under them; what is pasted into it may be
    /// The id of a context slot that no variable of the scoped tree refers to.
    /// The instances that `use` lines which are read after the header have brought or hidden, where each block around the group begins and at the group.
    /// The item with nothing from a `use` line.
    /// the k-th level parameter in scope (anonymous-module levels first, then the declaration's)
    /// The level parameters that are declared as `h ≥ ℓ`, each by its number, with the bound: those of the blocks around first.
    /// The lists, to add to. (Whoever has nothing to add does not ask: the box is made here.)
    /// the module that exports it
    /// The name that a text writes for it behind its data type. `name_of` gives a constructor's name, and `taken` says whether the type has a constructor of a name
    /// the name when it takes the group in ([`Ast::bring`]). No front end builds one.
    /// The node for which [`Self::write_out_what_names_pass`] made `t`, or `t`.
    /// The nodes that antt made for what the text means and does not write ([`Ast::made_for_no_text`]), in rising order: what a look-up goes by, the operator of a `do` block, the rest
    /// the nodes that stand for the members of sets ([`Ast::bring`]), in rising order: they stand in no text
    /// The one name token this binder binds (`_` included); `None` for a tuple pattern or a record's, which
    /// The pattern a transient `PatNest` node (`{x = p}`'s `p`, or a record's pattern) holds, moved out as a tuple's is.
    /// The pattern a transient `PatTuple` node holds, MOVED out of it (an empty tuple, which no
    /// the pattern ends in `..`, and may leave fields out
    /// The place of `r`, with each `do` block in it whole: what a block stands for has the place of its first statement alone.
    /// The position of a binder of the kind `kind` that is called `name`; `None` if it is not implicit.
    /// the probe as it is written: where a type is synthesized, `e` is part of the text
    /// the probe's place has its own span, unless it is a hole. (What a probe held stays in the arena where nothing refers to it any more. A probe inside
    /// The terms of all its nodes, reachable or not.
    /// the terms that a front end had antt read into this arena, in rising order. Arenas are compared without it
    /// The tuple or empty record round which a definition that was written out stands ([`PatHead::As`]), or else itself.
    /// The type written on this binder, if it is the first of its group to carry it.
    /// the use, delimiters included
    /// The word that it is written with.
    /// them (spec §4.12)
    /// This fixity as the printer takes it ([`antt_text::show::Home::fixities`]).
    /// those in scope that were not admitted
    /// TRANSIENT, mixfix resolution only: the `k`-th name an `open` of this file brought in, met
    /// tuple — so a component may be matched (matches §8.1); `(x → h)` cannot be a component (a
    /// types of the later ones. Beside them the LABELS, each a name or a numeral: the binder's own token, unless `as` parts the two.
    /// What [`Self::level_bounds`] come to, among `levels` parameters: a parameter in a bound stands with its own bound. `Err`: the number of one whose bound cannot be one.
    /// what a look-up there reads
    /// what antt's scope checker noted in the terms that a front end had it read into this arena
    /// What few arenas have, boxed for the same reason as `made`. The scope checker holds arenas by value in frames that recur once for each level of nested
    /// What the arena's lists say of the node `from` they say of `to`, which takes its term.
    /// what the elaborator recorded over a print goes by it. It is no part of what the arena says: arenas are compared without it, and no key is made of it.
    /// What the name passes, if it is a global's or a derived definition's.
    /// what the sort's name passes
    /// What was noted in the terms read into this arena, and in those of the module telescopes that were grafted into it.
    /// where probes stood in what a front end dropped, for the note that they were not judged
    /// Where the binder's name is written, if it is written.
    /// Where the probes `{! e !}` of the arena stand, or stood in what a front end dropped.
    /// Whether `holds` is true of the formula or of some formula in it. (A loop.)
    /// Whether `label`, whose name is `spelled`, is written for this position: the names agree, and so do the brackets (spec §4.11).
    /// Whether `r` is an operator with a place left open.
    /// Whether `r` is the use of a field that an `open` brought: a projection from a value that the scope checker put in, or an operator that is one.
    /// Whether `r` stands for a member of a set, with its mark or without: it is written in no text, and its place is the set's
    /// Whether `roots` reach each node.
    /// Whether a front end generated the binder's name, or antt inserted the binder. No text names such a binder, whatever the
    /// Whether a hole stands anywhere in the arena.
    /// Whether a node of this arena, reachable or not, names the variable `id`. (A `where` block has an arena of its own.)
    /// Whether it has one more level parameter than its data type.
    /// Whether its argument may be left out, and is given by name.
    /// Whether one of the binders with which the type `t` begins is implicit.
    /// Whether patterns stand under this one.
    /// Whether text can name the binder by its spelling: its name is written, or given.
    /// Whether what stands at the place of `r` is no text of `r`: antt made the node for what no text writes, it stands for a member of a set, or a plug-in
    /// who made which nodes, where a plug-in made some, or antt read some for a plug-in or a host ([`Ast::made`]). (Boxed: few arenas
    /// With `or_nested`, a λ that was written by itself counts too, but for the whole of a guest, which is its last node.
    /// without it, and no key is made of it.
    /// without leading zeros (zero is `"0"`). antt's own text gives those from `2` up; another front
    /// Writes out the levels that names pass: `f` becomes `f {σ, _}`, and an operator's application a call. `own`: how many levels of its own the item has behind those, or `None` if it takes none of them.
    /// η), each component any pattern again — a name, `_`, a constructor applied to patterns, a
    And(Box<Cof>, Box<Cof>),
    Annotated {
    Anon(TokIx),
    Anon(TokIx),
    Anon(TokIx),
    Antt(Span),
    Ap(GlobalId),
    App(TmRef, Arg),
    Arguments(TokIx),
    As(GlobalId, Vec<GlobalId>),
    At(u32),
    Back(TmRef),
    Bare,
    Below,
    BelowTy,
    Blank,
    blocks: Vec<(TmRef, Span)>,
    Brought {
    brought: Vec<TmRef>,
    by: Maker,
    Coe {
    Coe,
    Cof(Cof),
    Cof,
    Com {
    Con {
    Con(Vec<GlobalId>),
    Con(Vec<GlobalId>),
    Def(GlobalId),
    Derived(Box<DerivedFor>),
    derives_nothing: bool,
    Diag,
    Dim(Dim),
    Discrete,
    Elim {
    Eq(Dim, Dim),
    Explicit(Pat),
    Explicit(TmRef),
    Explicit,
    Ext(Vec<TokIx>, TmRef, Vec<Face>),
    F,
    Filled,
    fn brought(&self) -> &[TmRef] {
    fn clone(&self) -> Cof {
    fn clone(&self) -> Level {
    fn clone(&self) -> Pat {
    fn clone(&self) -> TuplePat {
    fn deref(&self) -> &[TokIx] {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn eq(&self, _: &Label) -> bool {
    fn eq(&self, other: &Ast) -> bool {
    fn eq(&self, other: &Cof) -> bool {
    fn eq(&self, other: &Level) -> bool {
    fn eq(&self, other: &Pat) -> bool {
    fn eq(&self, other: &TuplePat) -> bool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn free_by_a_loop(&mut self) {
    fn is_a_probe(&self) -> bool {
    fn nests(&self) -> bool {
    fn noted_as(&mut self, from: TmRef, to: TmRef) {
    fn runs(&self) -> &[Made] {
    fn seldom_mut(&mut self) -> &mut Seldom {
    Forall(TokIx, Box<Cof>),
    Formal,
    from: u32,
    FromOutside(GlobalId),
    Generated(u32),
    Given(u32),
    Global(GlobalId, Passes),
    guests: Vec<Guest>,
    Hcom {
    Head(Head),
    Hole {
    Hyp(TokIx, TokIx),
    I,
    if bounds.is_empty() {
    Implicit {
    Implicit,
    InS(TmRef),
    Inserted(u32),
    Instance(TokIx),
    Instance,
    instances: Option<std::sync::Arc<Instances>>,
    instances_told: Vec<InstanceTold>,
    IsSet,
    Lam(Vec<LamBinder>, TmRef),
    let all = Passes::by(joined(passes.steps()));
    let joined = |steps: &[Step]| match steps {
    let one = |l: &KLevel| {
    Let {
    level_bounds: Vec<(u32, Level)>,
    Levels(Vec<Level>),
    Local(BinderId),
    made: Option<Box<Runs>>,
    made_for: Vec<(TmRef, TmRef)>,
    match passes.fewest().len() < passes.steps().len() {
    Max(Box<Level>, Box<Level>),
    Name(TokIx),
    Name(TokIx),
    Name(TokIx),
    Named(ArgLabel, Pat),
    Named(ArgLabel, TmRef),
    NoConfusion,
    NoConfusionFn,
    nodes: Vec<(Span, Tm)>,
    None,
    noted: Vec<crate::scope::PatternRead>,
    noted_above: Vec<crate::scope::PatternRead>,
    Num(u32),
    Numeral(std::sync::Arc<str>),
    One,
    OpApp {
    Opened { k: u32 },
    Or(Box<Cof>, Box<Cof>),
    OutS(TmRef),
    Param(u32),
    PatAnon(TokIx),
    PatHyp(TokIx, TokIx),
    PatNest(Pat),
    PatTuple(Vec<Pat>),
    PatVar(TokIx),
    Pi(Vec<Binder>, TmRef),
    Piece::{Field, Tree, Trees},
    Placeholder,
    Plugin(std::sync::Arc<ByPlugin>),
    Plus(Box<Level>, u64),
    Prf(Cof),
    probes_dropped: Vec<Span>,
    Proj(TmRef, TokIx),
    ProjN(TmRef, u32, Label),
    ProjOf { of: TmRef, field: TokIx },
    pub above_blocks: Vec<InScope>,
    pub assoc: Assoc,
    pub at: Span,
    pub at: Span,
    pub binders: std::sync::Arc<crate::hash::Set<BinderId>>,
    pub body: TmRef,
    pub body: TmRef,
    pub body: TmRef,
    pub cof: Cof,
    pub cof: Cof,
    pub cof_span: Span,
    pub cof_span: Span,
    pub con: PatHead,
    pub con_span: Span,
    pub const fn at_byte(offset: u32) -> BinderId {
    pub const NONE: BinderId = BinderId(Id::None);
    pub dim: TokIx,
    pub export: String,
    pub fn at(at: crate::span::Span) -> BinderId {
    pub fn bound(&self) -> Option<TokIx> {
    pub fn for_the_printer(self) -> antt_text::show::Fixity {
    pub fn get(&self, r: TmRef) -> &Tm {
    pub fn global(g: GlobalId) -> Head {
    pub fn in_braces(name: impl Into<String>) -> ImplicitBinder {
    pub fn is_empty(&self) -> bool {
    pub fn is_generated(self) -> bool {
    pub fn is_implicit(self) -> bool {
    pub fn keyword(self) -> crate::token::Rw {
    pub fn len(&self) -> usize {
    pub fn nameable(self) -> bool {
    pub fn of(kind: BinderKind, name: &str) -> Option<ImplicitBinder> {
    pub fn passes(&self) -> Option<&Passes> {
    pub fn pattern(&self) -> Pat {
    pub fn place(self) -> Option<u32> {
    pub fn push(&mut self, span: Span, tm: Tm) -> TmRef {
    pub fn span(&self, r: TmRef) -> Span {
    pub fn takes(&self, label: ArgLabel, spelled: &str) -> bool {
    pub fn truncate(&mut self, len: usize) {
    pub fn written_type(&self) -> Option<TmRef> {
    pub from: u32,
    pub from_outside: bool,
    pub here: InScope,
    pub instance: bool,
    pub instance: bool,
    pub instances_aside: bool,
    pub kind: BinderKind,
    pub lent: std::sync::Arc<[crate::scope::OpenedHere]>,
    pub level: u32,
    pub marker: Option<Span>,
    pub module: String,
    pub name: Option<TokIx>,
    pub name: String,
    pub names: std::sync::Arc<[(BinderId, String)]>,
    pub names: Vec<TmRef>,
    pub not_admitted: Vec<TmRef>,
    pub passes: Passes,
    pub pats: Vec<ArgPat>,
    pub plugin: String,
    pub public: bool,
    pub read: crate::records::Read,
    pub repeats: bool,
    pub rest: bool,
    pub sort: GlobalId,
    pub tok: TokIx,
    pub told: std::sync::Arc<crate::scope::Told>,
    pub ty: TmRef,
    pub which: Derived,
    pub written: Vec<TokIx>,
    pub(crate) const fn generated(n: u32) -> BinderId {
    pub(crate) const fn given(n: u32) -> BinderId {
    pub(crate) const fn inserted(n: u32) -> BinderId {
    pub(crate) fn a_name_passes(&self) -> bool {
    pub(crate) fn among_the_arguments_of_tactics(&self) -> crate::hash::Set<TmRef> {
    pub(crate) fn any(&self, holds: impl Fn(&Cof) -> bool) -> bool {
    pub(crate) fn as_a_bound(&self, earlier: &[KLevel]) -> Option<KLevel> {
    pub(crate) fn as_built(&self, t: TmRef) -> TmRef {
    pub(crate) fn binds_an_implicit(&self, mut t: TmRef) -> bool {
    pub(crate) fn blamed(&self, what: impl std::fmt::Display) -> String {
    pub(crate) fn bound_level(&mut self, k: u32, least: Level) {
    pub(crate) fn bring(&mut self, name: TmRef, members: &[(Head, bool)]) {
    pub(crate) fn children(&self, t: TmRef, kids: &mut Vec<TmRef>) {
    pub(crate) fn definitions_named(
    pub(crate) fn derive_nothing(&mut self) {
    pub(crate) fn derives_nothing(&self) -> bool {
    pub(crate) fn for_each_ref(&self, f: &mut dyn FnMut(TmRef)) {
    pub(crate) fn forget_what_was_dropped(&mut self, roots: Vec<TmRef>, built: bool) {
    pub(crate) fn graft(&mut self, other: &Ast) -> u32 {
    pub(crate) fn guest(&self, r: TmRef) -> Option<&Guest> {
    pub(crate) fn guests(&self) -> &[Guest] {
    pub(crate) fn has_a_hole(&self) -> bool {
    pub(crate) fn has_a_level_more(self) -> bool {
    pub(crate) fn instances(&self) -> Option<&Instances> {
    pub(crate) fn instances_told(&self) -> &[InstanceTold] {
    pub(crate) fn is_a_section(&self, r: TmRef) -> bool {
    pub(crate) fn is_an_opened_field(&self, r: TmRef) -> bool {
    pub(crate) fn is_brought(&self, r: TmRef) -> bool {
    pub(crate) fn is_inserted(self) -> bool {
    pub(crate) fn is_meant_from_outside(&self, r: TmRef) -> bool {
    pub(crate) fn key(self) -> u64 {
    pub(crate) fn level_bounds(&self) -> &[(u32, Level)] {
    pub(crate) fn levels_at_least(&self, levels: usize) -> Result<LevelBounds, u32> {
    pub(crate) fn made(&mut self, from: u32, by: Maker) {
    pub(crate) fn made_for_no_text(&mut self, from: usize) {
    pub(crate) fn makers(&self) -> Vec<Option<&std::sync::Arc<ByPlugin>>> {
    pub(crate) fn map_refs(&mut self, f: &mut dyn FnMut(&mut TmRef)) {
    pub(crate) fn marks(&self, rest: u8) -> Vec<u8> {
    pub(crate) fn meant_from_outside(&mut self, r: TmRef) {
    pub(crate) fn mentions(&self, roots: &[TmRef], toks: &[TokIx]) -> Vec<(Span, TokIx)> {
    pub(crate) fn named_in_lists(
    pub(crate) fn names_the_variable(&self, id: BinderId) -> bool {
    pub(crate) fn note(&mut self, said: Vec<crate::scope::PatternRead>) {
    pub(crate) fn noted(&self) -> (&[crate::scope::PatternRead], &[crate::scope::PatternRead]) {
    pub(crate) fn of_the_kernels(l: &antt_terms::level::Level) -> Level {
    pub(crate) fn packed(self) -> u64 {
    pub(crate) fn pattern(&self) -> &Pat {
    pub(crate) fn plugins(&self) -> impl Iterator<Item = &std::sync::Arc<ByPlugin>> {
    pub(crate) fn probes(&self) -> impl Iterator<Item = Span> + '_ {
    pub(crate) fn probes_dropped(&self) -> &[Span] {
    pub(crate) fn reached_from(&self, mut roots: Vec<TmRef>) -> Vec<bool> {
    pub(crate) fn read_by_antt(&self) -> Vec<Option<Span>> {
    pub(crate) fn read_for_a_host(
    pub(crate) fn refuse_for_a_form(&mut self, why: crate::scope::ScopeError, of: Vec<GlobalId>) {
    pub(crate) fn refused_for_a_form(&self) -> Option<&(crate::scope::ScopeError, Vec<GlobalId>)> {
    pub(crate) fn replace(&mut self, r: TmRef, tm: Tm) {
    pub(crate) fn rest_of_a_lambda(
    pub(crate) fn set_instances(&mut self, instances: Instances) {
    pub(crate) fn set_instances_told(&mut self, told: Vec<InstanceTold>) {
    pub(crate) fn set_tree(&mut self, tree: u32) {
    pub(crate) fn stands_for_a_block(&mut self, r: TmRef, at: Span) {
    pub(crate) fn stands_in_no_text(&self, r: TmRef) -> bool {
    pub(crate) fn take_cof(&mut self, r: TmRef) -> Option<Cof> {
    pub(crate) fn take_nested_pattern(&mut self, r: TmRef) -> Option<Pat> {
    pub(crate) fn take_probes(&mut self, how: &dyn Fn(Span) -> Probed) {
    pub(crate) fn take_tuple_pattern(&mut self, r: TmRef) -> Option<Pat> {
    pub(crate) fn terms(&self) -> impl Iterator<Item = &Tm> {
    pub(crate) fn terms_mut(&mut self) -> impl Iterator<Item = &mut Tm> {
    pub(crate) fn tree(&self) -> u32 {
    pub(crate) fn unfolded_below(&self, roots: &[TmRef]) -> Vec<(Span, GlobalId)> {
    pub(crate) fn unpacked(it: u64) -> BinderId {
    pub(crate) fn unwritten_number(self) -> Option<u32> {
    pub(crate) fn up_to(&self, len: usize) -> Ast {
    pub(crate) fn whole_lambda(
    pub(crate) fn with_its_blocks(&self, r: TmRef) -> Span {
    pub(crate) fn with_the_blocks_begun_at(&self, at: Span) -> Span {
    pub(crate) fn within_its_name(&self) -> &Pat {
    pub(crate) fn write_out_what_names_pass(
    pub(crate) fn written(
    pub(crate) fn written_and_passed_over(pats: &[ArgPat]) -> (&[ArgPat], &[ArgPat]) {
    RecBelow,
    Record(Labels, Vec<TuplePat>),
    Record(Labels, Vec<TuplePat>),
    Record(Labels, Vec<TuplePat>),
    Record(Span, Labels, Vec<Pat>),
    RecordLit(Vec<(TokIx, TmRef)>),
    RecordUpdate(TmRef, Vec<(TokIx, TmRef)>),
    RecTy(Vec<Binder>, Vec<TokIx>),
    Refused(Box<crate::scope::ScopeError>),
    refused_for_a_form: Option<(crate::scope::ScopeError, Vec<GlobalId>)>,
    Rest,
    seldom: Option<Box<Seldom>>,
    self,
    Sibling(TokIx),
    Sibling(TokIx),
    Sub(TmRef, Vec<Face>),
    Sys(Vec<Face>),
    Tactic {
    Tail(GlobalId, u32),
    Text(std::sync::Arc<str>),
    Times(Vec<Binder>),
    to: u32,
    to: u32,
    Total,
    tree: u32,
    Tuple(Vec<Pat>),
    Tuple(Vec<TmRef>),
    Tuple(Vec<TuplePat>),
    Tuple(Vec<TuplePat>),
    Tuple(Vec<TuplePat>),
    type Target = [TokIx];
    Type(Level),
    Typed {
    Unfold(Vec<(Span, GlobalId)>, TmRef),
    unwritten: Vec<TmRef>,
    use antt_text::{copy::own_level, show::Step};
    V([TmRef; 4]),
    Var(BinderId),
    Var(BinderId),
    Var(TokIx),
    Vin([TmRef; 3]),
    Vproj([TmRef; 3]),
    Where(TokIx),
    whole_paths: Vec<TmRef>,
    Written,
    Zero,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, Debug, Default)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
#[derive(Debug)]
#[derive(Debug)]
// A larger `Head` costs memory and nesting depth: `Tm::OpApp`, the largest node, holds one, and the scope checker's recursion keeps nodes on the stack.
// all 16; one byte more makes `Head` 32 bytes and each node 8 larger.
// Copyright 2026 Anthropic PBC
// rustc keeps `Head`'s tag in spare values of `Head::Con`'s vector, which leaves 16 bytes for each other variant. `Global` and `Hole` use
// SPDX-License-Identifier: Apache-2.0
//! Abstract syntax (spec §3.2): a declaration's terms after scope checking and fixity
//! elaborator's table, an operator application is a tree — but nothing is typed yet. Nodes
//! live in an arena per declaration ([`Ast`], indexed by [`TmRef`]); binders keep the token
//! resolution. Names are resolved — a variable is its binder's id, a global is an entry of the
//! the span the elaborator reports errors and hover types at.
//! they were written as (its text is the name, its span the binding site); every node keeps
/// (see the `Drop` below), and the derived `==` recurses.
/// (spec §4.3), recording it for hover only
/// (The order is for sorted containers: which of two binders is the inner one is not read off it.)
/// [`Ast::seldom`].
/// `c p̄ ↦ body`
/// `passes`, with each parameter that its first levels name joined with its bound, as a text's line has it.
/// `φ ↦ e`; `cof_span` is the formula's own source span (a cofibration error is reported there,
/// `φ ↦ j. u` (binds `j` in `u`)
/// a byte offset into the source text it was read from. (A front end that is not antt's parser
/// A fixity as declared.
/// A node of a declaration's [`Ast`].
/// A pattern in an argument place: explicit, or an implicit given by name (`{x}` / `{x = p}`, or in `⦃ ⦄`).
/// A term that antt read for a front end: its nodes `from..to`, its text, the names that the text has for the variables bound around it, what else is lent to it, and what its
/// A universe level as written (the kernel normalizes it).
/// An entry of the elaborator's global table (definitions, sorts, constructors, records,
/// An implicit position of a signature: its binder's name, and whether the binder is `⦃x : A⦄`.
/// An irrefutable tuple pattern `(p , q , …)`; binds its names left to right.
/// being scoped (a `mutual` sibling's constructor), by its declaring token.
/// binder — a name or `_` — has `name: Some(token)` and takes a slot in scope (unnamed when the
/// Compared by a loop, as [`Pat`] is and for the same reason.
/// Compared by a loop, as [`Pat`] is and for the same reason.
/// Compared by a loop, as [`Pat`] is and for the same reason.
/// Compared by a loop. A front end may compare two patterns on a thread with less stack than they are deep
/// Constructor-argument patterns (spec §2.3 "Patterns"); each `TokIx` binds a name.
/// Copied by a loop, as [`Pat`] is and for the same reason.
/// Copied by a loop, as [`Pat`] is and for the same reason.
/// Copied by a loop, as [`Pat`] is and for the same reason.
/// Copied by a loop. The elaborator copies a pattern deep in its own descent, where little stack
/// deep as the checking thread's stack allows and let go of it on a thread with less. The drop that
/// domain) have `name: None`: what follows them was scoped WITHOUT a slot for them, and the
/// elaborator elaborates it again for each later name under the first one's written binders
/// elaborator weakens it.
/// end generated or gave, which stands in no text, it is the name's number among such names of its
/// fields, `where`-lifted locals): what a non-local name resolves to. The table itself, and the
/// For a message to whoever built the tree: "named at byte 12 of this text".
/// Freed by a loop, as [`Pat`] is and for the same reason.
/// Freed by a loop, as [`Pat`] is and for the same reason.
/// Freed by a loop, as [`Pat`] is and for the same reason.
/// Freed by a loop. A front end that builds its groups itself ([`crate::build`]) can nest a pattern as
/// gives the place of the name in its own text: `crate::names`.) For a binder whose name a front
/// It is no part of what the term says: any two are equal, so terms are compared without it. A key has its place where a host has placed the group.
/// kernel identities behind each entry, belong to the session that admits declarations.
/// may be left, and the derived `Clone` recurses.
/// means the enclosing binder of that id.
/// node, the second with `repeats` set: the type was scoped once, under neither name, and the
/// not at the body)
/// One binder of a Π telescope or a Σ chain. `(x y : A)` gives two binders sharing one `ty`
/// One call of `crate::plugin::Plugin::build`, for the words of a refusal.
/// One declaration's term arena.
/// Printed by a loop, as [`Pat`] is and for the same reason.
/// Printed by a loop, as [`Pat`] is and for the same reason.
/// Printed by a loop, as [`Pat`] is and for the same reason.
/// Printed by a loop, for the same reason ([`deep`]).
/// scope says of names.
/// table. Every binder of a scoped tree has one, and no binder stands in
/// the compiler writes recurses: a stack frame or more for each level of nesting.
/// The constructor a pattern matches: admitted ones (possibly overloaded), or one of the group
/// The definitions that are marked `instance`, at one place.
/// the first time. A written
/// The labels of a record's pattern, in the order written.
/// The name by which an argument, a pattern or a λ's binder is given, and its brackets: `{x …}` or `⦃x …⦄`.
/// The nodes numbered `from..to` were made while `by` was at work.
/// the scope of another that has the same one. A use of a local variable holds nothing else: it
/// The token that wrote the label of an `e.k`, if a text wrote it; none in a term that a front end built. It is where a refusal of the label stands, and what the editor is told of.
/// token is `_`). Anonymous binders (`A → B`'s domain, an unnamed `×` component, a `[φ]`
/// What `let` binds.
/// What a look-up in an arena's text goes by (spec §4.11a). The session writes it when it takes the group in.
/// What one run of a declaration makes of a probe `{! e !}` (spec §4.7; [`Ast::take_probes`]).
/// Where: a block's place among those around a group, from the outermost, or `u32::MAX` for the group. The instance, what its name passes, and whether it is hidden there.
/// Which binder a local variable is bound by. For a binder whose name is written, this is where:
/// Which coercion a [`Tm::Coe`] is (spec §4.8). The three are written alike but for the word.
/// Which of a sort's derived definitions a [`Head::Derived`] names.
/// Who made a run of nodes.
const _: () = assert!(std::mem::size_of::<Head>() == 24);
enum Id {
impl ArgPat {
impl Ast {
impl BinderId {
impl BinderKind {
impl ByPlugin {
impl Case {
impl Clone for Cof {
impl Clone for Level {
impl Clone for Pat {
impl Clone for TuplePat {
impl Coercion {
impl Cof {
impl Derived {
impl Drop for Cof {
impl Drop for Level {
impl Drop for Pat {
impl Drop for TuplePat {
impl Eq for Ast {}
impl Eq for Cof {}
impl Eq for Label {}
impl Eq for Level {}
impl Eq for Pat {}
impl Eq for TuplePat {}
impl Fixity {
impl fmt::Debug for Cof {
impl fmt::Debug for Level {
impl fmt::Debug for Pat {
impl fmt::Debug for TuplePat {
impl Head {
impl ImplicitBinder {
impl LamBinder {
impl Level {
impl Level {
impl PartialEq for Ast {
impl PartialEq for Cof {
impl PartialEq for Label {
impl PartialEq for Level {
impl PartialEq for Pat {
impl PartialEq for TuplePat {
impl Pat {
impl Pat {
impl std::fmt::Display for BinderId {
impl std::ops::Deref for Labels {
impl Tm {
pub enum Arg {
pub enum ArgPat {
pub enum BinderKind {
pub enum Coercion {
pub enum Cof {
pub enum Derived {
pub enum Dim {
pub enum Head {
pub enum LamBinder {
pub enum LetPat {
pub enum Level {
pub enum Pat {
pub enum PatHead {
pub enum Tm {
pub enum TuplePat {
pub struct ArgLabel {
pub struct Ast {
pub struct Binder {
pub struct BinderId(Id);
pub struct Case {
pub struct DerivedFor {
pub struct Face {
pub struct Fixity {
pub struct GlobalId(pub u32);
pub struct ImplicitBinder {
pub struct Label(pub(crate) Option<TokIx>);
pub struct Labels {
pub struct TmRef(pub u32);
pub struct Tube {
pub use antt_text::show::Passes;
pub(crate) enum Maker {
pub(crate) enum Probed {
pub(crate) fn over_bounds(passes: &Passes, bounds: &LevelBounds) -> Passes {
pub(crate) struct ByPlugin {
pub(crate) struct Guest {
pub(crate) struct InScope {
pub(crate) struct Instances {
pub(crate) type InstanceTold = (u32, GlobalId, Passes, bool);
struct Made {
struct Runs(Vec<Made>);
struct Seldom {
use antt_terms::level::{Level as KLevel, LevelParam};
use antt_text::copy::LevelBounds;
use crate::cst::Assoc;
use crate::deep::{
use crate::span::Span;
use crate::token::TokIx;
use std::fmt;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
