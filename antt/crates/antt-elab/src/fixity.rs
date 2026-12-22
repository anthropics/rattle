

































































                                (g.level, f.level),
                                (prefix[0].op, c.op),
                                pat.push(PatElem::Hole);
                                span,
                            );
                            .all(|c| !matches!(c.pat.last(), Some(PatElem::Hole)));
                            .iter()
                            all.push(last.clone());
                            break;
                            fx.assoc = Assoc::Left;
                            h += 1;
                            if !kept[h] {
                            return self.share_no_level(
                            self.ast.push(sp, Tm::App(head, Arg::Named(x, t)))
                            }
                        !prefix || self.fixity(c.op).is_none_or(|f| (f.level as i64) >= min)
                        && nud
                        .finish(complete, parts, args, first_span, trailing_min, opener)
                        .map_err(|again| if again.wants_a_fixity() { again } else { e });
                        _ => unreachable!("matched above"),
                        _ => {}
                        Arg::Explicit(a) | Arg::Named(_, a) => pending.push(*a),
                        Arg::Levels(_) => {}
                        assoc: Assoc::Right,
                        at: 0,
                        at: 0,
                        break;
                        break; // not a led part: the caller decides what it is
                        false => self.no_operand_before(span, false),
                        fx.assoc = Assoc::Left;
                        head = self.ast.push(span, Tm::App(head, Arg::Explicit(arg)));
                        if cand.ends_in_a_part() {
                        let (arg, _) = self.nud(MIN)?;
                        let prefix = matches!(c.pat.last(), Some(PatElem::Hole));
                        let span = self.ast.span(head).join(self.ast.span(arg));
                        level.map(|f| f.level)
                        level: TIMES_LEVEL,
                        None
                        None => level = Some(f),
                        op: *op,
                        op: id,
                        open: kept.clone(),
                        open: vec![false; holes],
                        pat,
                        pat: pat.to_vec(),
                        PatElem::Hole => {
                        PatElem::Part(s) => pat.push(PatElem::Part(s.clone())),
                        return self.looser_section_as_an_operand(span, op, f.level, min);
                        return self.no_fixity(c.op, span);
                        return self.no_fixity(op, span);
                        self.match_pattern(cands, 2, span, right_min, Some(fx))?;
                        self.match_section(cand, span, right_min, Some(fx))?;
                        self.may_follow(fx, span, top, [last, opener])?;
                        self.of_a_refused_open(c.op, span);
                        SeqItem::Levels(ls, _) => self.ast.push(sp, Tm::App(head, Arg::Levels(ls))),
                        SeqItem::Named(x, t, _) => {
                        SeqItem::Operand(t) => self.ast.push(sp, Tm::App(head, Arg::Explicit(t))),
                        Some(g) if g.level != f.level => {
                        Tail::Last(last) => {
                        Tail::Link(next) => link = &self.links[&next.0],
                        true => self.leftover(span),
                        untold = cands.iter().any(Cand::ends_in_a_part);
                        || enclosing.iter().flatten().any(|p| p == text))
                        }
                        }
                        }
                        }
                        }
                    "a link is a placeholder until assembled, and reached once"
                    && (f.level as i64) < min
                    && (self.t.starting_with(true, text).next().is_some()
                    && nud.iter().any(|c| {
                    (fx, span)
                    *span,
                    .collect();
                    .filter(|c| matches!(c.pat.last(), Some(PatElem::Hole)))
                    .iter()
                    // a closed operator is an atom and so an argument; a prefix one or a led part
                    // a node is reached once: the reads that stand consume disjoint or nested
                    // a postfix operator sits in the left chain whatever its declared
                    // associativity (as a prefix one nests to the right)
                    // ends the spine (the caller reports a prefix one standing here)
                    // stretches of the sequence, and a nested one through one chain of `Sub`s
                    // the shorter operator after all: what was read as an internal hole is its
                    // trailing operand (or nothing of its); re-read it at the right level
                    a
                    all.extend(link.head.iter().cloned());
                    args.insert(0, Some(lhs));
                    args.insert(0, Some(lhs));
                    assoc: Assoc::Right,
                    assoc: Assoc::Right,
                    assoc: Assoc::Right,
                    c
                    c.at += 2;
                    Cand {
                    debug_assert!(!parts.is_empty(), "an operator use emitted twice");
                    Fixity {
                    head = match it {
                    if !complete.is_empty() && self.gave_out.is_none() && !e.wants_a_fixity() =>
                    if (f.level as i64) < min {
                    if cands.is_empty() {
                    if cands.iter().all(Cand::ends_in_a_part) {
                    if closed_only && self.candidates(next, true).is_empty() {
                    if is_prefix {
                    if self.fixity(c.op).is_none() {
                    if untold {
                    let (cand, parts, mut args) =
                    let (cand, parts, mut args) =
                    let (rhs, _) = self.expr(right_min, Some(fx))?;
                    let cand = self.candidates(&it, true).remove(0);
                    let cands = self.candidates(&it, true);
                    let cands = self.candidates(next, true);
                    let closed_only = !nud.is_empty()
                    let holes = pat.iter().filter(|e| **e == PatElem::Hole).count();
                    let it = self.take();
                    let led = self.candidates(first, true);
                    let mut fx = self.led_fixity(&cands, span)?;
                    let nud = self.candidates(next, false);
                    let pat = self.t.pattern(id);
                    let r = &nodes[*n as usize];
                    let Some(f) = fx else {
                    let Some(f) = self.fixity(c.op) else {
                    let sp = self.ast.span(head).join(it.span(self.ast));
                    let span = *span;
                    let start = self.ast.span(lhs);
                    level: f.level,
                    level: f.level,
                    level: TIMES_LEVEL,
                    lhs = self.op_app(cand, parts, args, self.ast.span(lhs));
                    lhs = self.op_app(cand, parts, args, self.ast.span(lhs));
                    lhs = self.times(None, times_at, lhs, rhs, start);
                    match &link.tail {
                    match arg {
                    match e {
                    match level {
                    matches!(self.ast.get(t), Tm::Times(v) if v.is_empty()),
                    out.push((*op, std::mem::take(parts)));
                    p
                    PatElem::Hole => unreachable!("operator names alternate holes and parts"),
                    PatElem::Part(s) => s.clone(),
                    pending.push(*f);
                    pending.push(r.start as usize..r.end as usize);
                    return match led.is_empty() {
                    return self
                    return self.finish(complete, parts, args, first_span, trailing_min, opener);
                    return self.looser_prefix_as_an_operand(span, prefix[0].op, f.level, min);
                    return self.section_needs_an_operand_on_its_left(span, op);
                    return self.sigma_type_as_a_tighter_operand(first_span, min);
                    return self.something_after_the_body_of_a_sigma_type();
                    self.match_pattern(cands, 1, span, trailing_min, opener)?;
                    self.open.truncate(save_open);
                    self.open.truncate(save_open);
                    self.pos = save_pos;
                    self.pos = save_pos;
                    t,
                    unreachable!()
                    unreachable!()
                    vec![Cand {
                    Vec::new()
                    |c| matches!((&c.pat[c.at + 1], &next), (PatElem::Part(s), Some(n)) if s == n),
                    }
                    }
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
                    })
                    },
                    },
                    };
                    };
                    };
                    };
                    }]
                !nud.is_empty()
                && !(self.next_starts_operand(MIN) && self.still_to_come(&stop_parts))
                )
                ))
                ),
                );
                .cloned()
                .cloned()
                .collect(),
                .collect();
                .collect();
                .collect();
                .collect();
                .filter(
                .filter(|c| c.wants_internal_hole())
                .into_iter()
                .iter()
                .iter()
                .iter()
                .map(|c| match &c.pat[c.at + 1] {
                .map(|id| {
                .map(|mut c| {
                .starting_with(led, text)
                .t
                // (beside a candidate that has a fixity, one of a refused `open` that has none "does not share it")
                // (the part's own readings first: the scan of the open holes is as deep as the nesting)
                // a prefix operator's operand is parsed at its own level (prefix operators nest to
                // and have the ordinary errors speak
                // its names are in scope to the end of the sequence (the scope checker bound them
                // nothing readable as the longer candidate's hole: the complete one it is (unless
                // or lacked a fixity, with which the longer candidate might go on)
                // the level of a prefix use: shared by the prefix candidates (closed ones need none)
                // the only complete candidate does not fit what follows: let it read (or not)
                // the read gave out on the stack: that refusal is the sequence's, see `resolve`;
                // the right, as in DN)
                // there), so nothing of this sequence may follow its body
                0 => return self.no_operator_matches(first_span),
                _ => break,
                _ => break,
                _ => complete[0].clone(),
                _ => fx.level as i64 + 1,
                _ => None,
                _ => unreachable!("matched above"),
                _ => unreachable!("mixfix resolution built a node it does not walk"),
                Assoc::Right => fx.level as i64,
                break;
                break;
                break;
                continue;
                continue;
                continue;
                debug_assert!(
                Err(e)
                Err(e) => return Err(e),
                filled.next().expect("counted")
                for c in &prefix {
                for c in cands {
                for e in full {
                if !complete.is_empty() {
                if (TIMES_LEVEL as i64) < min {
                if a.end >= p.end {
                if cands.is_empty() {
                if cands.is_empty() {
                if is_prefix {
                if let Some(f) = level
                if self.peek().is_some() {
                if Self::first_part_only(wanting) && !self.at_stop() =>
                if starts_hole == led {
                it @ SeqItem::Part { .. } => {
                it @ SeqItem::Section { .. } => {
                kept.push(after.is_some());
                let (cand, parts, args) =
                let (cand, parts, args) = self.match_section(cand, span, trailing_min, opener)?;
                let (rhs, _) = body?;
                let (span, op) = (*span, *op);
                let after = rest.strip_prefix(antt_text::atoms::HOLE);
                let body = self.expr(TIMES_LEVEL as i64, Some(fx));
                let cand = cands[0].clone();
                let cands = self.candidates(first, false);
                let cands = self.candidates(first, false);
                let enclosing = &self.stops[..self.stops.len().saturating_sub(1)];
                let first_ty = binders[0].ty;
                let full = self.t.pattern(*op);
                let fx = Fixity {
                let fx = self.fixity(op);
                let is_prefix = matches!(cand.pat.last(), Some(PatElem::Hole));
                let is_prefix = matches!(cand.pat.last(), Some(PatElem::Hole));
                let mut all = Vec::new();
                let mut h = 0;
                let mut level: Option<Fixity> = None;
                let mut pat = Vec::new();
                let nud = self.candidates(it, false);
                let opener = fx.map(|f| Fixity {
                let opener = level.map(|f| Fixity {
                let outside = self.t.answer_beneath(depth);
                let prefix: Vec<&Cand> = cands
                let SeqItem::Operand(t) = self.take() else {
                let SeqItem::SigmaBinder(binders, depth, times_at, span) = self.take() else {
                let span = *span;
                let starts_hole = matches!(pat.first(), Some(PatElem::Hole));
                let t = self.op_app(cand, parts, args, span);
                let t = self.op_app(cand, parts, args, span);
                let t = self.times(Some(binders), times_at, first_ty, rhs, span);
                let trailing_min = fx.map_or(MIN, |f| f.level as i64);
                let trailing_min = level.map_or(MIN, |f| f.level as i64);
                loop {
                None
                Ok((
                Ok((arg, _)) => arg,
                Ok((t, if is_prefix { fx.map(|f| f.level) } else { None }))
                Ok((t, None))
                Ok((t, Some(TIMES_LEVEL)))
                pending.extend(all.iter().map(|b| b.ty));
                pending.pop();
                rest = after.unwrap_or(rest);
                return self.finish(complete, parts, args, first_span, trailing_min, opener);
                return self.finish(complete, parts, args, first_span, trailing_min, opener);
                return self.one_level_side_by_side(span, prev, fx);
                return self.part_expected(&stop_parts, &longer);
                return self.share_no_fixity(cands[0].op, c.op, span);
                self.ast.replace(t, Tm::Times(all));
                self.follows_nothing(first_span, FollowsATerm::Braces)
                self.may_follow(fx, span, top, [last, opener])?;
                self.t.answer_beneath(outside);
                self.t.starting_with(false, text).next().is_none()
                self.take();
                self.take();
                SeqItem::Operand(_) | SeqItem::Named(..) | SeqItem::Levels(..) => {
                SeqItem::Part { .. } => {
                SeqItem::Part { span, .. } | SeqItem::Section { span, .. } => {
                SeqItem::Part { text, .. } => Some((text.clone(), k)),
                SeqItem::Times(span) => (
                SeqItem::Times(times_at) => {
                Tm::App(f, arg) => {
                Tm::OpApp { args, .. } => pending.extend(args.iter().flatten().copied()),
                Tm::Proj(e, _) | Tm::ProjN(e, ..) | Tm::Sub(e, _) => pending.push(*e),
                unreachable!("peeked a part")
                unreachable!()
                UseEvent::Sub(n) => {
                UseEvent::Use(op, parts) => {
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
                } else {
                } else {
                })
                })
                })
                });
                });
                };
                };
                };
            "one argument per hole in force"
            && !(t == fx.level && before[0].is_some())
            && (t as i64) < left_min
            ([PatElem::Part(_), .., PatElem::Part(_)], [_, .., last]) => Some(last.start),
            (None, None) => self.end_span(),
            (None, Some(p)) => p,
            (Some(a), None) => a,
            (Some(a), Some(p)) => {
            ..
            .any(|w| matches!(w, [PatElem::Part(_), PatElem::Hole, PatElem::Part(_)]));
            .ast
            .collect();
            .filter(|c| c.trailing_hole_only() == operand_follows)
            .first()
            .is_some_and(|c| c.at == 1 && matches!(c.pat.first(), Some(PatElem::Part(_))))
            .iter()
            .pat
            .push(start.join(end), Tm::OpApp { op, parts, args })
            .push(start.join(self.ast.span(rhs)), Tm::Times(Vec::new()));
            .windows(3)
            // (a postfix and an infix operator share this part: only the later parts tell which it is)
            // a prefix application is complete: no spine (its operand took it)
            // a rewind restores the position and drops what the abandoned read recorded under this
            // complete candidate can use what follows
            // one (`open`); arena nodes and use nodes it built stay, unreferenced unless the memo
            // serves them again
            // some candidate continues (greedy)
            // some candidate wants an internal hole here: read it greedily, unless only a
            // the part that follows decides who continues; complete candidates are dropped when
            0 => match complete.len() {
            1 => fitting[0].clone(),
            _ => false,
            _ => fx.level as i64 + 1,
            _ => None,
            _ => None,
            _ => return self.ambiguous(first_span, &fitting),
            _ => Vec::new(),
            _ if self.at_stop() => false,
            all.collect()
            args.len(),
            args.push(Some(arg));
            args.push(Some(rhs));
            args.push(Some(rhs));
            Assoc::Left => 0u8,
            Assoc::Left => fx.level as i64,
            Assoc::Non => 2,
            Assoc::Right => 1,
            c.at = start;
            cand.pat.iter().filter(|e| **e == PatElem::Hole).count(),
            cands = continuing
            done.at += 1;
            done.at = 1;
            done.at = done.pat.len();
            done.at = done.pat.len();
            end: self.pos,
            head = self.ast.push(sp, Tm::Sub(head, faces));
            if !complete.is_empty()
            if !untold {
            if (fx.level as i64) < min {
            if continuing.is_empty() {
            if let Some(mut link) = self.links.get(&t.0) {
            if longer.is_empty() {
            if open {
            if prev.level == fx.level && (prev.assoc != fx.assoc || fx.assoc == Assoc::Non) {
            if self.at_stop() {
            if self.at_stop() {
            if self.fixity(c.op) != f0 {
            if t.0 < self.first {
            kind: BinderKind::Explicit,
            kind: e.kind,
            last = Some(fx);
            let (mut fx, span) = match next {
            let (result, end, node) = (m.result.clone(), m.end, m.node);
            let (rhs, _) = self.expr(trailing_min, opener)?;
            let (rhs, _) = self.expr(trailing_min, opener)?;
            let (save_pos, save_open) = (self.pos, self.open.len());
            let all = (self.items.iter().zip(0..)).filter_map(|(item, k)| match item {
            let arg = match hole {
            let complete: Vec<Cand> = cands.iter().filter(|c| c.complete()).cloned().collect();
            let continuing: Vec<Cand> = longer
            let hole = self.hole(&longer);
            let longer: Vec<Cand> = cands
            let mut untold = false;
            let next = self.peek_part().map(str::to_string);
            let right_min = match fx.assoc {
            let SeqItem::Part { span, .. } = self.take() else {
            let SeqItem::Restrict(faces, span) = self.take() else {
            let Some(i) = range.next() else {
            let Some(next) = self.peek() else { break };
            let Some(next) = self.peek() else { break };
            let sp = r.items[r.pos].span(r.ast);
            let sp = self.ast.span(head).join(span);
            let stop_parts: Vec<String> = longer
            marker: Some(times_at),
            match &mut log[i] {
            match next {
            match self.ast.get(t) {
            match self.take() {
            message: e.message,
            min,
            mut log,
            name: None,
            node,
            nodes,
            None => false,
            None => self.no_fixity(cands[0].op, span),
            open,
            opener.map(|f| (f.level, assoc(f.assoc))),
            parts.push(span);
            Piece::Atom(atom) => PatElem::Part(atom.to_string()),
            Piece::Atom(atom) => rest = rest.strip_prefix(atom)?,
            Piece::Hole => PatElem::Hole,
            Piece::Hole => {
            r.leftover(sp)
            repeats: false,
            result: result.clone(),
            return Ok((head, level));
            return result;
            return self.empty_place(wanting, stray);
            return self.left_binds_looser(span, t, fx);
            return self.no_operand_at_the_end();
            return self.no_operand_before(first_span, true);
            return self.section_fills_an_inner_place(span, cand.op);
            return self.too_deep();
            self.open.push(UseEvent::Sub(node));
            self.pos = end;
            self.pos,
            self.stops.last().cloned(),
            self.stops.pop();
            self.stops.push(stop_parts.clone());
            SeqItem::Joins(..) => unreachable!("read by the scope checker"),
            SeqItem::Named(..) | SeqItem::Levels(..) => {
            SeqItem::Operand(_) => {
            SeqItem::Operand(t) => ast.span(*t),
            SeqItem::Part { span, .. }
            SeqItem::Part { span, .. } => {
            SeqItem::Part { text, .. } => self
            SeqItem::Restrict(..) => self.follows_nothing(first_span, FollowsATerm::Restriction),
            SeqItem::Section { op, kept, .. } => {
            SeqItem::Section { span, op, .. } => {
            SeqItem::SigmaBinder(..) => {
            SeqItem::Times(..) => self.no_operand_before_times(first_span),
            Some(_) => false,
            Some(fixity) => Ok(fixity),
            Some(it @ (SeqItem::Part { .. } | SeqItem::Section { .. })) => {
            Some(SeqItem::Operand(_)) => true,
            Some(SeqItem::Part { text, .. })
            Some(SeqItem::Part { text, .. }) => Some(text.as_str()),
            Some(SeqItem::SigmaBinder(..)) => (TIMES_LEVEL as i64) >= min,
            span: e.span,
            Tail::Last(component(rhs))
            Tail::Link(rhs)
            top = Some(top.map_or(fx.level, |t| t.min(fx.level)));
            ty,
            {
            {
            | SeqItem::Joins(_, span)
            | SeqItem::Levels(_, span)
            | SeqItem::Named(_, _, span)
            | SeqItem::Restrict(_, span)
            | SeqItem::Section { span, .. }
            | SeqItem::SigmaBinder(_, _, _, span) => *span,
            | SeqItem::Times(span)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            });
            },
            };
            };
            };
            };
            };
            };
        "the filled operands are not one per hole that is not open"
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (parts.iter()).any(|part| last_at.get(part).is_some_and(|last| *last >= self.pos))
        );
        );
        .collect()
        .collect()
        .filter_map(|(op, parts)| match (ops.pattern(*op), &parts[..]) {
        .iter()
        .iter()
        .map(|&open| {
        .map(|piece| match piece {
        // (in i64: a level may be u32::MAX)
        // and `infixr 6 ◌∸◌`, nor for `a ≡ b ≡ c`
        // before it (a led part, `+`; an enclosing open operator's next part, `then`) leaves the
        // every cycle of the climb passes here (a right operand, a prefix operator's operand, an
        // internal hole, a closed operator as an argument): one compare per expression read
        // it on the associative side (an atom or application always is)
        // one level, one associativity: DN has no parse for `a + b ∸ c` with `infixl 6 ◌+◌`
        // place as good as empty: reading on could only fail at that part, and blame it
        // right after an operator's first name part, a part that begins no operand and wants one
        // the leading hole (if any) was the operand to the left; then skip the (adjacent) parts
        // the operand on the left must be one this operator can take: above its level, or at
        args: Vec<Option<TmRef>>,
        assert_eq!(
        ast,
        before: [Option<Fixity>; 2],
        binders: Option<Vec<Binder>>,
        cand.open.iter().filter(|&&o| !o).count(),
        cand: Cand,
        cand: Cand,
        complete: Vec<Cand>,
        crate::scope::ScopeError {
        Err(e) => return Err(owned(r.met_refused.take().unwrap_or(e))),
        filled.len(),
        first,
        first_span: Span,
        first_span: Span,
        for c in &cands[1..] {
        for c in &mut cands {
        for prev in before.into_iter().flatten() {
        fx: Fixity,
        gave_out: None,
        if done.trailing_hole_only() {
        if done.trailing_hole_only() {
        if internal_deleted {
        if let Some(m) = self.memo.get(&key) {
        if let Some(t) = top
        if level.is_some() {
        if matches!(done.pat.first(), Some(PatElem::Hole)) {
        if self.at_stop() {
        if self.at_stop() || self.peek().is_none() || stray {
        if self.stack.exhausted() {
        it
        items,
        kept: Vec<bool>,
        last_at: Default::default(),
        let (mut head, level) = self.nud(min)?;
        let (mut lhs, mut top) = self.operand(min)?;
        let a = args.iter().flatten().last().map(|t| self.ast.span(*t));
        let args = interleave_open(&cand, args);
        let assoc = |a: Assoc| match a {
        let component = |ty| Binder {
        let end = self.last_span(&args, &parts);
        let f0 = self.fixity(cands[0].op);
        let first_span = first.span(self.ast);
        let fitting: Vec<&Cand> = complete
        let from = self.open.len();
        let head = binders.unwrap_or_else(|| vec![component(lhs)]);
        let internal_deleted = cand
        let it = self.items[self.pos].clone();
        let key: MemoKey = (
        let last_at = self.last_at.get_or_init(|| {
        let left_min = match fx.assoc {
        let lo = self.log.len() as u32;
        let m = Memo {
        let mut args = Vec::new();
        let mut args: Vec<Option<TmRef>> = Vec::new();
        let mut done = cand;
        let mut done = pick;
        let mut last: Option<Fixity> = None;
        let mut out = Vec::new();
        let mut parts = vec![first_span];
        let mut pending = vec![root];
        let mut pending = vec![root];
        let node = (self.nodes.len() - 1) as u32;
        let node = self.close_read(from);
        let op = self.t.info(cand.op).head;
        let operand_follows = self.next_starts_operand(trailing_min);
        let p = parts.last().copied();
        let pick = match fitting.len() {
        let Resolver {
        let result = self.expr_uncached(min, opener);
        let root = log.len()..log.len() + open.len();
        let Some(first) = self.peek() else {
        let stray = match self.peek() {
        let t = self
        let tail = if self.links.contains_key(&rhs.0) {
        lhs: TmRef,
        links: Map::new(),
        log.extend(open);
        log: Vec::new(),
        loop {
        loop {
        loop {
        match (a, p) {
        match f0 {
        match first {
        match first {
        match piece {
        match self {
        match self.peek() {
        match self.peek() {
        matches!((self.peek_part(), self.stops.last()), (Some(p), Some(top)) if top.iter().any(|s| s == p))
        matches!(self.pat.last(), Some(PatElem::Part(_)))
        memo: Map::new(),
        met_refused: None,
        mut args: Vec<Option<TmRef>>,
        mut cands: Vec<Cand>,
        node
        nodes: Vec::new(),
        Ok(())
        Ok((done, parts, args))
        Ok((done, vec![span], args))
        Ok((head, None))
        Ok((lhs, top))
        Ok((tm, _)) => tm,
        Ok(_) if r.pos < r.items.len() => {
        op: OpId,
        open: Vec::new(),
        opener: Option<Fixity>,
        opener: Option<Fixity>,
        opener: Option<Fixity>,
        out
        parts: Vec<Span>,
        parts: Vec<Span>,
        pos: 0,
        r.notes_the_refused_opens();
        read => read,
        result
        return Err(owned(e));
        return filled;
        return None;
        rhs: TmRef,
        self.ast
        self.at + 1 < self.pat.len() && self.pat[self.at] == PatElem::Hole
        self.at + 1 == self.pat.len() && self.pat[self.at] == PatElem::Hole
        self.at == self.pat.len() || self.trailing_hole_only()
        self.expr(MIN, None)
        self.info(op).fixity
        self.items.get(self.pos)
        self.links.insert(t.0, Link { head, tail });
        self.log.extend(self.open.drain(from..));
        self.memo.insert(key, m);
        self.nodes.push(lo..self.log.len() as u32);
        self.open.push(UseEvent::Sub(node));
        self.open.push(UseEvent::Use(cand.op, parts.clone()));
        self.pos += 1;
        self.t.fixity(id)
        self.t.name(id)
        seq_span,
        span: Span,
        span: Span,
        span: Span,
        Span::at(self.seq_span.end as usize)
        stack,
        start: Span,
        start: Span,
        start: usize,
        stops: Vec::new(),
        t
        t: ops,
        times_at: Span,
        tm,
        top: Option<u32>,
        trailing_min: i64,
        trailing_min: i64,
        trailing_min: i64,
        uses: r.into_uses(),
        wanting
        while let Some(range) = pending.last_mut() {
        while let Some(SeqItem::Restrict(..)) = self.peek() {
        while let Some(t) = pending.pop() {
        while matches!(done.pat.get(done.at), Some(PatElem::Part(_))) {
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
        } = self;
        } else {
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
    #[inline(never)]
    (atoms::pieces(name))
    (n_kept > 0 && n_kept < kept.len()).then_some(kept)
    ) -> FResult<()> {
    ) -> FResult<Matched> {
    ) -> FResult<Matched> {
    ) -> FResult<Matched> {
    ) -> TmRef {
    ) -> TmRef {
    );
    // (a section has one span for all its parts, so it never matches)
    // (the memo may still share the refusal that is handed out: then it is copied, this once)
    // ---- candidates
    // ---- the climb
    /// ([`Declarable::RefusedOpen`]). If the sequence cannot be read, it is refused with this note,
    /// (a parenthesized `(B × C)` is an operand and stays nested) — as a [`Link`], its node empty
    /// (a refusal is shared, not copied: see [`FResult`])
    /// `(x y : A) ×` — one binder per name (the later ones `repeats`), already in scope for the
    /// `[ φ ↦ u | … ]` after the first item: postfix restriction
    /// `Head::Local` holding the binder's id
    /// `led` (infix and postfix use), with it otherwise (prefix and closed use) — in name order,
    /// `lhs × rhs` or `(x̄ : A) × rhs`: one `Times`, extended when `rhs` is itself a chain built here
    /// `open` holds the events of the reads under way, each read's after its caller's — an
    /// `Prim`'s `∧` (`true`) or `∨`, by whatever name. The scope checker reads such a sequence itself.
    /// `start - 1`); parse internal holes and subsequent parts, narrowing the candidates greedily
    /// `Sub` of that node takes their place in the caller's stretch. `log` and `nodes` only
    /// `{x = e}` or `⦃x = e⦄`
    /// `{ℓ, …}`
    /// a `module _` parameter: in that module block
    /// a name bound by any other binder — λ, Π/×, a pattern, `let`, an `elim` case, a `data`
    /// a name of an `open` line whose value was not typed: its fixity would have come with the type. A use that finds
    /// a name that an `open` line brought, with no fixity from the record's body (a record type with no name declares none), or a `use` line that is read among declarations: in the block in which the line stands
    /// a name that is a name part of some operator usable here
    /// a name this file declares (at the top level, in a `module _` block or a `where` block):
    /// a record field, inside the record's body: among the fields
    /// A section item stands for all of its operator's parts at once: only the deleted holes at
    /// a section token: the operator and which of its holes the token keeps open
    /// Among candidates complete here, pick the one the next item calls for — with a trailing
    /// an atom already resolved to a term (a name, a parenthesized expression, a keyword form…)
    /// An expression at binding power ≥ `min` — the right operand of `opener` when given — with
    /// an imported name: only in the module that declares it (a fixity travels with the export
    /// An internal hole of the operators `wanting` (each with `at` on that hole): a full
    /// An operand acceptable at level `min`: an atom, a closed operator, a prefix operator or
    /// an operator application the read built itself: the operator and its parts' spans
    /// and the importing file cannot re-declare it, docs/packaging.md §1.2)
    /// beginning with it.
    /// Build the node for a matched operator; `start` is where its source span begins.
    /// by a fixity declaration in the block that declares it
    /// by the parts present, until one is complete. `trailing_min` is the level a trailing
    /// can tell. A true error of the user's is then said once the `open` is mended
    /// Consume the next item (a clone: a rewind after a greedy hole may read it again).
    /// continue) leaves its sub-reads here, so re-reading the same items costs nothing — without
    /// continues the operand to its left is decided now, before the winner is known.
    /// Could the next item begin an operand acceptable at level `min`? A prefix operator with no fixity could: it is refused when it is read.
    /// deep as the operators nest.
    /// ends in a hole that operand is parsed here too and returned as the last argument.
    /// event is a use the read built itself or a finished sub-read it contains; when a read
    /// every operator with `part` among its name parts, in name order
    /// everything a finished sub-read contributed, by node
    /// expression, ended by the innermost stop parts.
    /// finishes, its events move to the end of `log` as one node of `nodes` and a single
    /// flattens the tree once, at the end.
    /// for an operator bound as a local (a module parameter, a record field) this is
    /// for each name part, the last item that it is
    /// From now on the answers are for a place beneath `depth` locals: the body of a Σ binder sees the operators that it binds. Gives the depth until now.
    /// further step may extend (a parenthesized Σ is an operand and never flattened): empty in
    /// grow: a rewind after an abandoned greedy hole truncates `open` alone, so the nodes the
    /// head of a chain: its links' binders in order, then the last component, built once however
    /// hole iff an operand follows — and read that trailing operand.
    /// Infix/postfix candidates sharing a first part must share a fixity: whether the part
    /// Is the next item a part that ends the hole being parsed?
    /// it a chain of a shorter operator whose longer sibling never completes is exponential
    /// its alternation of holes and name parts
    /// its fixity alone — what the climb asks at every candidate, so worth answering without
    /// its fixity if one is in scope; closed operators need none, the others are unusable in
    /// its two ends take arguments from the sequence (an internal deleted hole would need the
    /// long the chain (see [`Link`]). A work list over the nodes this resolver built (it builds
    /// memo refers to stay whole, and a memo hit is one `Sub` pushed. [`Resolver::into_uses`]
    /// node → its events' range in `log`
    /// none draws no error: the declaration is not checked ([`ScopeErrorKind::NotChecked`])
    /// one reference to it in their place (see [`Resolver::open`]).
    /// only the kinds matched here; operands resolved before it are opaque), not a recursion: the
    /// operand must respect, `opener` the fixity it is parsed under; when the winner's pattern
    /// operand's loosest operator. `before`: the last operator of this chain, and the one whose right operand this is.
    /// operands' before its own): the tree under the events still open — by the end, the one
    /// operator form without one (and the error says so)
    /// Operators (and sections) whose pattern in force starts with `first` in role `led` (true:
    /// or `record` declaration's parameter: nowhere; only declared names, `module _`
    /// packrat memo of `expr`: a greedy hole read that is abandoned (the longer candidate did not
    /// parameters and record fields take a fixity
    /// parts written separately, which is just the operator).
    /// per hole of the ORIGINAL pattern: does this use leave it open (sections only)
    /// per open hole, innermost last: the name parts that end it (rule (i))
    /// prefix operator application (which is then the whole operand).
    /// quadratic on an operator chain, every enclosing read's copy containing its sub-reads').
    /// reference to the whole sequence's read — flattened without recursion, since it is as
    /// Refuses the operator at `span`, of fixity `fx`, if it cannot take the operand on its left or cannot stand beside the operators `before` it. `top`: the level of that
    /// rest of the sequence; how many locals are in scope there; and where its `×` token stands
    /// result reaches, see [`Link`]
    /// Returns the level of the prefix operator it is, if it is one.
    /// section or Σ binder of level ≥ `min`; then the juxtaposition spine; then restrictions.
    /// set when an operator that a refused `open` would have brought was met with no fixity
    /// set when the probe fired: the sequence is refused with this error whatever the read that
    /// such a name of a line in a `where` block, whose record was not found ahead. A use that finds no fixity is refused
    /// term is as deep as the operators nest.
    /// the `Times` nodes built here by `×`/`(x : A) ×` steps, each a link of a chain that a
    /// the arena until [`Resolver::assemble_chains`] writes the component lists of the ones the
    /// the arena's length when resolution began: the nodes from there on are this resolver's,
    /// the built-in `×`: where its token stands
    /// the calling thread's budget, probed by `expr` (see [`resolve`])
    /// The first part of the candidates has been consumed (it sits at pattern index
    /// the full name, `if◌then◌else◌`
    /// the level of the loosest operator at its top (`None`: an atom or application), which is
    /// the memo can stand for a read's uses by reference instead of by copy (a copy per entry is
    /// the ones before it operands resolved earlier (opaque here)
    /// The operator uses recorded so far, as a tree of reads rather than one flat list, so that
    /// the operators whose pattern begins with the name part `part` — after a leading hole when
    /// the order candidates are tried and reported in
    /// the pattern begins with a hole, i.e. infix/postfix use).
    /// The read whose events begin at `open[from]` has finished: file them as a node and leave
    /// the read's node (see [`Resolver::open`]): what a hit contributes to the uses
    /// the rest of [`Operators::info`] where that is cheaper
    /// The start of an operand at level `min`; the second component is the level when it is a
    /// The uses of the reading that stands, in the order they were built (an application's
    /// this step's own binders: the Σ binder group, or the one anonymous component on the left
    /// until [`Resolver::assemble_chains`] reaches it from the result.
    /// was under way made of it (a fallback may have turned the failure into another reading)
    /// what a further operator taking it as a left operand is checked against. Memoized.
    /// what it denotes and its fixity here
    /// whatever error the read ended in: that error can follow from the refusal alone, and nothing here
    /// where a fixity for it could be declared, said in that error
    /// Where an "operand missing at the end" points: the end of the sequence.
    /// Whether nothing but the first name part of the operators `wanting` has been read, their name
    /// Whether one of `parts` is among the items that are not read yet.
    /// with the components of another link built here (an unparenthesized chain on the right)
    /// with the last component, anonymous, marked by the `×` before it
    /// Write the component list of every `Times` node the result `root` reaches — each the
    assert_eq!(
    ast: &'a mut Ast,
    ast: &mut Ast,
    at: Span,
    at: usize,
    atoms::alternates(name) && crate::token::part_not_a_name(name).is_none()
    cand.open
    closing
    closing.sort_unstable();
    Declaration,
    end: usize,
    first: u32,
    fn answer_beneath(&self, depth: u32) -> u32;
    fn assemble_chains(&mut self, root: TmRef) {
    fn at_stop(&self) -> bool {
    fn candidates(&self, first: &SeqItem, led: bool) -> Vec<Cand> {
    fn close_read(&mut self, from: usize) -> u32 {
    fn complete(&self) -> bool {
    fn end_span(&self) -> Span {
    fn ends_in_a_part(&self) -> bool {
    fn expr(&mut self, min: i64, opener: Option<Fixity>) -> FResult<(TmRef, Option<u32>)> {
    fn expr_uncached(&mut self, min: i64, opener: Option<Fixity>) -> FResult<(TmRef, Option<u32>)> {
    fn finish(
    fn first_part_only(wanting: &[Cand]) -> bool {
    fn fixity(&self, id: OpId) -> Option<Fixity> {
    fn fixity(&self, op: OpId) -> Option<Fixity> {
    fn from(e: FixityError) -> Self {
    fn hole(&mut self, wanting: &[Cand]) -> FResult<(TmRef, Option<u32>)> {
    fn info(&self, op: OpId) -> OpInfo;
    fn into_uses(self) -> Vec<(OpId, Vec<Span>)> {
    fn last_span(&self, args: &[Option<TmRef>], parts: &[Span]) -> Span {
    fn led_fixity(&mut self, cands: &[Cand], span: Span) -> FResult<Fixity> {
    fn match_pattern(
    fn match_section(
    fn may_follow(
    fn name(&self, id: OpId) -> &str {
    fn name(&self, op: OpId) -> &str;
    fn next_starts_operand(&self, min: i64) -> bool {
    fn nud(&mut self, min: i64) -> FResult<(TmRef, Option<u32>)> {
    fn op_app(
    fn operand(&mut self, min: i64) -> FResult<(TmRef, Option<u32>)> {
    fn pattern(&self, op: OpId) -> &[PatElem];
    fn peek(&self) -> Option<&SeqItem> {
    fn peek_part(&self) -> Option<&str> {
    fn starting_with(&self, led: bool, part: &str) -> impl Iterator<Item = OpId> + '_;
    fn still_to_come(&self, parts: &[String]) -> bool {
    fn take(&mut self) -> SeqItem {
    fn times(
    fn trailing_hole_only(&self) -> bool {
    fn wants_internal_hole(&self) -> bool {
    fn with_part(&self, part: &str) -> Vec<OpId>;
    for piece in atoms::pieces(op_name) {
    gave_out: Option<Rc<FixityError>>,
    head: Vec<Binder>,
    Hole,
    if !rest.is_empty() {
    if cand.open.iter().all(|&o| !o) {
    if let Some(e) = r.gave_out {
    if read.is_err() {
    Import,
    items: Vec<Option<SeqItem>>,
    items: Vec<SeqItem>,
    items: Vec<SeqItem>,
    Joins(bool, Span),
    Last(Binder),
    last_at: std::cell::OnceCell<TextMap<String, usize>>,
    let blank = SeqItem::Operand(scratch.push(at, Tm::Tuple(Vec::new())));
    let closing = uses
    let first = ast.len() as u32;
    let items = (items.into_iter()).map(|it| it.unwrap_or_else(|| blank.clone()));
    let mut closing = Box::from_iter(closing);
    let mut filled = filled.into_iter();
    let mut kept = Vec::new();
    let mut r = Resolver {
    let mut rest = text;
    let mut scratch = Ast::default();
    let n_kept = kept.iter().filter(|&&k| k).count();
    let owned = |e: Rc<FixityError>| Rc::try_unwrap(e).unwrap_or_else(|shared| (*shared).clone());
    let read = match result {
    let result = r.expr(MIN, None);
    let tm = match read {
    let uses = resolve(&mut scratch, ops, items.collect(), at, stack)?.uses;
    Levels(Vec<Level>, Span),
    Link(TmRef),
    links: Map<u32, Link>,
    log: Vec<UseEvent>,
    memo: Map<MemoKey, Memo>,
    met_refused: Option<Rc<FixityError>>,
    ModuleBlock,
    Named(ArgLabel, TmRef, Span),
    node: u32,
    nodes: Vec<std::ops::Range<u32>>,
    Nowhere,
    Ok(closing_among(ops, &uses))
    Ok(Resolved {
    op: OpId,
    open: Vec<bool>,
    open: Vec<UseEvent>,
    Opened,
    OpenNotTold,
    Operand(TmRef),
    ops: &O,
    ops: &O,
    Part { text: String, span: Span },
    Part(String),
    pat: Vec<PatElem>,
    pos: usize,
    pub declarable: Declarable,
    pub fixity: Option<Fixity>,
    pub fn span(&self, ast: &Ast) -> Span {
    pub head: Head,
    pub kind: ScopeErrorKind,
    pub message: crate::message::Message,
    pub span: Span,
    pub tm: TmRef,
    pub uses: Vec<(OpId, Vec<Span>)>,
    r.assemble_chains(tm);
    RecordBody,
    RefusedOpen,
    Restrict(Vec<Face>, Span),
    result: FResult<(TmRef, Option<u32>)>,
    Section {
    seq_span: Span,
    seq_span: Span,
    SigmaBinder(Vec<Binder>, u32, Span, Span),
    stack: StackBudget,
    stack: StackBudget,
    stack: StackBudget,
    stops: Vec<Vec<String>>,
    Sub(u32),
    t: &'a O,
    tail: Tail,
    Times(Span),
    Use(OpId, Vec<Span>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    };
    };
    };
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
) -> Result<Box<[u32]>, FixityError> {
) -> Result<Resolved, FixityError> {
// ------------------------------------------------------------------------- the operator table
// --------------------------------------------------------------------------------- items
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! apart greedily by the parts that follow (R2); infix/postfix ones must then also share a
//! arguments inside the spine), then a restriction `[ φ ↦ u ]` on that spine, then operators by
//! associativity do not mix. Operators sharing a first name part in the same role are told
//! being parsed there (closest operator wins); after a complete operand, a part that can
//! Binding, tightest first: juxtaposition (application, with brace
//! continue it does (led over nud). A *section* — an operator name keeping some of its holes —
//! declared level, with `×` the built-in `infixr 2` and `(x : A) ×` a prefix binder at the same
//! fixity, since whether the part continues the operand to its left is decided before the
//! inside an operand position that requires more than p only in parentheses — this holds for
//! is that operator with the kept holes left open; only boundary holes may be deleted.
//! items the scope checker has already classified — operands are resolved terms, and a name
//! level whose scope runs to the end of the sequence. As in DN, an operator of level p stands
//! Mixfix resolution (spec §2.4): Danielsson–Norell's grammar scheme at a total precedence
//! order, parsed deterministically by precedence climbing over one application sequence whose
//! prefix operators and the Σ binder too — and two operators of one level with different
//! spelled like a name part of an operator usable here *is* that name part (R1).
//! winner is known. The next expected parts of the innermost open operators end the hole
///
/// ([`Declarable::RefusedOpen`]; and see [`Declarable::OpenNotTold`]).
/// (docs/elaborator/s2 §2.3 and refinement (6): fixity declarations stand among a block's
/// (position, minimum level, opener, innermost stop parts) — everything `expr`'s result depends on.
/// (R1, R2) and, for an operator it has met, what it denotes. The scope checker answers from its
/// *kept* (true), per hole of `op`'s pattern.
/// [`closing_parts`] of a sequence that is resolved already and applies the operators `uses`.
/// `stack`, the budget of the calling thread (the scope checker's, [`crate::scope::Scoper::new`]),
/// `◌`, `a◌◌b` or `max_len`), and each atom itself a name (not `count◌0`, `◌in◌`): the mixfix reader takes only name tokens as name parts (spec §2.4).
/// A `Times` node built here, before its components are assembled. A `×` chain nests to the
/// a `×` token or a Σ binder item; the only readers at such a position are the `×` step and
/// A candidate operator while its pattern is being matched: the operator, the pattern in
/// a located error of kind `ResourceLimit` instead of overflowing the stack (`antt_terms::stack`).
/// A refusal for want of a fixity is final too ([`FixityError::wants_a_fixity`]), so a missing fixity line never chooses a reading.
/// A resolution error proper; or (kind `ResourceLimit`) the resolver's refusal of a sequence
/// A sequence that cannot be read, and in which stands a part of an operator that a refused `open` would have brought,
/// An item of an application sequence after scope checking.
/// An operator name: holes and atoms strictly alternating, at least one of each (`◌+◌`, `if◌then◌else◌`, `[[◌]]`, `◌!`; not
/// An operator, as an [`Operators`] names it.
/// Below every declared level.
/// binds it only when asked; the tests give a table extensionally.
/// brought. They are the scope checker's own kinds, of which mixfix resolution is a phase.
/// built by one read and memoized under that read's one key, whose position is the item after
/// chain at each of them — quadratic: a 70,000-component chain took 58 GB. A link records only
/// consumed, and the arguments read for its holes (one per hole of the pattern in force).
/// declarations — the file's, a `module _` block's, a `where` block's, a record body's — and
/// every link that heads a chain: abandoned greedy reads can leave many heads over one long tail
/// force (a section's has its kept holes removed), how far it is matched, and for a section
/// hold in that block).
/// How a [`Link`]'s chain goes on.
/// If `text` is `op`'s name with a non-empty proper subset of its holes deleted: the mask of holes
/// index of the operator-shaped names in scope, reading what a name denotes from the layer that
/// Insert `None` for the holes a section leaves open, so the result has one entry per hole of the
/// links reached are heads, never links some step extended, because a link a step extends is
/// nested deeper than the reading thread's stack can follow; or (kind `NotChecked`) the note that a
/// never also used whole: a link is
/// once per expression read, and refuses a sequence nested deeper than the thread can follow with
/// One element of an operator's pattern: `if◌then◌else◌` is `[Part, Hole, Part, Hole, Part, Hole]`.
/// One event of a read, for the uses tree ([`Resolver::open`]).
/// operator's full pattern.
/// part, a memo hit to a read's end), and both extend what they read — the first time or when
/// prefix operators is read one frame per operator, however flat it is written — so it probes
/// read fails, do not apply to it, so what a sequence resolves to never depends on where the
/// recursion as deep as the operators nest — a right-associative chain `x ∷ … ∷ nil` or a run of
/// Resolve one application sequence (spanning `seq_span`) into a term of `ast`. The climb is a
/// rests on that: an extended link reached whole would still be assembled to the right Σ type,
/// right, so the node for `A × B × C × …` is reached from the inside out, one link per `×`
/// sequence cannot be read for want of the fixity of an operator that a refused `open` would have
/// stack happened to give out. `StackBudget::UNLIMITED` probes nothing.
/// step, and giving every link its full component list as it is built copies the rest of the
/// That refusal is final: the greedy matcher's fallbacks, which re-read items another way when a
/// The alternation of holes and name parts in an operator name ([`antt_text::atoms::pieces`]).
/// The built-in level of `×` and `(x : A) ×` (spec §2.3, D18).
/// the end, for the links the resulting term reaches ([`Resolver::assemble_chains`]) — not for
/// the memo served them, and assembling those would cost their number times its length. The
/// the memo serves it again. So extended links, like abandoned heads, stay empty —
/// The operators usable where a sequence stands, as the resolver queries them: by name part
/// The outcome of matching an operator's pattern: the winner, the spans of the name parts
/// The result of resolving a sequence: its term, and the operators applied with the spans of
/// The start offsets, sorted, of the parts that end a closed operator when `items` are resolved, `None` standing for an operand at `at`.
/// the suffix of its chain, as the copying code built it.)
/// the Σ binder's body read that just consumed that item (a rewind returns to just after a name
/// their name parts as written (for the resolution table and hover).
/// unreferenced, as the other nodes abandoned reads leave behind are. (Only the linear bound
/// What an operator denotes where it is used.
/// what its own step contributes and where the chain goes on; the lists are written once, at
/// Where an operator's fixity could be declared, for the error at a use that finds none in scope
/// which of the original holes stay open.
/// with no fixity, is refused with a note of kind `NotChecked`, whatever error the read ended in
const MIN: i64 = -1;
enum Tail {
enum UseEvent {
fn interleave_open(cand: &Cand, filled: Vec<Option<TmRef>>) -> Vec<Option<TmRef>> {
impl Cand {
impl From<FixityError> for crate::scope::ScopeError {
impl SeqItem {
impl<O: Operators> Resolver<'_, O> {
mod found;
pub const TIMES_LEVEL: u32 = 2;
pub enum Declarable {
pub enum PatElem {
pub enum SeqItem {
pub fn is_operator_name(name: &str) -> bool {
pub fn pattern(name: &str) -> Vec<PatElem> {
pub fn resolve<O: Operators>(
pub fn section_of(text: &str, op_name: &str) -> Option<Vec<bool>> {
pub struct FixityError {
pub struct OpId(pub u32);
pub struct OpInfo {
pub struct Resolved {
pub trait Operators {
pub(crate) fn closing_among<O: Operators>(ops: &O, uses: &[(OpId, Vec<Span>)]) -> Box<[u32]> {
pub(crate) fn closing_parts<O: Operators>(
struct Cand {
struct Link {
struct Memo {
struct Resolver<'a, O: Operators> {
type Matched = (Cand, Vec<Span>, Vec<Option<TmRef>>);
type MemoKey = (usize, i64, Option<(u32, u8)>, Option<Vec<String>>);
use antt_terms::StackBudget;
use antt_text::atoms::{self, Piece};
use crate::ast::*;
use crate::cst::Assoc;
use crate::hash::{Map, TextMap};
use crate::scope::ScopeErrorKind;
use crate::span::Span;
use found::{FResult, FollowsATerm};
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
}
}
