























































































                        && around == groups.len()
                        && prev != groups.last().map(|&g| TokIx(g as u32))
                        && sep == Some(Sep::Bar)
                        && sep == Some(Sep::Semi)
                        (false, false) => 2,
                        (false, true) => 1,
                        (true, _) => 0,
                        _ => text.chars().count(),
                        after_do = true;
                        always: bound,
                        always: true,
                        at: dot.min(to - 1),
                        at: from,
                        behind.push((at.clone(), part));
                        from,
                        groups.pop();
                        groups.push(k);
                        lead += 2;
                        let behind = self.behind.entry([before, atom]).or_default();
                        let first = self.glued(token(sign + 1) + 1);
                        level,
                        must[open + 1] = true;
                        named.push((name, fixity, blocks[around].0.clone()));
                        self.comments_upto[k] += columns;
                        self.joint(run, (first, past), true);
                        self.joint(whole, (token(sign), first), true)
                        self.kind(k + 1),
                        self.past[k] = g.close.ix() + 1;
                        self.past[k] = k + 3;
                        self.plan.ends[open - 1] = self.before[k];
                        self.plan.upto[k] += columns;
                        self.row(token(piece), token(sign), 1)
                        signs,
                        to,
                        TokKind::Rw(Rw::Unfoldable | Rw::Abbreviation)
                        TokKind::SyntaxBody => bodies.get(&start).copied().flatten().unwrap_or(0),
                        width += 1;
                        |p| !of_syntax && space_between(src, toks, ann, p, t, after_comment);
                        || (tok.kind == TokKind::SyntaxClose && body(&toks.toks[k - 1].span.start));
                        || follows_do
                    && matches!(
                    && read(open).is_some_and(|p| !p.led && !p.closes)
                    && self.item_end(open + 1, close) == close =>
                    && self.next_part.contains_key(&open)
                    (joints.into_iter()).for_each(|(k, past, _)| self.joint(run, (k, past), true));
                    (may[k], width, after_comment) = (true, 1, false);
                    (prev, after_comment, self.before[k + 1]) = (Some(t), false, k);
                    )
                    *eq = eq.or(Some(k));
                    .for_each(|&item| self.inside(item));
                    .iter()
                    .iter()
                    .map(|&sign| bare || rungs && part(sign).is_some_and(|p| p.closes && p.opens)),
                    .signs
                    .take_while(|&k| self.is(k, Rw::Do) || !self.begins_a_tail(k));
                    // (a print has no separators: there the item's first token ends the block)
                    // (a tube binds a name behind its arrow)
                    // (behind a do block the `in` begins the line)
                    // (in a record's braces a semicolon would end the block)
                    // (one behind a statement's `;` is written before it)
                    all.push((at.end, self.known.len() - 1));
                    all.push(Chain {
                    always: true,
                    always: true,
                    at: from,
                    at: open,
                    before = atom;
                    blocks.push((k, groups.len()));
                    breaks = a.as_it_stands && text.contains('\n');
                    breaks |= of_do(k) && grown.contains(&toks.toks[k - 1].span.start);
                    dot,
                    ends,
                    ends,
                    false => (comments, after_comment) = (comments + columns, true),
                    false => self.arrows(from, to, &arrows, ends),
                    false => self.joint(whole, (token(sign), token(next)), stays[j]),
                    false if behind_a_word => {
                    false if tok.kind == TokKind::Semi && !separates => {
                    first
                    fixity = crate::session::operators::fixity(kind, self.kind(k + 1));
                    from,
                    from,
                    Hug {
                    Hug {
                    if a.item_end && !a.last_item && matches!(around, Some(Sep::Semi | Sep::Comma))
                    if a.item_start
                    if bound { Shape::Bound } else { Shape::Head },
                    if first < past {
                    if let Some(&(open, around)) = blocks.last()
                    if let Some(g) = a.group {
                    if name.contains(HOLE) && (closed || fixity.is_some() || word == Some(Rw::Use))
                    if of_do(open) {
                    if part.closes {
                    if tok.kind == TokKind::SyntaxOpen {
                    k
                    kind => kind == TokKind::LParen,
                    kinds[kind] = Some(part);
                    lead = usize::from(prev.is_some_and(spaced));
                    let (level, to) = (TIMES, i);
                    let (open, _) = blocks.pop().expect("a block was open");
                    let all = in_scope.entry(atom).or_default();
                    let around = groups.last().and_then(|&g| self.sep(g));
                    let arrow = self.find(Rw::MapsTo, from, to).unwrap_or(to);
                    let at = token(piece);
                    let begins = self.plan.must_begin_a_line(TokIx(word as u32));
                    let binds = arrow + 2 < to && self.kind(arrow + 2) == TokKind::Dot;
                    let body = |at: &u32| grown.contains(at) || bodies.get(at) == Some(&None);
                    let closed = !name.starts_with(HOLE) && !name.ends_with(HOLE);
                    let ended = tok.kind.closes_bracket() || a.item_start;
                    let ends = (next == chain.to && piece + 1 == next).then_some(whole);
                    let eq = &mut self.lets.entry(at).or_default().0;
                    let follows_do = std::mem::take(&mut after_do) && !ended;
                    let kind = match (part.closes, part.led) {
                    let mark = from + if self.is(from + 1, Rw::As) { 3 } else { 1 };
                    let mut kinds = nearest(all, k).map_or([None; 3], |it| self.known[it]);
                    let name = self.toks.toks[k].span.text(self.src);
                    let of_syntax = matches!(tok.kind, TokKind::SyntaxBody | TokKind::SyntaxClose);
                    let open = open.unwrap_or(from);
                    let open = self.list_of(from, to).filter(|_| self.is(from, Rw::Record));
                    let piece = word + usize::from(!begins);
                    let run = self.run(Shape::Body, from, to, piece, None);
                    let run = self.run(Shape::Row, from, to, from, None);
                    let spaced =
                    let start = tok.span.start;
                    let text = spelled(src, toks, ann, t);
                    lets.pop();
                    level,
                    may[k] = true;
                    must[k] |= breaks
                    None => self.row(from + 1, word, 1),
                    None => {}
                    run = self.run(Shape::Body, token(sign) + 1, token(next), at, ends);
                    self.head(Shape::Head, from, arrow + 2 * usize::from(binds), to);
                    self.head(Shape::Head, from, mark, to)
                    self.in_a_body[mark..end].fill(true);
                    self.joint(run, (at, token(next)), false);
                    self.joint(run, (piece, to), false);
                    self.kind(close - 1),
                    self.known.push(kinds);
                    self.lets.entry(at).or_default().1 = Some(k);
                    self.past[open] = k + 1;
                    self.row(from, arrow, 1);
                    self.sep(open).is_some() && self.past[open] == to
                    self.term(word + 1, to, None);
                    signs: vec![i],
                    Some(all) => self.operand(all, None, None),
                    Some(all) if all.iter().all(|item| self.binds(*item)) => {
                    Some(eq) => self.binding(from, eq, word),
                    to,
                    to: items.len(),
                    TokKind::QName | TokKind::ProjName | TokKind::ProjNum(_)
                    TokKind::Rw(Rw::LBrack) => !items.iter().all(a_row),
                    true => breaks = true,
                    true => self.joint(whole, (token(sign), token(sign) + 1), true),
                    true => self.sequence(from, to, ends),
                    width = match tok.kind {
                    {
                    {
                    {
                    {
                    |&&(k, ..): &&(usize, usize, usize)| long && self.plan.joints[k].is_none();
                    || !matches!(self.kind(dot - 2), TokKind::Name | TokKind::QName) =>
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if groups.last().is_some_and(|&g| self.past[g] == k + 1) {
                    });
                    },
                    },
                    };
                    };
                && !(h.unless).is_some_and(|piece| self.fits(margin, piece, r.last))
                && all.iter().all(|item| self.is_a_word(*item));
                && commented >= self.past[k]
                && let Some(tighter) = open.pop_if(|chain| chain.level > least)
                && open.last().is_some_and(|(_, opens, _)| *opens);
                && part(chain.from + 1).is_some_and(|p| p.relates);
                && self.before[self.past[k] - 1] > k
                && self.is_a_word(all[0])
                && self.plan.flat(k, self.past[k] - 1).is_some()
                ((open + 1, close), earlier)
                (false, _) => pieces.push((first, past)),
                (false, _) => {}
                (from, stay) = (binder + 1, open.len());
                (self.filled_item((from, to))).map(|at| Hug { at, always: false })
                (TokKind::Rw(Rw::Eq), Some(&(at, d))) if d == depth => {
                (TokKind::Rw(Rw::In), Some(&(at, d))) if d == depth => {
                (TokKind::Rw(Rw::Let | Rw::Unfold), _) => lets.push((k, depth)),
                (true, false) => self.declaration(from, to),
                (true, None) => {}
                (true, Some(piece)) => piece.1 = past,
                (true, true) => self.statement(from, to),
                (word, fixity) = (None, None);
                ))
                );
                );
                );
                .then(|| self.toks.toks[k].span.text(self.src));
                // (a binder stays with what follows it)
                // (A closer or a separator ends a do block on its line. Whatever else follows one begins a line.)
                // (a comment behind a `|`, or where the line has ended already, goes above the next token, which then begins a line)
                // (comments do not count: one behind the last bracket changes places with a separator)
                // (the last operand is opened on the chain's line only if it is no application)
                // (the type goes to the next line with its colon, as one more binder group would)
                _ => {
                _ => {}
                _ => {}
                _ if separates => after_do = false,
                all.push(Chain { to: i, ..tighter });
                always: true,
                at: from,
                behind_a_word = word;
                binder = Some(i);
                bound: false,
                bound: last_of.is_some(),
                chain
                closes: j > 0,
                commented = k + 1;
                commented = k;
                continue;
                continue;
                ends,
                ends,
                false => part.filter(|p| p.joint).map(|p| p.level),
                false => self.term(piece, arrow, None),
                fills &= self.in_a_body[piece.0] || word || self.opens_braces(piece.0);
                first = if self.ann.toks[k].item_start {
                for &(first, past) in items.iter().skip(2).chain(&[(colon, end)]) {
                for (atom, part) in parts(name, fixity) {
                from + 1 + (from + 1..to).take_while(named).count(),
                from = tighter.from;
                from,
                from,
                hole: opens || tail,
                Hug {
                if !joints.is_empty() {
                if !signs.is_empty() {
                if dot < from + 2
                if keyword.is_none() && self.find(Rw::Eq, word, to).is_none() =>
                if mark < end && self.is(mark, Rw::Eq) {
                if sign + 1 < piece && piece < next {
                if to == close + 1
                if word + 1 < to {
                items.iter().for_each(|&item| self.inside(item));
                items[sign..piece]
                joint: tail && led == (j == 0),
                kind @ TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => {
                led: led && j == 0,
                let (at, always) = (self.before[arrow], false);
                let (eq, word) = self.lets.get(&from).copied().unwrap_or_default();
                let (from, to) = (row[0].0, row[row.len() - 1].1);
                let a_row = |&(from, to): &(usize, usize)| {
                let arrows = (self.level_with(from, to))
                let arrows: Vec<usize> = arrows.filter(|&k| self.is(k, Rw::Arrow)).collect();
                let before = open.pop().expect("a part was awaited");
                let colon = self.find(Rw::Colon, word, end).unwrap_or(end);
                let columns = 1 + text.chars().count();
                let dot = self.dot_of(from, to).unwrap_or(to);
                let fills = match self.kind(k) {
                let first = (self.filled_item(items[0])).unwrap_or(self.before[items[0].1]);
                let free =
                let items = self.items(word, colon);
                let items = self.separated(k, Sep::Comma);
                let joints: Vec<_> = row[1..].iter().filter(free).copied().collect();
                let leads = breaks || separates && sep == Some(Sep::Bar);
                let long = written(to) - written(from) > WIDTH - DEEPEST;
                let mark = self.level_with(word, end).find(marks).unwrap_or(end);
                let marks = |&k: &usize| self.is(k, Rw::Colon) || self.is(k, Rw::Eq);
                let mut before = "";
                let next = chain.signs.get(j + 1).map_or(chain.to, |&next| next);
                let parts = (sign + 1..next).take_while(|&i| self.goes_on_with_its_sign(token(i)));
                let piece = if k == 0 { begins } else { Some(from) };
                let run = self.run(Shape::Opened, last.0, last.1, last.0 + 1, None);
                let run = self.run(Shape::Row, from, end, from, None);
                let several = self.plan.must_begin_a_line(TokIx(from as u32 + 2));
                let sign = last_of.and_then(|sign| self.read[sign].flatten());
                let signs = &mut open.last_mut().expect("the binder's chain").signs;
                let signs = signs.split_off(signs.partition_point(|&sign| sign <= binder));
                let text = at.text(src);
                let Trivium::Comment(at) = x else { continue };
                let word = self.is_a_word(piece);
                let word = word.unwrap_or(to);
                let written = |k: usize| self.plan.upto[k] - self.comments_upto[k];
                lets.pop();
                level: fixity.map_or(UNKNOWN, |f| f.level),
                match arrows.is_empty() {
                match eq {
                match leads || text.starts_with("--") || text.contains('\n') {
                match operand(piece, sign) {
                match self.is(token(sign), Rw::Times) && self.binds(items[sign - 1]) {
                None => open.push(Chain {
                opens,
                operand += usize::from(operand == i && i > 0 && self.goes_on_with_its_sign(k));
                part(i).is_some_and(|p| p.opens && !p.closes && !p.led && p.level == chain.level)
                piece = sign + 1 + parts.count();
                piece.inspect(|&first| self.joint(run, (first, to), true));
                relates: led && fixity.is_some_and(|f| f.assoc == Assoc::Non),
                return self.call(&inner, None, false);
                run = whole;
                Rw::Colon,
                self.filled[k] = fills.then_some(first);
                self.head(
                self.head(Shape::Head, from, arrow, to);
                self.head(Shape::Head, from, dot, to);
                self.head(Shape::Head, from, mark, end);
                self.hugs(
                self.hugs(
                self.hugs(ends, Hug { at, always });
                self.joint(run, (at[0] + 1, at[1]), at[0] > list);
                self.joint(run, (last.0 + 1, last.1 - 1), false);
                self.joint(run, item, true);
                self.joint(run, piece, fills || word && behind_a_word);
                self.kind(it.0) == self.kind(open) && self.filled_item(*it).is_some()
                self.kind(k),
                self.list_of(k, to).map_or(k + 1, |open| self.past[open])
                self.next_part.insert(before, k);
                self.operand(all, (all.len() == 1).then_some(run), Some(last));
                self.plan.ends[first] = self.before[k + 1];
                self.row(from + 1, dot, 1);
                self.row(from, arrow, 1);
                self.row(from, colon, 1);
                self.row(word, mark, 1);
                self.row(word, to, 2)
                self.spine(items, ends, sign.is_some_and(|p| p.relates));
                self.term(colon + 1, end, None);
                self.term(colon + 1, to, None);
                self.term(eq + 1, to, None);
                self.term(from, to, None);
                self.todo.push(Todo::Block(from + 1));
                sep.is_some_and(|s: Sep| s.kind() == tok.kind) || super::ends_a_bare_list(toks, k);
                Sep::Bar => {
                Sep::Comma => self.term(from, to, None),
                Sep::Semi => {
                several.then_some(Hug {
                Some(chain) => chain.signs.push(i),
                Some(run),
                to,
                to,
                TokKind::Eof => may[k] = true,
                TokKind::Name => {
                TokKind::Rw(Rw::Open) => word = Some(Rw::Open),
                TokKind::Rw(Rw::Pub | Rw::Unfoldable | Rw::Abbreviation | Rw::Axiom)
                TokKind::Rw(Rw::Use) if word == Some(Rw::Open) => word = Some(Rw::Use),
                TokKind::VClose => drop(blocks.pop()),
                TokKind::VClose => {
                TokKind::VOpen => blocks.push((blocks[around].1..self.past[k], k)),
                TokKind::VOpen => {
                TokKind::VSep => blocks[around].1 = k,
                TokKind::VSep | TokKind::Semi => {
                true => self.row(piece, arrow, 1),
                true => Some(TIMES),
                unless = unless.or(Some(r.piece));
                || matches!(
                || matches!(self.kind(k), TokKind::Dot | TokKind::Rw(Rw::Colon | Rw::Eq))
                || read(before).is_some_and(|p| p.hole && !p.closes);
                || self.name(k) == Some("pattern")
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                }),
                },
                };
                };
                };
            && !self.begins_a_tail(inner)
            && !self.binds(last)
            && (self.name(close - 1).is_some()
            && let Some(&(Some(eq), None)) = self.lets.get(&from)
            && let Some(open) = self.list_of(from, to)
            && let Some(sep) = g.sep
            && let Some(word) = self.find(Rw::As, from, open)
            && matches!(self.kind(name.0), TokKind::Name | TokKind::QName)
            && self.ann.toks[close + 1].glued
            && self.hug(last).is_none()
            && self.is_plain(last.0)
            && self.is_plain(open)
            && self.name(last.0 + 1) != Some("←");
            && self.nearest[name.0].is_none()
            && self.past[last.0] == last.1
            && self.past[open] == past)
            && self.plan.joints[close].is_none()
            &all[..all.partition_point(|it| it.0.start <= k)]
            (*atom, part)
            (from < to && next.is_none_or(|&sign| sign >= to)).then(|| &items[from..to])
            (handed.map(|(name, fixity)| (&**name, *fixity, all.clone()))).collect();
            (holds && self.past[open] == to).then_some(Hug { at: open, always })
            (open, begins, items) = (inner, Some(inner), self.separated(inner, Sep::Comma));
            (pieces.into_iter()).for_each(|piece| self.joint(run, piece, true));
            (run, always) = (r.ends, false);
            (self.flat(r.first, h.at)).is_some_and(|w| column.is_none_or(|c| c + w <= self.width))
            ) || self.is_the_mark_instance(k)
            ),
            );
            );
            .begins
            .filter(|&(inner, past)| past + 1 == to && self.kind(inner) != TokKind::LParen)
            .filter(|&k| self.ann.toks[k].group.is_some());
            .filter(|_| !self.fits(margin, t.ix(), joint.last));
            .level_with(from, to)
            .or(first)
            .or(led.filter(|_| operand))
            .sort_by_key(|(_, fixity, at)| (at.start, std::cmp::Reverse(at.end), fixity.is_some()));
            .take_while(move |&k| k < to)
            .then(|| self.items(open + 1, past - 1))
            .then(|| self.toks.toks[k].span.text(self.src))
            .then(|| self.upto[last + 1] - self.upto[first] - self.lead[first])
            .then_some((from + 1, close))
            .unwrap_or((from, to));
            // (`∀ i. φ` has two names before its dot)
            // (a chain of bare names and numerals is filled)
            // (a cofibration)
            // (a let ends with its bracket, its block, its item or its statement)
            // (a part of an operator stays with the operand that it ends or begins)
            // (a relation stays behind a left side of one word, if the next word fits there)
            // (a signature's first binders stay on the line of its name)
            // (behind a comment or a do block the mark begins the line)
            // (behind binders in the middle of a chain the arrow stays, if what follows it fits)
            // (FILLING in a clause's body. Elsewhere BREAKING: names and braces right behind the function stay on its line, and from the first other argument on each has a line,
            // (the innermost piece that would rather have a line of its own decides for the runs around it)
            // (where an operator of this level begins behind a last part, as in `else if`, the inner parts stay on the line if they fit)
            // except that names share one)
            [] => unreachable!("a sequence has an item"),
            [ref earlier @ .., (open, close), (_, to)]
            [ref earlier @ .., last] => (last, earlier),
            _ => None,
            _ => self.past[k],
            _ => self.term(from, to, None),
            _ => {
            _ => {
            _ if keyword.is_some_and(|k| self.ann.toks[k].ends_a_head) => {
            _ if self.begins_a_tail(k) => return to,
            _ if self.filled[from].is_some() => {
            _ if self.sep(from).is_some() => list(from, self.sep(from) == Some(Sep::Bar)),
            all.last().map(|(_, part)| *part)
            always: false,
            at: last.0,
            begin: Vec::new(),
            begins,
            bound,
            breaks |= prev.is_some() && toks.leading(t).iter().any(comment);
            ends = Some(run);
            ends,
            ends,
            ends: vec![0; n],
            false => plan.upto[k + 2] - plan.upto[k + 1] + plan.rest[k + 1],
            false => {
            fills,
            first: from,
            for &item in &items[together..] {
            for (j, &sign) in chain.signs.iter().enumerate() {
            for (k, (from, to)) in items.into_iter().enumerate() {
            for at in ends.windows(2).filter(|at| at[0] + 1 < at[1]) {
            for k in open + 1..close {
            for piece in pieces {
            for row in rows.filter(|row| row.len() > 1).collect::<Vec<_>>() {
            for x in toks.trailing(t) {
            from = self.past[first];
            from = to + 1;
            from = to - if self.is(to - 2, Rw::As) { 2 } else { 0 };
            from,
            hug: None,
            if !always || (r.shape == Shape::Chain && !lambda) {
            if binds && k == 0 && !self.in_a_body[from] {
            if bracket {
            if comments(self.toks.leading(TokIx(k as u32))) {
            if comments(self.toks.trailing(TokIx(k as u32))) {
            if let Some(all) = operand(piece, chain.to) {
            if let Some(binder) = binder.take_if(|_| level < TIMES) {
            if pair[1] < close {
            if part.is_some_and(|p| p.closes) {
            if self.applies_to_one(&further).is_none() {
            if self.kind(k).is_virtual() {
            if self.sep(k) == Some(Sep::Comma)
            if times && self.binds(items[i - 1]) {
            inner = further;
            item = (inner, close);
            items.push((k, past));
            joints: vec![None; n],
            k = past;
            kind => kind == TokKind::Rw(Rw::LBrack) && self.sep(from).is_none(),
            last,
            last: self.before[to],
            lead: vec![0; n],
            let ((before, _), (first, past)) = (pair[0], pair[1]);
            let (first, end) = (token(chain.from), token(chain.to));
            let (mut fills, mut behind_a_word) = (true, false);
            let (mut from, least) = (operand, level.max(binder.map_or(0, |_| TIMES)));
            let (mut lead, mut width, mut comments) = (0, 0, 0);
            let (open, close) = (pair[0], self.past[pair[0]] - 1);
            let (part, times) = (self.read[k].flatten(), self.is(k, Rw::Times));
            let (t, tok, a) = (TokIx(k as u32), toks.toks[k], ann.toks[k]);
            let (whole, mut piece) = (run, chain.from);
            let all = &items[chain.from..chain.to];
            let all = (self.name(k).or(dotted)).and_then(|name| in_scope.get_mut(name));
            let always = hug.always && items.len() == 1;
            let around = blocks.len() - 1;
            let bare = all.len() == 2 * chain.signs.len() + 1
            let begins = |i| {
            let behind_a_word = chain.signs[..] == [chain.from + 1]
            let binds = (self.items(piece, arrow).iter()).all(|item| self.binds(*item));
            let commas = (self.level_with(list, to)).filter(|&k| self.kind(k) == TokKind::Comma);
            let comment = |x: &Trivium| matches!(x, Trivium::Comment(_));
            let depth = groups.len() + blocks.len();
            let dotted = (self.kind(k) == TokKind::QName && !self.ann.toks[k].as_it_stands)
            let ends = Vec::from_iter([list].into_iter().chain(commas).chain([to]));
            let ends_an_item = a.item_start || matches!(tok.kind, TokKind::VSep | TokKind::Semi);
            let ends_it = |i| part(i).is_some_and(|p| p.closes && !p.opens);
            let goes_on = |it: &mut (usize, usize)| {
            let holds = self.before[self.past[open] - 1] > open;
            let lambda = self.kind(at) == TokKind::Dot;
            let last = items.pop_if(goes_on);
            let last = token(*chain.signs.last().expect("a chain has a sign"));
            let led = operand < i || part.is_some_and(|p| p.closes);
            let level = match times {
            let mut first = open;
            let mut run = self.run(Shape::Chain, first, end, last, ends.take());
            let next = arrows.get(k + 1).copied().unwrap_or(to);
            let next = signs.get(signs.partition_point(|&sign| sign < from));
            let of_do = |open: usize| open > 0 && toks.toks[open - 1].kind == TokKind::Rw(Rw::Do);
            let opens = j + 1 < atoms.len();
            let part = Part {
            let part = self.part(k, operand, open.last().copied());
            let part = |i: usize| self.read[token(i)].flatten();
            let past = (self.next_part.get(&k).copied()).unwrap_or_else(|| self.item_end(k, to));
            let piece = mark + usize::from(!self.plan.must_begin_a_line(TokIx(mark as u32)));
            let r = &mut self.plan.runs[r];
            let rows = all.chunk_by(|a, b| a.1 - 1 == self.before[b.0]);
            let run = self.run(shape, from, to, piece, None);
            let run = self.run(Shape::Row, from, to, from, None);
            let run = self.run(Shape::Row, from, to, from, None);
            let run = self.run(Shape::Row, list, to, list, None);
            let run = self.run(Shape::Row, open, close + 1, open, None);
            let run = self.run(Shape::Spine, from, to, word, None);
            let run = self.run(Shape::Spine, whole.0, whole.1, last.0, ends);
            let rungs = (chain.signs.iter()).any(|&sign| ends_it(sign) && begins(sign + 1));
            let sep = groups.last().and_then(|&g| self.sep(g));
            let separates =
            let Some((inner, _)) = last else { return };
            let Some(level) = level.filter(|_| led && i > 0 && i + 1 < items.len()) else {
            let stays = read(first).is_some_and(|p| p.closes || p.led)
            let stays = Vec::from_iter(
            let whole = (items[0].0, last.1);
            match (from < to, of_do) {
            match (stays, pieces.last_mut()) {
            match (tok.kind, lets.last()) {
            match binds {
            match open[stay..].last_mut().filter(|chain| chain.level == level) {
            match self.kind(k) {
            match sep {
            match tok.kind {
            matches!(
            may[k] |= must[k] || self.is(k, Rw::Where) && !ann.toks[k].ends_a_head;
            may[k] |= opens;
            musts: vec![0; n + 1],
            None => self.call(items, ends, related),
            None => self.flat(first, last).is_some(),
            None => self.term(from, to, None),
            open.extend(part.filter(|p| p.opens).map(|_| k));
            open.push((g.close.ix(), plan.opens[k] != Opens::Never, sep));
            opens: vec![Opens::ByItem; n],
            operand = !self.is(k, Rw::Times) && !part.is_some_and(|p| p.hole);
            operand = i + 1;
            piece = arrow + 1;
            piece,
            pieces.push((close, item.1));
            r.hug = Some(Hugged { at, unless });
            rest: vec![0; n],
            return (items.into_iter()).for_each(|(k, past)| self.plan.ends[k] = past - 1);
            return (items.iter().skip(1)).for_each(|&item| self.joint(run, item, true));
            return None;
            return self.binding(from, eq, to);
            return self.bracket(open + 1, close);
            return self.fill(open, items);
            return self.spine(&items, ends, false);
            return self.term(from, to, None);
            return self.todo.push(Todo::Inner(from + 1, to));
            return;
            run,
            runs: Vec::new(),
            self.before[k + 1] = self.before[k];
            self.begins_a_tail(k)
            self.comments_upto[k + 1] = self.comments_upto[k] + comments;
            self.hugs(
            self.hugs(ends, Hug { always, ..hug });
            self.joint(run, (arrow, next), binds && k > 0);
            self.joint(run, (inner[0].0, inner[1].0 + 1), true);
            self.joint(run, (piece, to), false);
            self.joint(run, (word, open), false);
            self.kind(k),
            self.name(k) == Some("←") || read(k).is_some_and(|p| p.hole)
            self.nearest[k] = all.and_then(|all| nearest(all, k));
            self.plan.lead[k] = lead;
            self.plan.musts[k + 1] = self.plan.musts[k] + u32::from(must[k]);
            self.plan.opens[open] = Opens::Filled;
            self.plan.opens[open] = Opens::Filled;
            self.plan.opens[open] = Opens::Never;
            self.plan.opens[open] = Opens::Never;
            self.plan.opens[open] = Opens::Never;
            self.plan.upto[k + 1] = self.plan.upto[k] + lead + width + comments;
            self.read[k] = Some(part);
            self.read_parts(from, to);
            self.term(first, from, None);
            self.term(first, from, None);
            self.term(mark + 1, to, Some(run));
            self.todo.push(Todo::Block(end + 1));
            self.todo.push(Todo::Term(Stretch {
            Sep::Bar
            Sep::Semi
            separator[k] = usize::from(opens && sep != Sep::Bar);
            shape,
            signs: Vec::new(),
            Some((_, TokKind::Rw(Rw::Eq) | TokKind::Dot)) => self.row(from, to, usize::MAX),
            Some((colon, TokKind::Rw(Rw::Colon))) => {
            Some((dot, TokKind::Dot))
            Some((eq, TokKind::Rw(Rw::Eq))) if self.opens_braces(from - 1) => {
            Some(_) => self.nest(items, ends),
            Some(arrow) => {
            Some(column) => self.fits(column, first, last),
            to,
            Todo::Block(open) => p.block(open),
            Todo::Group(open) => p.group(open),
            Todo::Inner(from, to) => p.sequence(from, to, None),
            Todo::Term(stretch) => p.planned(stretch),
            TokKind::LBrace => None,
            TokKind::LParen | TokKind::LBrace | TokKind::LInstance => self.is(
            TokKind::Rw(Rw::Do) => self.past[k + 1],
            TokKind::Rw(Rw::Do) => Some(Hug {
            TokKind::Rw(Rw::Do) => {
            TokKind::Rw(Rw::Infix | Rw::Infixl | Rw::Infixr) => self.row(word, to, 3),
            TokKind::Rw(Rw::Lambda | Rw::Let | Rw::Unfold | Rw::Do)
            TokKind::Rw(Rw::Lambda) => (self.dot_of(from, to)).map(|at| Hug { at, always: false }),
            TokKind::Rw(Rw::Lambda) => {
            TokKind::Rw(Rw::Let | Rw::Unfold) => {
            TokKind::Rw(Rw::Open | Rw::From) => self.listing(word, to),
            TokKind::Rw(Rw::Record | Rw::Elim) => list(self.list_of(from, to)?, true),
            TokKind::Rw(Rw::Record | Rw::Elim) => {
            TokKind::Rw(Rw::Type) => self.past[k + 1],
            TokKind::Rw(Rw::Unfolding | Rw::Mod)
            TokKind::Rw(Rw::Use) => self.names_used(word, to),
            TokKind::SyntaxOpen => {
            true => self.todo.push(Todo::Term(Stretch {
            true => separator[k + 1],
            upto: vec![0; n + 1],
            while (lets.last()).is_some_and(|&(_, d)| d > depth || (d == depth && ends_an_item)) {
            while all.pop_if(|(end, _)| *end <= k).is_some() {}
            while let Some((name, fixity, at)) = named.next_if(|(.., at)| at.start <= k) {
            while open.len() > stay
            width,
            {
            {
            {
            {
            {
            |&k: &usize| matches!(self.kind(k), TokKind::Name | TokKind::Rw(Rw::Underscore));
            || (ann.toks[k].item_start || toks.toks[k].kind == Sep::Bar.kind())
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })),
            }));
            }),
            };
            };
            };
            };
            };
        !self.stays(column, r.first, r.last) && !r.hug.is_some_and(hugs)
        &mut self,
        &mut self,
        &self.signs
        (!self.stays(column, open, close)).then_some(self.opens[open])
        (first == t.ix()).then_some(run)
        (indent < self.width).then_some(column)
        (its_own.or(later).filter(|_| inside.is_some() && operand))
        (p.plan.joints[k]).is_some_and(|j| p.plan.runs[j.run].shape == Shape::Chain && j.last > k)
        (self.flat(first, last)).is_some_and(|w| column + w + self.rest[last] <= self.width)
        (self.is_a_word(name)
        (self.is_plain(from) && close < to && self.item_end(from + 1, close) == close)
        (self.kind(k) == TokKind::Name && !self.ann.toks[k].as_it_stands)
        (self.level_with(word + 1, to)).find(|&k| self.sep(k) == Some(sep))
        (self.level_with(word, to)).find(|&k| self.kind(k) == TokKind::Dot)
        (self.musts[last + 1] == self.musts[first + 1])
        (self.read[k].flatten()).is_some_and(|p| p.closes && p.hole && !p.joint)
        )
        .collect()
        .collect();
        .map(|(j, atom)| {
        .map(|(k, r)| (r.first, k))
        // (a module that is applied is laid as a term is)
        // (an operand that holds a sign is a chain, which has its turn)
        // (if an earlier argument could be opened too, none is, unless just one of the two is a list)
        // (the nearest token from here on that follows a comment)
        // (the outer scope first; in one scope, what has a fixity last, and of equals the first that was named last: each hides those before it)
        // (what a closed operator holds can be opened as it could be without the operator)
        // (what stands before its operand stays with it)
        // by their spelling: the parts in scope, each with the end of its scope
        // the open blocks, each with where its item in hand began
        // the open brackets; the open blocks, each with the number of brackets around it; the open lets, each with the number of both
        // where the operand in hand begins; the last `×` behind a binder, whose scope goes on to the end; how many chains stay open to the end for that
        all
        all.extend(open.into_iter().rev());
        all.reverse();
        ann,
        before: vec![0; n + 1],
        behind: Default::default(),
        comments_upto: vec![0; n + 1],
        debug_assert!(first >= t.ix(), "a run begins at a token that is written");
        ends: Option<usize>,
        filled: vec![None; n],
        for (from, to) in items {
        for (i, &(k, _)) in items.iter().enumerate() {
        for (k, &arrow) in arrows.iter().enumerate() {
        for (k, _) in self.items(from, to) {
        for all in [open, shut] {
        for chain in &chains {
        for k in (0..self.toks.len()).rev() {
        for k in 0..n {
        for k in 0..n {
        for k in 0..self.toks.len() {
        for k in all {
        for pair in items[head..].windows(2) {
        for pair in opens.windows(2) {
        for to in ends.into_iter().chain([close]) {
        from: usize,
        if !pieces.is_empty() {
        if chains.is_empty() {
        if end + 1 < to && self.kind(end + 1) == TokKind::VOpen {
        if from < to {
        if items.len() > together {
        if let Some(&last) = pieces.last() {
        if let Some((_, opens, sep)) = open.pop_if(|(close, ..)| *close == k) {
        if let Some(g) = ann.toks[k].group
        if let Some(hug) = hug {
        if levels {
        if list + 1 < to && self.kind(list + 1) != TokKind::LBrace {
        if mark + 1 < to {
        if self.before[close] == open {
        if self.begins_a_tail(from) {
        if self.filled[open].is_some() {
        if self.is(from, Rw::Elim)
        if self.is(from, Rw::Let)
        if self.is_plain(first) {
        if self.next_part.contains_key(&from) {
        if self.read[from].is_none() {
        if sep == Sep::Comma && items.iter().all(|item| self.is_a_word(*item)) {
        in_a_body: vec![false; n],
        items
        items.iter().for_each(|&item| self.inside(item));
        items.iter().for_each(|&item| self.inside(item));
        joint.fills && (stays(joint.last) || begins.is_some_and(stays))
        k + (k..self.toks.len()).take_while(tight).count()
        known: Vec::new(),
        let &[name, (open, past)] = items else {
        let (ann, all) = (self.ann, 0..self.toks.len());
        let (at, always) = (items[1].0, false);
        let (close, of_do) = (self.past[open] - 1, open > 0 && self.is(open - 1, Rw::Do));
        let (first, run) = *self.begin.get(k)?;
        let (from, to) = (items[0].0, items[items.len() - 1].1);
        let (from, to) = (self.only_item_in((from, to)))
        let (grown, bodies) = (lines.grown.borrow(), lines.bodies.borrow());
        let (last, earlier) = match *items {
        let (mut blocks, mut word, mut fixity) = (vec![(all.clone(), 0)], None, None);
        let (mut groups, mut blocks, mut lets) = (Vec::new(), Vec::new(), Vec::new());
        let (mut item, mut pieces) = ((from, to), Vec::new());
        let (mut items, mut k) = (Vec::new(), from);
        let (mut may, mut must) = (vec![false; n], vec![false; n]);
        let (mut open, mut all) = (Vec::<Chain>::new(), Vec::new());
        let (mut open, mut operand) = (Vec::new(), false);
        let (mut operand, mut binder, mut stay) = (0, None, 0);
        let (mut prev, mut after_comment, mut breaks, mut after_do) = (None, false, false, false);
        let (mut run, mut always, mut unless) = (run, always, None);
        let (open, close) = (open.ix(), close.ix());
        let (src, toks, ann) = (self.src, self.toks, self.ann);
        let [later, led, first] = self.known[self.nearest[k]?];
        let alone = self.item_end(piece, to) == to;
        let arrow = (self.items(from, to).get(1)).map(|item| item.0);
        let begins = joint
        let begins = self.filled_item((k, past)).filter(|_| fills);
        let begun = behind.map_or(&[][..], |all| {
        let behind = inside.and_then(|it| self.behind.get(&[text(it), text(k)]));
        let bracket = (items.len() > 1 || related)
        let chains = self.chains(&items);
        let close = self.past[from] - 1;
        let close = self.past[open] - 1;
        let close = self.past[open] - 1;
        let colon = self.find(Rw::Colon, from, eq);
        let column = column.filter(|_| self.opens[open] != Opens::Never);
        let comments = |all: &[Trivium]| all.iter().any(|it| matches!(it, Trivium::Comment(_)));
        let end = keyword.unwrap_or(to);
        let ends = |&k: &usize| matches!(self.kind(k), TokKind::VSep | TokKind::Semi);
        let ends = |next: usize| next - usize::from(self.kind(next - 1) == sep.kind());
        let ends: Vec<usize> = self.level_with(open + 1, close).filter(ends).collect();
        let first = from + usize::from(self.is(from, Rw::Use));
        let gives_way = |it: &(usize, usize)| self.hug(*it).is_none() || list(it.0) != list(last.0);
        let groups = self
        let groups: Vec<usize> = groups.collect();
        let handed = ann.operators.iter().filter(|it| it.0.contains(HOLE));
        let head = items.iter().take_while(sign).count();
        let hug = (self.hug(last).or(opened)).filter(|_| earlier.iter().all(gives_way));
        let hugs = |h: Hugged| {
        let inner = self.applies_to_one(items);
        let items = self.items(from, to);
        let items = self.items(from, to);
        let items = self.separated(open, sep);
        let its_own = begun.iter().rfind(|it| k < it.0.end).map(|it| it.1);
        let joint = self.joints[t.ix()].expect("a joint");
        let keyword = self.level_with(word, to).find(opens);
        let last = *arrows.last().expect("there is an arrow");
        let last = self.before[past];
        let levels = sep == Sep::Comma && self.kind(open) == TokKind::LBrace;
        let list = self.find(Rw::Use, word, to).unwrap_or(to);
        let list = |k| self.is(k, Rw::LBrack) && self.sep(k) == Some(Sep::Comma);
        let list = |open: usize, always: bool| {
        let mark = self.level_with(from, to).find(mark);
        let mark = |&k: &usize| {
        let marks = |&k: &usize| {
        let mut begins = None;
        let mut commented = usize::MAX;
        let mut from = open + 1;
        let mut in_scope = crate::hash::TextMap::<&str, Vec<(usize, usize)>>::default();
        let mut inner = self.applies_to_one(items).expect("it is a nest");
        let mut named = named.into_iter().peekable();
        let mut named: Vec<_> =
        let mut piece = from;
        let mut pieces = Vec::<(usize, usize)>::new();
        let mut shut: Vec<_> = open.iter().map(with_its_projections).collect();
        let mut signs: Vec<usize> = chains.iter().flat_map(|c| &c.signs).copied().collect();
        let mut starts: Vec<usize> = self.level_with(open + 1, close).filter(starts).collect();
        let n = toks.len();
        let named =
        let nearest = |all: &mut Vec<(usize, usize)>, k: usize| {
        let open: Vec<_> = open.into_iter().map(|k| (k, k + 1, k)).collect();
        let open: Vec<usize> = (0..self.toks.len()).filter(opens).collect();
        let opened = bracket.then_some(Hug {
        let opens = (from..to).filter(|&k| self.ann.toks[k].group.is_some());
        let opens = |&k: &usize| self.is(k, Rw::Where) || self.is(k, Rw::Mutual);
        let opens = |k: &usize| self.kind(*k) == TokKind::LParen || self.filled[*k].is_some();
        let opens: Vec<usize> = opens.chain([to]).collect();
        let operand = |from: usize, to: usize| {
        let past = match self.kind(k) {
        let r = &self.runs[run];
        let read = |k: usize| self.read[k].flatten();
        let run = self.run(Shape::Chain, from, to, last, ends);
        let run = self.run(Shape::Row, items[0].0, items[1].1, items[0].0, None);
        let run = self.run(Shape::Row, open + 1, self.past[open] - 1, open + 1, None);
        let sep = if self.is(word, Rw::Elim) {
        let sign = |&&(k, _): &&(usize, usize)| {
        let Some(sep) = self.sep(open) else {
        let starts = |&k: &usize| self.ann.toks[k].item_start;
        let stays = |last| self.stays(column.map(|c| c + self.lead[t.ix()]), t.ix(), last);
        let text = |k: usize| self.toks.toks[k].span.text(self.src);
        let tight = |&k: &usize| self.ann.toks[k].glued || self.kind(k) == TokKind::Dot;
        let together = 1 + usize::from(self.is_the_mark_instance(from + 1));
        let token = |i: usize| items.get(i).map_or(to, |item| item.0);
        let with_its_projections = |&k: &usize| (self.past[k] - 1, self.glued(self.past[k]), k);
        let word = from + (from..to).take_while(marks).count();
        lets: Default::default(),
        loop {
        match arrow.filter(|&k| self.name(k) == Some("←")) {
        match column {
        match inner.and_then(|it| self.applies_to_one(&it)) {
        match mark.map(|k| (k, self.kind(k))) {
        match self.begins_a_tail(from) {
        match self.kind(from) {
        match self.kind(from) {
        match self.kind(from) {
        match self.kind(word) {
        match todo {
        matches!(
        matches!(self.kind(k), TokKind::LBrace | TokKind::LInstance)
        may
        may[k] |= plan.joints[k].is_some()
        named
        named.reverse();
        nearest: vec![None; n],
        next_part: Default::default(),
        past: (1..=n).collect(),
        piece: usize,
        plan.rest[k] = match may[k + 1] {
        plan: Plan {
        read: vec![None; n],
        self.ann.toks[k].group.and_then(|g| g.sep)
        self.filled[from].filter(|_| self.past[from] == to)
        self.glued(from + 1) == to
        self.glued(past).min(to)
        self.groups_of_names(from, to);
        self.groups_of_names(list, to);
        self.head(Shape::Head, from, eq, to);
        self.hugs(ends, Hug { at, always });
        self.joints[t.ix()].map(|joint| joint.run)
        self.kind(k) == TokKind::LParen && self.sep(k).is_none()
        self.kind(k) == TokKind::Rw(r)
        self.level_with(from, to).find(|&k| self.is(k, r))
        self.musts[t.ix() + 1] > self.musts[t.ix()]
        self.name(k).is_some() && crate::parse::is_the_mark_instance(self.src, self.toks, k)
        self.plan.joints[k] = Some(Joint {
        self.plan.runs.len() - 1
        self.plan.runs.push(Run {
        self.projections((from, to));
        self.row(from + 1, colon.unwrap_or(eq), together);
        self.runs.len()
        self.runs[run].shape
        self.stays(column, t.ix(), self.ends[t.ix()])
        self.term(colon.unwrap_or(eq) + 1, eq, None);
        self.term(piece, to, alone.then_some(run));
        self.term(word + 1, list, None);
        self.todo.extend(groups.into_iter().map(Todo::Group));
        self.toks.toks[k].kind
        shape: Shape,
        shut.sort_unstable();
        signs.sort_unstable();
        src,
        starts.push(close);
        starts.windows(2).map(|at| (at[0], ends(at[1]))).collect()
        std::iter::successors(Some(from), |&k| self.past.get(k).copied())
        Stretch {
        Text::File => p.todo.push(Todo::Block(0)),
        Text::Term => p.term(0, n - 1, None),
        Text::UseTree => p.names_used(0, n - 1),
        Text::UseTree if p.is(0, Rw::From) => p.listing(0, n - 1),
        to: usize,
        todo: Vec::new(),
        toks,
        while k < to {
        while let Some((inner, close)) = self.only_item_in(item)
        while let Some(further) = self.applies_to_one(&inner) {
        while let Some(r) = run {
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
        } else if first + 1 < to && self.kind(first + 1) != TokKind::Dot {
        } else {
        })
        });
        });
        });
        });
        },
        }: Stretch,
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
    (atoms.iter().enumerate())
    ) -> usize {
    ) {
    // (a binder's `×` is a piece by itself, which stays on the binder's line)
    // (a separated group may be broken before its items and its closer, where its last separator is then written)
    /// [`Self::filled`], if the item is such a group and no more.
    /// [`Self::spine`] of what is no nest.
    /// `f (g (h (…)))`: the names fill their lines, and the innermost call is laid as any is.
    /// `from..to`, in which a term follows the token `mark`.
    /// `from..to`, with a joint before each of `arrows`.
    /// `let p : A = e`
    /// A chain of projections that goes on behind brackets, `((c.a.b).d.e).f`, is broken before the closing ones.
    /// A deep nest begins or ends in more brackets than a line has room for at the deepest margin: they are filled, a closing one with the projections behind it.
    /// a function and its arguments
    /// A function and its arguments. `related`: it is the right side of a relation.
    /// A group that holds no other is filled.
    /// a joint before each arrow, or before each operator of one level
    /// A joint of `run` before the piece `k..past`.
    /// a line may be broken before it: the first part of an infix operator, a later part of a prefix one
    /// a piece that fits no line of its own begins here, if it fits up to this token
    /// A sequence with no arrow in it: operators and their operands, or a function and its arguments.
    /// a term
    /// An `open` or `from` line. A list with no braces that does not fit behind its `use` fills the lines below.
    /// an item a line
    /// an operand follows it
    /// an operand stands before it, which is no inner one
    /// as many items on a line as fit: names
    /// binder groups, patterns, names or brackets, as many on a line as fit
    /// by the opener of a tuple or a list whose brackets stay beside its items, which are filled: the last token of its first item, or of that item's first if it is such a group
    /// by two spellings: the parts that follow the first in an operator, each with the tokens among which it holds, the nearest last
    /// for a `do`: the last token of its block; for the first token of an item of a filled list: the item's last
    /// for a `let`: its `=`; and for a `let` or an `unfold` its `in`, which a statement has not
    /// for a part of an operator: the next part, which ends the operand between them
    /// For each part of an operator that the text knows, the nearest parts of its spelling from there outward: a later part, a first part behind an operand, and any other first part. For a
    /// for each token: how many tokens before it must begin a line
    /// for each token: the columns before its text on one line (a space, a `|`)
    /// for each token: the columns behind it, up to the next place where a line may be broken
    /// for each token: the columns that all the tokens before it take on one line
    /// How many columns `first..=last` take on one line; `None` if a line must begin among them.
    /// how many of the columns in [`Plan::upto`] are those of comments
    /// How the separated group `open..=close`, begun at `column`, is opened, if it is.
    /// it is not its last
    /// it is not the operator's first part
    /// it is opened there even if it would fit whole on a line of its own
    /// it is the last operand of an operator
    /// it stays shut, unless a comment opens it: a list of levels, and an empty group
    /// Items with no operator among them that a line may be broken at. `last_of`: the sign whose chain they end.
    /// Lays out a `use` line, or its tree.
    /// name: the nearest part in scope that is spelled so.
    /// one joint, behind a `:`, `=`, `↦`, `←` or a binder's dot (before it, if it must begin a line)
    /// one joint, behind the `in` of a `let`, or behind the last part of an infix operator that has several
    /// one joint, behind the dot of a λ that follows an operator with no bracket, `m >>= λ x.`
    /// one joint, behind the opener of parentheses that end an application or a relation. It is broken only where they do not begin their line
    /// One walk over the tokens: how wide each is, which must begin a line, and what closes what. Gives the tokens before which a block may begin a line.
    /// part, once the sequence is read ([`Self::read_parts`]).
    /// Plans what an item holds.
    /// Reads which items of the sequence `from..to` are parts of operators, and which parts belong together.
    /// Sets [`Self::filled`]. A list of bracketed items stays unfilled, and so does a group that holds a comment or must take several lines.
    /// The `k`th run in the order in which they begin, if its first token is `t`.
    /// the arrows, `×`s and operators of one part that lead the line of their second operand where their chain is broken
    /// the block that this virtual token opens
    /// The chains of operators among `items`, each before those that it holds.
    /// The column by which to reckon on a line that is indented by `indent` and has reached `column`. `None`: the line begins where the width ends, so that breaking it
    /// The dot of the λ at `word`.
    /// The first `r` among those.
    /// The first token from `k` on that does not stand tight against the one before it.
    /// the first token of its last piece
    /// the inside of the bracket that this token opens
    /// The items of `from..to`, as many on a line as fit; the first `together` of them stay on one.
    /// The items of a separated group.
    /// The items of the filled group at `open`. Those of a group of its kind in its last place go on at the same margin.
    /// The items of the sequence `from..to`: where each begins, and the token behind it. A part of an operator is one item with the operand between it and the next
    /// The last piece of `run` can be opened at `hug`, and so can that of the runs that it ends.
    /// the last token before this one that is written where it stands: no virtual token and no separator
    /// the last token of the piece that begins here
    /// the last token that stands on that line
    /// the line is broken here only where that piece does not fit on it
    /// The opener of the fields or the cases that belong to the `record` or `elim` at `word`.
    /// the operator does not associate, as `≡`: it has two sides, and is no link of a chain
    /// The operators in scope: those that the text was handed, and those that it names itself, in a fixity line, in the list of an `open` line, or as a closed one,
    /// The run that may be broken before `t`.
    /// the run whose last piece it is
    /// the run whose last piece this one is, if that can be opened where this one can
    /// the runs by their first tokens, the outer first
    /// The text of the token `k`, if it is a name.
    /// the token behind a token, or behind the bracket, the block or the use of syntax that it opens
    /// The token behind the item that begins at `k`, in a sequence that ends before `to`.
    /// the token stands behind the `=` of a clause, and before the clause's `where`
    /// The tokens of `from..to` that stand in no bracket and no block that is opened there.
    /// what becomes of a separated group that does not fit, by its opener
    /// what each token was read as, in the whole of its sequence
    /// What part of an operator the token `k` is, if `operand` says whether one has just ended, and `inside` is the part that awaits its next.
    /// what stands between two parts of an operator
    /// What stands in a bracket that has no separators.
    /// What the parentheses hold with which an item begins, if that is one item.
    /// What the parentheses hold, if `items` are a name and one argument in parentheses.
    /// Where an item can be opened on the line on which it begins.
    /// Whether `first..=last`, begun at `column`, and what must follow on the same line stay within the width.
    /// Whether `run`, which begins at `column`, is broken at its joints, if what they break off would stand at `margin`.
    /// Whether an item is a binder group: `(x y : A)`, `{x : A}`, `[ φ ]`.
    /// Whether an item is one token, or a name with projections, which a text has as one token and a print as several.
    /// Whether the `do` block, or the item of a filled list, that begins with `t` at `column` fits on its line.
    /// Whether the item at `k` is a later part of an infix operator, which an operand follows.
    /// Whether the piece that begins with the joint `t` goes on the line that has reached `column`, and not on one at `margin`.
    /// Whether the token `k` opens parentheses that hold no list.
    /// Whether the token `k` opens the brackets of an implicit argument or binder, or of levels.
    /// which needs no fixity. Each holds in the block that names it, and in the head or clause that the block belongs to.
    /// would gain nothing, and only a comment or a block breaks it.
    always: bool,
    ann: &'a Ann,
    ann: &Ann,
    at: usize,
    at: usize,
    before: Vec<usize>,
    begin: Vec<(usize, usize)>,
    begins: Option<usize>,
    behind: crate::hash::TextMap<[&'a str; 2], Vec<(std::ops::Range<usize>, Part)>>,
    Block(usize),
    Body,
    Bound,
    bound: bool,
    ByItem,
    Chain,
    closes: bool,
    comments_upto: Vec<usize>,
    ends: Option<usize>,
    ends: Option<usize>,
    ends: Vec<usize>,
    File,
    Filled,
    filled: Vec<Option<usize>>,
    fills: bool,
    first: usize,
    fn applies_to_one(&self, items: &[(usize, usize)]) -> Option<Vec<(usize, usize)>> {
    fn arrows(&mut self, from: usize, to: usize, arrows: &[usize], ends: Option<usize>) {
    fn begins_a_tail(&self, k: usize) -> bool {
    fn binding(&mut self, from: usize, eq: usize, to: usize) {
    fn binds(&self, (from, to): (usize, usize)) -> bool {
    fn block(&mut self, open: usize) {
    fn bracket(&mut self, from: usize, to: usize) {
    fn call(&mut self, items: &[(usize, usize)], mut ends: Option<usize>, related: bool) {
    fn chains(&self, items: &[(usize, usize)]) -> Vec<Chain> {
    fn declaration(&mut self, from: usize, to: usize) {
    fn dot_of(&self, word: usize, to: usize) -> Option<usize> {
    fn fill(&mut self, mut open: usize, mut items: Vec<(usize, usize)>) {
    fn filled_item(&self, (from, to): (usize, usize)) -> Option<usize> {
    fn find(&self, r: Rw, from: usize, to: usize) -> Option<usize> {
    fn find_what_is_filled(&mut self) {
    fn fits(&self, column: usize, first: usize, last: usize) -> bool {
    fn flat(&self, first: usize, last: usize) -> Option<usize> {
    fn glued(&self, k: usize) -> usize {
    fn goes_on_with_its_sign(&self, k: usize) -> bool {
    fn group(&mut self, open: usize) {
    fn groups_of_names(&mut self, from: usize, to: usize) {
    fn head(&mut self, shape: Shape, from: usize, mark: usize, to: usize) {
    fn hug(&self, (from, to): (usize, usize)) -> Option<Hug> {
    fn hugs(&mut self, run: Option<usize>, Hug { at, always }: Hug) {
    fn inside(&mut self, (from, to): (usize, usize)) {
    fn is(&self, k: usize, r: Rw) -> bool {
    fn is_a_word(&self, (from, to): (usize, usize)) -> bool {
    fn is_plain(&self, k: usize) -> bool {
    fn is_the_mark_instance(&self, k: usize) -> bool {
    fn item_end(&self, k: usize, to: usize) -> usize {
    fn items(&self, from: usize, to: usize) -> Vec<(usize, usize)> {
    fn joint(&mut self, run: usize, (k, past): (usize, usize), fills: bool) {
    fn kind(&self, k: usize) -> TokKind {
    fn level_with(&self, from: usize, to: usize) -> impl Iterator<Item = usize> + '_ {
    fn list_of(&self, word: usize, to: usize) -> Option<usize> {
    fn listing(&mut self, word: usize, to: usize) {
    fn measure(&mut self, lines: &Lines) -> Vec<bool> {
    fn name(&self, k: usize) -> Option<&str> {
    fn names_used(&mut self, mut from: usize, to: usize) {
    fn nest(&mut self, items: &[(usize, usize)], ends: Option<usize>) {
    fn only_item_in(&self, (from, to): (usize, usize)) -> Option<(usize, usize)> {
    fn opens_braces(&self, k: usize) -> bool {
    fn operand(&mut self, items: &[(usize, usize)], ends: Option<usize>, last_of: Option<usize>) {
    fn operators(&mut self) {
    fn part(&self, k: usize, operand: bool, inside: Option<usize>) -> Option<Part> {
    fn planned(
    fn projections(&mut self, (from, to): (usize, usize)) {
    fn read_parts(&mut self, from: usize, to: usize) {
    fn row(&mut self, from: usize, to: usize, together: usize) {
    fn rows_of_brackets(&mut self) {
    fn run(
    fn sep(&self, k: usize) -> Option<Sep> {
    fn separated(&self, open: usize, sep: Sep) -> Vec<(usize, usize)> {
    fn sequence(&mut self, from: usize, to: usize, mut ends: Option<usize>) {
    fn spine(&mut self, items: &[(usize, usize)], ends: Option<usize>, related: bool) {
    fn statement(&mut self, from: usize, to: usize) {
    fn stays(&self, column: Option<usize>, first: usize, last: usize) -> bool {
    fn term(&mut self, from: usize, to: usize, ends: Option<usize>) {
    for k in (0..n.saturating_sub(1)).rev() {
    for k in 0..n {
    from: usize,
    from: usize,
    Group(usize),
    Head,
    hole: bool,
    hug: Option<Hugged>,
    in_a_body: Vec<bool>,
    Inner(usize, usize),
    joint: bool,
    joints: Vec<Option<Joint>>,
    known: Vec<[Option<Part>; 3]>,
    last: usize,
    last: usize,
    lead: Vec<usize>,
    led: bool,
    let (led, tail) = (name.starts_with(HOLE), name.ends_with(HOLE));
    let (mut open, mut separator) = (Vec::<(usize, bool, Sep)>::new(), vec![0; n]);
    let atoms: Vec<&str> = antt_text::atoms::atoms(name).collect();
    let links = |k: usize| {
    let mut may = p.measure(lines);
    let mut p = Planner {
    let mut plan = p.plan;
    let n = toks.len();
    let of_one_part = |k: usize| (p.read[k].flatten()).is_none_or(|p| !p.opens && !p.closes);
    lets: crate::hash::Map<usize, (Option<usize>, Option<usize>)>,
    level: u32,
    level: u32,
    lines: &Lines,
    match text {
    musts: Vec<u32>,
    nearest: Vec<Option<usize>>,
    Never,
    next_part: crate::hash::Map<usize, usize>,
    Opened,
    opens: bool,
    opens: Vec<Opens>,
    p.find_what_is_filled();
    p.operators();
    p.plan.signs = (0..n).filter(|&k| links(k) && of_one_part(k)).collect();
    p.rows_of_brackets();
    past: Vec<usize>,
    piece: usize,
    plan
    plan.begin = (plan.runs.iter().enumerate())
    plan.begin.sort_unstable();
    plan: Plan,
    pub(super) fn begins(&self, k: usize, t: TokIx) -> Option<usize> {
    pub(super) fn fits_from(&self, column: Option<usize>, t: TokIx) -> bool {
    pub(super) fn goes_on(&self, column: Option<usize>, margin: usize, t: TokIx) -> bool {
    pub(super) fn is_broken(&self, run: usize, column: Option<usize>, margin: usize) -> bool {
    pub(super) fn joint(&self, t: TokIx) -> Option<usize> {
    pub(super) fn must_begin_a_line(&self, t: TokIx) -> bool {
    pub(super) fn opened(&self, column: Option<usize>, open: TokIx, close: TokIx) -> Option<Opens> {
    pub(super) fn room(&self, indent: usize, column: usize) -> Option<usize> {
    pub(super) fn runs(&self) -> usize {
    pub(super) fn shape(&self, run: usize) -> Shape {
    pub(super) fn signs(&self) -> &[usize] {
    read: Vec<Option<Option<Part>>>,
    relates: bool,
    rest: Vec<usize>,
    Row,
    run: usize,
    runs: Vec<Run>,
    shape: Shape,
    signs: Vec<usize>,
    signs: Vec<usize>,
    Spine,
    src: &'a str,
    src: &str,
    Term(Stretch),
    Term,
    text: Text,
    to: usize,
    to: usize,
    todo: Vec<Todo>,
    toks: &'a Tokens,
    toks: &Tokens,
    unless: Option<usize>,
    upto: Vec<usize>,
    UseTree,
    while let Some(todo) = p.todo.pop() {
    width: usize,
    width: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
) -> Plan {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! A text is cut into RUNS, which nest as its terms do. A run has JOINTS, the tokens before which its line may be broken. The printer decides at a
//! comments. It does not look at the lines on which the tokens were written, so two texts that differ only there get one layout, if each comment keeps its token.
//! run's first token, where it knows the column, whether the run is broken ([`Plan::is_broken`]). The plan goes by the tokens, their side table and the
//! Where `antt fmt` may break a line, and how wide the text is between those places.
/// A name part of an operator.
/// How a run stays unbroken though it does not fit: its tokens up to `at` fit, and what begins with `unless` would not fit on a line of its own.
/// How many columns a line may hold, counted in code points.
/// The last piece of a run can be opened on the run's own line: a λ, a `do` block, a bracketed list, parentheses.
/// The level of an operator whose fixity is not known, as of one that an `open` line brings from a record's body: a line is broken there last.
/// The operators of one level that stand side by side in a sequence, and what they span. All by the numbers of the sequence's items.
/// The parts of the operator `name`.
/// The plan of `toks`, for lines of `width` columns.
/// What a run is, which says where the lines stand that it is broken into.
/// What the tokens are the tokens of.
const UNKNOWN: u32 = u32::MAX - 1;
enum Todo {
fn parts(name: &str, fixity: Option<Fixity>) -> Vec<(&str, Part)> {
impl Plan {
impl<'a> Planner<'a> {
pub const WIDTH: usize = 100;
pub(super) enum Opens {
pub(super) enum Shape {
pub(super) enum Text {
pub(super) fn plan(
pub(super) struct Plan {
struct Chain {
struct Hug {
struct Hugged {
struct Joint {
struct Part {
struct Planner<'a> {
struct Run {
struct Stretch {
use antt_text::atoms::HOLE;
use antt_text::show::{Assoc, Fixity};
use crate::fixity::TIMES_LEVEL as TIMES;
use crate::token::{Rw, TokIx, TokKind, Tokens, Trivium};
use super::{Ann, DEEPEST, Lines, Sep, space_between, spelled};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
