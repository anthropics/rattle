







































                            .any(|(x, _)| *ts.name_str(*x) == *name)
                            names[k] = Some(tok);
                            t.is_some_and(alike) && !same_place(other, place)
                        && matches!(self.pattern_at(*row, place), Ok(ast::Pat::Con { .. }))
                        ..
                        ..
                        .and_then(|g| data.constructors_of_any(*g))
                        .filter(|_| names[k].is_none())
                        .find(|g| data.con_ref(**g) == Some(*c))
                        .find(|k| skeleton[*k].as_ref().is_some_and(|b| self.el.fits(*x, b)));
                        .map(|tok| self.el.named_at(tok))
                        .ok_or(NoPattern::Another)?;
                        .or_else(|| Some(self.el.named_bare(passed_over[k]?, None))),
                        .take_while(|k| !explicit(k))
                        // (no text is read here: the id only says that the name can be written)
                        blanks[k] = Some(tok);
                        bound: false,
                        bound: true,
                        con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                        con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                        Err(NoPattern::LeftOpen)
                        false => NoPattern::Another,
                        here = here.alias(x.0, self.el.name(tok), self.el.binder_id(tok));
                        id: ast::BinderId::at(at),
                        id: self.el.binder_id(whole),
                        if !taken {
                        let alike = |t: TokIx| self.el.text(t) == self.el.text(tok);
                        let taken = (names.iter().zip(places)).any(|(t, (_, other))| {
                        name: self.el.name(whole),
                        name: self.el.terms().name(name),
                        pats,
                        self.pattern_at(*row, &up_to(place, 0)),
                        true => NoPattern::LeftOpen,
                        |row| matches!(self.writes_at(*row, &there), Writes::Name(t) if t == whole),
                        || (here.writable_in(ts).iter().flatten())
                        || kept_from_an_unwritable_binder(el.seen, &el.brought_here(), name)
                        }
                        }) || decided.iter().any(|(t, _)| *t != tok && alike(*t));
                    && (place.path.iter()).all(|step| matches!(step, PatStep::Tuple(..)));
                    &parts[(step.position(parts.len(), label)).ok_or(none)?]
                    (found, p)
                    (Labels::places().part(parts, *step)).ok_or(NoPattern::Another)?
                    (names.iter().chain(&above).flatten()).any(|t| el.text(*t) == name)
                    (rows.iter()).any(
                    (step, self.st.m.view(forced))
                    (whole, place.clone(), steps)
                    )
                    )
                    ..
                    ..
                    .all(|step| matches!(step, PatStep::Tuple(..))))
                    .chain(candidates.iter())
                    .find_map(|g| data.constructors_of_any(*g))
                    .is_some_and(|slot| label.row(slot).held.as_held().1.is_none())
                    .iter()
                    .ok_or(NoPattern::Another)?;
                    .ok_or(NoPattern::LeftOpen)?
                    .slot_of(*x)
                    // (a name that a host generated is no name to write the variable by: `Cx::alias`)
                    // (an implicit field that the pattern does not write)
                    // (One spelling names one PLACE: a later clause's `n` is not put beside another place's `n`. Two binders can stand at one place, an entry's old binder and the one that it was
                    // bound again by: they are one entry, and go by one name.)
                    _ => None,
                    _ => None,
                    above[k].filter(|tok| !taken(*tok) && self.el.binder_id(*tok).nameable())?;
                    ArgPat::Explicit(p) => Some(p),
                    ArgPat::Explicit(p) | ArgPat::Named(_, p) => p,
                    ArgPat::Named(..) => None,
                    argument: place.column as u32 + 1,
                    ast::Pat::Anon(_) => Some(None),
                    ast::Pat::Con {
                    ast::Pat::Con {
                    ast::Pat::Var(x) => Some(Some(*x)),
                    at_the_field(self.el, &declared.fields, pats, *k).ok_or(NoPattern::LeftOpen)?
                    break;
                    break;
                    con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                    con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                    continue;
                    here.the_text_writes(value, WrittenAs::Term(written, here.lvl()), None);
                    if candidates.iter().any(|g| data.con_ref(*g) == Some(c)))
                    if let Some(tok) = names[k].or(blanks[k]).filter(|_| x.0.0 < here.lvl().0) {
                    let (el, ts) = (&*self.el, self.el.terms());
                    let declared = (candidates.iter())
                    let found = (cursor..skeleton.len())
                    let label = |k| super::super::text::label(self.el, self.el.name(labels[k]));
                    let labels = labels.iter().map(|t| self.el.name(*t)).collect();
                    let none = match labels.rest {
                    let there = up_to(place, *steps);
                    let whole = Whole {
                    let whole = Whole {
                    matches!(
                    matches!(row, Row::Clause(..))
                    named_in_the_text: names[k].is_some(),
                    part_of: above[k]
                    pats,
                    PatStep::Con(c, k),
                    return Err(NoPattern::Another);
                    return Err(NoPattern::LeftOpen);
                    return Err(NoPattern::NameAbove(*x));
                    return None;
                    return Some((whole, place.clone(), 0));
                    Some((x, names_alone(parts)?, Some(labels)))
                    whole: place.path.is_empty(),
                    Writes::Blank(_) | Writes::Nothing => {}
                    Writes::Blank(tok) if first == Some(clause) => {
                    Writes::Name(tok) => {
                    Writes::Name(tok) if !self.el.binder_id(tok).nameable() => {}
                    Writes::Name(tok) if self.el.binder_id(tok).nameable() => Some(tok),
                    Writes::NameAbove(tok) => above[k] = above[k].or(Some(tok)),
                    y.0.0 > x.0.0 && y.0.0 < here.lvl().0 && same_place(other, place)
                    }
                    }
                    }
                    },
                    },
                    };
                    };
                    };
                && label
                && let (value, Some(ty)) = label.row(slot).held.as_held()
                && let Some(slot) = slot_at(label, &up_to(place, *steps))
                (
                (_, ast::Pat::Anon(_)) => return Err(NoPattern::LeftOpen),
                (_, ast::Pat::Var(x) | ast::Pat::Hyp(x, _)) => {
                (PatStep::Tuple(..), ast::Pat::Record(_, labels, parts)) => {
                (PatStep::Tuple(..), ast::Pat::Tuple(parts)) => {
                (place.path[steps..]
                (projections && rows.iter().all(left_out) && !means_something()).then_some(name)
                (self.at_the_column(member, pats, place.column)).ok_or(NoPattern::LeftOpen)?
                (value, written) = (fields.get(*k), ts.add(Tm::Proj(written, label)));
                ) => {
                *x,
                ..
                ..
                ..
                ..
                .any(|row| matches!(self.pattern_at(*row, place), Ok(ast::Pat::Con { .. })))
                .collect();
                .collect::<Option<Vec<_>>>()
                .filter(|(y, other)| {
                .filter_map(|a| match a {
                .find_map(|row| match self.writes_at(*row, &place) {
                .map(|(y, _)| *y)
                .map(|c| Row::Clause(member, c))
                .map(|p| match p {
                .max_by_key(|y| y.0.0);
                .nth(nth)
                .then(|| {
                // (A binder that no clause names, and that the clause in hand writes as `_`, is tied to that `_`: then a refusal that shows it says where the text binds it, and to write a name
                // (scope checking may leave several candidates of one spelling: the columns are those of the constructor whose cases are gone through)
                // there: `Cx::blank_that_binds`.)
                _ => None,
                _ => None,
                _ => return Err(NoPattern::Another),
                ArgPat::Explicit(p) => ((cursor..end).find(explicit), p),
                ArgPat::Named(x, p) => {
                ast::Pat::Con { pats, .. } => to_read.extend(pats.iter().map(|a| match a {
                ast::Pat::Hyp(r, named) if *named == h => return Some(*r),
                ast::Pat::Tuple(parts) | ast::Pat::Record(.., parts) => to_read.extend(parts),
                ast::Pat::Var(_) | ast::Pat::Anon(_) | ast::Pat::Hyp(..) => {}
                at_the_field(self.el, &declared.fields, pats, place.column)
                body: (body, self.el.span(body)),
                bound_again: Vec::new(),
                column: (!cases.with_a_motive).then_some(column),
                column: None,
                column: None,
                column: Some(column),
                con: PatHead::Con(candidates) | PatHead::As(_, candidates),
                continue;
                continue;
                decided: Vec::new(),
                else {
                else {
                Err(NoPattern::NameAbove(_) | NoPattern::LeftOpen) => true,
                false => return Err(NoPattern::LeftOpen),
                here = here.define(self.st, name.name, name.id, ty, value);
                here = here.define(self.st, self.el.name(*tok), id, ty, value);
                here,
                if *k >= fields.len() {
                if let Some(name) = passed_over[k] {
                if names[k].is_some() {
                if noted.insert(way.clone()) {
                let (PatStep::Tuple(k, _), antt_values::View::Rec(labels, fields)) =
                let (Row::Clause(member, _), None, None) = (rows[0], names[k], above[k]) else {
                let ast::Pat::Con {
                let binder = *member.of.columns.get(place.column)?;
                let ClauseLhs::Patterns { pats, .. } = &clause.lhs else {
                let data = self.el.seen.directory();
                let declared = (candidates.iter().find(its_own).into_iter())
                let forced = self.st.force(value).v;
                let its_own = |g: &&_| data.con_ref(**g) == self.cases_of;
                let label = self.st.name(self.st.m.terms.labels(labels)[*k]);
                let left_out = |row: &Row<'_, 'a>| {
                let means_something = || {
                let name = &*member.of.skeleton.get(binder)?.as_ref()?.name;
                let projections = !place.path.is_empty()
                let steps = (0..place.path.len()).find(|steps| {
                let whole =
                m::Stands {
                match self.writes_at(rows[clause], place) {
                matched: Vec::new(),
                matches!(row, Row::Case { pattern: ast::Pat::Con { con: PatHead::Con(candidates) | PatHead::As(_, candidates), .. }, .. }
                matches!(self.pattern_at(*row, place), Ok(ast::Pat::Con { span, .. }) if *span == split)
                names[*k].is_none() && !bound_again.iter().any(|(old, _)| old == x)
                None => {
                Ok(_) | Err(NoPattern::Another) => false,
                Ok(ast::Pat::Con {
                Ok(ast::Pat::Record(_, labels, parts)) => {
                Ok(ast::Pat::Tuple(parts)) => Some((x, names_alone(parts)?, None)),
                Ok(ast::Pat::Var(_) | ast::Pat::Hyp(..) | ast::Pat::Anon(_)) => true,
                opened: Vec::new(),
                pattern,
                pattern,
                pattern,
                pattern:
                return Some(p);
                Row::Case { pattern, .. } => writes_c(pattern),
                Row::Clause(..) => None,
                rows.iter().any(|row| {
                Some(later) => bound_again.push((*x, later)),
                span,
                stands: Vec::new(),
                true => pattern,
                tuples: Vec::new(),
                way.push(*k);
                whole,
                wholes.push((*name, here.lvl(), value));
                Writes::Name(tok) if self.el.binder_id(tok).nameable() => Some((tok, slot)),
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } = pattern
                })
                })
                })
                })
                })
                }) => candidates.iter().any(|g| data.con_ref(*g) == Some(*c)),
                })),
                }),
                })?;
                },
                };
                };
                };
                };
                };
                };
            (held.iter()).find(|(held, place)| *held == c && stands_at_the_split(place))?;
            (parts.iter())
            (pats.iter())
            (rows.iter())
            ));
            .all(|(c, place)| match self.pattern_at(row, place) {
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .filter(|(_, place)| {
            .filter(|(_, x, _)| x.0.0 < here.lvl().0 && !bound_again.iter().any(|it| it.0 == *x))
            .filter(|(k, (x, _))| {
            .filter(|(slot, _)| matches!(label.row(*slot).parts, Parts::Con(..)))
            .filter(|(x, place)| x.0.0 < here.lvl().0 && place.path.is_empty())
            .filter(|row| self.makes_the_case(**row, &held))
            .filter_map(|(k, (_, place))| {
            .filter_map(|(k, (slot, place))| match self.writes_at(rows[k], &place) {
            .filter_map(|(k, x, place)| match self.pattern_at(rows[k], place) {
            .filter_map(|(place, blank)| (!alone || blank.is_none()).then_some(place))
            .filter_map(|(slot, place)| written(&place).then_some(slot))
            .find(|(_, place)| matches!(self.writes_at(row, place), Writes::Name(tok) if is_y(tok)))
            .find_map(|row| self.pattern_at(*row, place).ok().and_then(writes_c))
            .flat_map(|k| decided_in(label).into_iter().map(move |at| (k, at)))
            .flat_map(|k| places.iter().map(move |(x, place)| (k, *x, place)))
            .map(|(k, (_, place))| {
            .map(|(pattern, ..)| pattern)
            .map(|(pattern, body, whole)| Row::Case {
            .map(|(slot, _)| slot)
            .map(|(x, place)| (*x, place.column as u32 + 1))
            .then(|| member.ast.span(clause.body))
            // ("argument 2": of a FUNCTION's clauses alone. The columns of an `elim` expression are no arguments of anything that the text declares: what it matches on, or, under a written
            // (a case writes nothing for the implicit binders that the form opens)
            // (under a written motive: the column is a field, or a dimension, of the case's own constructor)
            // motive, the fields of a case's constructor.)
            _ => None,
            _ => None,
            _ => None,
            _ => true,
            ArgPat::Named(x, p) if !x.tok.is_inserted() && el.fits(*x, binder) => Some(p),
            ast::Pat::Con {
            bound_again,
            cursor = found.map_or(end, |k| k + 1);
            decided,
            else {
            Err(NoPattern::NameAbove(above)) => Writes::NameAbove(above),
            for (k, (_, place)) in places.iter().enumerate() {
            for step in &place.path[*steps..] {
            held.push((*c, place));
            here,
            here.the_text_writes(value, WrittenAs::Name(level), None);
            if !matches!(rows[0], Row::Clause(..)) {
            if !wholes.iter().any(|(defined, ..)| defined == name)
            if found == Some(wanted) {
            if let (false, (value, Some(ty))) = (bound, label.row(*slot).held.as_held()) {
            let (found, p) = match a {
            let before = (fields.iter().take(k).filter(|f| f.implicit.is_none())).count();
            let bound = (here.writable_in(self.el.terms()).iter().flatten()).any(|(_, y)| *y == id);
            let c = of_the_cube?;
            let id = self.el.binder_id(*tok);
            let is_its_case = |row: &&Row<'_, 'a>| {
            let later = (places.iter())
            let mut way = vec![level.0 as usize];
            let mut written = ts.add(Tm::Var(Ix(here.lvl().0 - 1 - level.0)));
            let nth = before + k.saturating_sub(fields.len());
            let Some(&(_, level, mut value)) = wholes.iter().find(|(defined, ..)| defined == name)
            match later {
            match p {
            matched,
            matches!(place.path.last(), Some(PatStep::Con(d, _)) if *d == c)
            matches!(rows[0], Row::Case { column: None, .. }) || (its_own_names && first.is_some());
            matches!(self.writes_at(*row, place), Writes::Name(x) if self.el.binder_id(x).nameable())
            Ok(_) | Err(NoPattern::LeftOpen | NoPattern::Another) => Writes::Nothing,
            Ok(ast::Pat::Anon(blank)) => Writes::Blank(*blank),
            Ok(ast::Pat::Con { span, .. }) => Some(*span),
            Ok(ast::Pat::Tuple(parts)) => !parts.is_empty(),
            Ok(ast::Pat::Var(x) | ast::Pat::Hyp(x, _)) => Writes::Name(*x),
            opened,
            p = match (step, p.within_its_name()) {
            return (member.clauses.iter())
            return here;
            return Named {
            return None;
            return None;
            return rows.iter().find(is_its_case).map(Row::body);
            return rows.iter().find_map(|row| match row {
            return Some(place);
            return Vec::new();
            Row::Case {
            Row::Case {
            Row::Case {
            Row::Case { body, .. } => (self.el.ast, body.0),
            Row::Case { body, .. } => body.1,
            Row::Case { whole, .. } => *whole,
            Row::Clause(_, clause) => clause.span,
            Row::Clause(member, clause) => (member.ast, clause.body),
            Row::Clause(member, clause) => member.ast.span(clause.body),
            Row::Clause(member, clause) => {
            rows.iter()
            rows.iter().any(|row| {
            stands,
            stands.push((
            tuples,
            within(self.el.toks.span(m.of.name)) || m.clauses.iter().any(|c| within(c.span))
            written => matches!(written, Ok(ast::Pat::Record(..) | ast::Pat::Con { .. })),
            {
            |k: &usize| skeleton.get(*k).is_none_or(Option::is_none) && columns.contains(k);
            |tok: TokIx| (names.iter().flatten()).any(|t| self.el.text(*t) == self.el.text(tok));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => (candidates.iter()).any(|g| data.con_ref(*g) == self.cases_of),
            } => match place.column == column {
            } => {
            } if candidates.iter().any(|g| data.con_ref(*g) == Some(c)) => Some(*span),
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
            },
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
        &self,
        &self,
        &self,
        &self,
        &self,
        (cases.written())
        (decided_in(label).into_iter())
        (rows.iter())
        (self.members.iter()).position(|m| {
        (slots_of(label).into_iter())
        )
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|(x, place)| {
        .filter_map(|(slot, place)| Some((label.row(slot).own?, place)))
        .map(|(_, place)| place)
        .map(|(k, slot)| (*slot, PatPlace::column(k)))
        .map(|(k, slot)| (*slot, PatPlace::column(k)))
        .map(|(k, slot)| (*slot, PatPlace::column(k)))
        // (A binder with no name in the skeleton that is no column is a proof's, which is never written. One past the skeleton is a dimension, or a binder of what the result type computes to.)
        // (a refusal of the function as a whole is told at its name)
        // (not where the one clause that gives names writes `_`: there a name can be written)
        // (one spelling names one place, as above; and what lies between the whole and the component is projections alone)
        // (under a written motive the label holds the constructor's fields, and not the constructor: the case is the one whose own pattern is `c`'s)
        // (Under a written motive the label holds the fields of the case's constructor, and not the constructor: the case is known by the cube's, `of_the_cube`.)
        // (under a written motive the label's columns are those of the one case: another case's patterns say nothing of them)
        // (where no clause writes anything for an implicit argument that the match has opened: the signature's name for it, unless that spelling means something here, which to bind it so would hide)
        // the clause, or the case, in which the refusal lies comes first
        // The place that was split: one at which the label holds `c`, and at which some row writes the pattern that stands at `split`. (A label can hold one constructor at several places.)
        // where the clause in which the refusal lies writes `_`
        _ => (0, 0, 0),
        at: Span,
        at: Span,
        at: Span,
        body: (TmRef, Span),
        c: ConRef,
        clause_at: Span,
        column: Option<usize>,
        column: place.column,
        column: usize,
        columns: usize,
        columns: usize,
        decided: &[(TokIx, Slot)],
        for (_, level, value) in wholes {
        for (k, (x, place)) in places.iter().enumerate() {
        for (name, place, steps) in opened {
        for (name, place, steps) in opened.iter().rev() {
        for (tok, slot) in decided {
        for a in pats {
        for clause in clauses {
        for step in place.path.iter() {
        found.push((slot, place));
        held.iter()
        here
        here
        here: Cx,
        if let Parts::Con(c, _) = parts {
        if let Some(member) = member.and_then(|i| self.members.get(i)) {
        if let Some(Row::Case { column: None, .. }) = rows.first() {
        if let Some(Row::Case { column: None, .. }) = rows.first() {
        if opened.is_empty() {
        if rows.is_empty() {
        if rows.is_empty() || rows.iter().any(takes_apart) {
        if slot == wanted {
        its_own_names: bool,
        label: &Label<K>,
        label: &Label<K>,
        label: &Label<K>,
        label: &Label<K>,
        label: &Label<K>,
        label: &Label<K>,
        label: &Label<K>,
        let (_, place) =
        let (ast, body) = match row {
        let (columns, skeleton) = (&member.of.columns, &member.of.skeleton);
        let (mut here, ts) = (here.at_a_leaf(), self.el.terms());
        let (mut rows, data) = (self.rows(member, columns), self.el.seen.directory());
        let (one, None) = (making.next()?, making.next()) else {
        let (Some(cases), Some(column)) = (self.local.as_deref(), columns.checked_sub(1)) else {
        let alone =
        let clause = member.clauses.iter().find(|clause| clause.span == at)?;
        let clauses = first.into_iter().chain(others);
        let data = self.el.seen.directory();
        let data = self.el.seen.directory();
        let data = self.el.seen.directory();
        let data = self.el.seen.directory();
        let decided: Vec<(TokIx, Slot)> = (first.into_iter())
        let end = skeleton.len().max(wanted + 1);
        let explicit =
        let first = rows.iter().position(in_hand);
        let held = held_by(label);
        let held = held_by(label);
        let in_hand = |row: &&Row<'_, '_>| row.span().start <= at.start && at.end <= row.span().end;
        let in_hand = |row: &Row<'_, '_>| row.span().start <= at.start && at.end <= row.span().end;
        let is_y = |tok| super::super::text::body_of(self.el, ast, &[tok], body) != Body::Term;
        let makes_it = |row: &&Row<'_, 'a>| self.makes_the_case(**row, &held);
        let matched = (places.iter().zip(&blanks))
        let member = self.members.get(self.member_at(at)?)?;
        let mut above: Vec<Option<TokIx>> = vec![None; places.len()];
        let mut blanks: Vec<Option<TokIx>> = vec![None; places.len()];
        let mut bound_again = Vec::new();
        let mut cursor = 0;
        let mut making = rows.iter().filter(makes_it);
        let mut names: Vec<Option<TokIx>> = vec![None; places.len()];
        let mut noted: crate::hash::Set<Vec<usize>> = Default::default();
        let mut p = match row {
        let mut stands = Vec::with_capacity(places.len());
        let mut to_read: Vec<&ast::Pat> = (self.local.as_deref()?.written())
        let mut wholes: Vec<(Whole, Lvl, Val)> = Vec::new();
        let names_alone = |parts: &[ast::Pat]| {
        let opened = (places.iter().enumerate())
        let others = (0..rows.len()).filter(|k| !alone && Some(*k) != first);
        let parts = &label.row(slot).parts;
        let parts = label.row(slot).parts.steps();
        let parts = label.row(slot).parts.steps();
        let passed_over: Vec<Option<&str>> = (places.iter().enumerate())
        let place = place_of_the_slot(label, slot)?;
        let row = *rows.iter().find(|row| row.span() == at)?;
        let row = rows.iter().find(|row| row.span() == clause_at)?;
        let rows = self.rows(member, columns);
        let rows = self.rows(member, columns);
        let rows = self.rows(member, label.columns.len());
        let rows = self.rows(member, label.columns.len());
        let rows = self.rows(member, label.columns.len());
        let rows = self.rows(member, label.columns.len());
        let rows = self.rows_of_these_columns(member, label.columns.len());
        let rows = self.rows_of_these_columns(member, label.columns.len());
        let stands_at_the_split = |place: &PatPlace<K>| {
        let taken =
        let takes_apart = |row: &Row<'_, 'a>| match self.pattern_at(*row, &place) {
        let tuples = (first.into_iter())
        let wanted = *columns.get(column)?;
        let within = |outer: Span| outer.start <= at.start && at.end <= outer.end;
        let writes_c = |p: &ast::Pat| match p {
        let written = |place: &PatPlace<K>| {
        match self {
        match self {
        match self.pattern_at(*row, place) {
        match self.pattern_at(row, place) {
        matches!(member.ast.get(clause.body), ast::Tm::Elim { cases, .. } if cases.is_empty())
        member: &Member<'a>,
        member: Option<usize>,
        member: Option<usize>,
        member: Option<usize>,
        member: Option<usize>,
        member: Option<usize>,
        member: Option<usize>,
        member: Option<usize>,
        mut here: Cx,
        mut here: Cx,
        Named {
        None
        None
        None => {
        of_the_cube: Option<ConRef>,
        Ok(p.within_its_name())
        opened: &[Opened],
        path: place.path[..steps].into(),
        pats: &'p [ArgPat],
        pattern: &'p ast::Pat,
        place: &PatPlace<K>,
        place: &PatPlace<K>,
        place: &PatPlace<K>,
        places: &[(MVar, PatPlace<K>)],
        row: Row<'p, 'a>,
        rows
        rows.iter().find(in_hand).is_some_and(|row| {
        rows.retain(|row| match row {
        slot = label.row(slot).parts.at(*step)?;
        slot: Slot,
        Some(
        Some(binder) => pats.iter().find_map(|a| match a {
        Some(one.body())
        Some(PatStep::Con(_, k)) => (place.path.len(), place.column, *k),
        split: Span,
        to_read.extend(parts.map(|(step, s)| (s, place.then(step))));
        to_read.extend(parts.map(|(step, s)| (s, place.then(step))));
        to_read.extend(parts.steps().map(|(step, s)| (s, place.then(step))));
        while let Some(p) = to_read.pop() {
        whole: Span,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }),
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
    (wholes_of(label).into_iter())
    ) -> bool {
    ) -> Cx {
    ) -> Cx {
    ) -> Named {
    ) -> Option<&'p ast::Pat> {
    ) -> Option<Option<TokIx>> {
    ) -> Option<Slot> {
    ) -> Option<Span> {
    ) -> Option<Span> {
    ) -> Option<Span> {
    ) -> Result<&'p ast::Pat, NoPattern> {
    /// [`Self::rows`], but under a written motive only the cases of the constructor whose fields the columns are.
    /// `c` at the place that was split. The crate tells such a refusal at `split`, which is the pattern that the FIRST clause alive at the split writes there, whatever its constructor: a clause
    /// `columns` columns (12.2: the implicit binders that the form opens come before what it matches on). Empty in a judge that has neither.
    /// `here`, a refusal's context, with each of `places` under the name that the text gives it, in the clauses of the function `member` or in the cases of the `elim` expression; and where each
    /// `here`, with each name of `decided` ([`Named::decided`]) defined as what its slot holds, as at a leaf (20.7a, 2): so no other variable is shown by it. A name that `here`
    /// `here`, with each variable that the match has opened defined under the text's name as what its slot now holds, as at a leaf (20.7a, 2); and with the notes by which a refusal shows that value
    /// a blank, `_`, at the place itself
    /// A name at a place above it: the clause has a variable where the match has taken a value apart, as an opening in the equations does with a variable at a record type (8.2).
    /// a name, at the place itself
    /// An entry's old binder, with the binder by which the entry was bound again: two that stand at one place. A name of the text can be given to one binder only (`Cx::alias`): the later has it, and the
    /// and a record's first fields, at which its equations are taken first, after its later ones.
    /// another constructor on the way, or no pattern at all
    /// another constructor, or another form of pattern, stands on the way
    /// as `a`, and a component as `a.left`: the text can write neither `left` nor the record of the components. `Cx` reads only so many notes, the newest first: so the wholes are noted last,
    /// binds already, such as the whole of what was opened, is left alone, and so is a dimension's.
    /// earlier is shown as the later.
    /// False: it is an implicit argument that no clause binds. It goes by the signature's name, as if the clause bound it so, which the refusal advises.
    /// goal; a whole clause is no place for a term. A clause makes the case if, wherever the label has a constructor, it writes that constructor, or a name or a blank there or above, or nothing. None
    /// If no clause, or case, takes apart what stands at `slot`: the first name that one writes there, if any.
    /// If the whole body of the clause, or the case, at `at` is `elim y [ ]`: the slot of `y`, if `label` has a constructor there.
    /// implicit binder's that is called `x`, and none beyond the next explicit one (spec §4.11).
    /// it has a name at a place above it
    /// it leaves the place open: a blank above it, an implicit argument or field that it does not write, or a left-hand side with no patterns
    /// Its pattern `c p̄`; its body and the body's span, and its own span. `column`: the column at which the pattern stands, that of what the `elim` matches on; none under a written motive, where the case is a match
    /// neither.
    /// of its own and its columns are c's fields and dimensions (12.1).
    /// stands. `its_own_names`: the refusal's terms are read in the clause in which `at` lies, where another clause's names mean nothing.
    /// such a variable apart where the refusal is made, and the text has no name for it ([`Reads::with_the_texts_tuples`]).
    /// text has no place to name such a one ([`Reads::closed_by_its_reason`]).
    /// The body of the clause that makes the case `label`, where exactly ONE clause of the function does: a refusal of that case stands there, where the clause's variables are in scope and a hole shows the
    /// The components of the variables that the match has opened and the text writes whole ([`Judge::with_what_was_opened`]).
    /// The field `r` beside which a case of the `elim` expression writes the name at `h`, as `(r → h)`.
    /// The function in whose clauses `at` lies, or at whose name, by its position among those that are compiled together. None in a judge that compiles no function, and for a span that lies in
    /// The names that the clause, or the case, in which the refusal lies writes where an index equation has decided the value, each with its slot ([`Judge::with_what_was_decided`]).
    /// The pattern that `row` writes at `place`; or why it writes none there.
    /// The pattern that a clause writes for the column `column` (3.8), read as `text::shape` reads a left-hand side: an explicit pattern is the next explicit binder's, and `{x = p}` the next
    /// the place open.
    /// The rows of the match of which a refusal is told: the clauses of the function `member`; in a judge for an `elim` expression, its cases, whose patterns stand at the last of the label's
    /// The slots that an index equation has decided, and at which some clause, or case, writes a constructor's pattern.
    /// The variables at whose places the clause, or the case, in which the refusal lies writes a tuple or a record's pattern of names and blanks. The match has not taken
    /// The whole arguments of a function by clauses, still variables where the refusal is made, that some clause MATCHES: it writes a constructor's pattern there. Each with its number, from 1. The
    /// the whole clause, or the whole case
    /// What `row` writes at `place`.
    /// Where `at` is a whole clause whose body is `elim y [ ]`, which the crate tells at the clause (4.8): that body.
    /// where several clauses do: such a case has no one body. (Clauses do not overlap, 4.4: so of a case that the tree has split as far as the clauses write, one clause fits.)
    /// Where the clause, or the case, at `clause_at` writes a constructor's pattern at `place`: that pattern's span. For a refusal's `related`.
    /// Where the text writes the constructor `c` of the case `label`, in which an index equation arose: the pattern of `c` in the first clause, or case of an `elim`, that makes the case and writes
    /// Whether `row` makes the case whose label holds the constructors `held`: wherever the label has a constructor, the row writes that constructor, or a name or a blank there or above, or leaves
    /// Whether the clause, or the case, in which `at` lies writes a name at `place`.
    /// with which nothing need be wrong. None where no row writes `c` there (a variable or a blank covers the case), or the place is not found.
    a.column == b.column && a.path == b.path
    all
    all
    all
    all.retain(|(slot, _)| label.row(*slot).own.is_none());
    all.retain(|(slot, _)| matches!(label.row(*slot).parts, Parts::Whole));
    all.sort_by_key(position);
    Another,
    Blank(TokIx),
    Case {
    Clause(&'p Member<'a>, &'p scope::Clause),
    el: &crate::elab::shows::Elab<'_>,
    fields: &[crate::directory::FieldInfo],
    fn at_the_column<'p>(
    fn body(&self) -> Span {
    fn makes_the_case(&self, row: Row<'_, 'a>, held: &[(ConRef, PatPlace<K>)]) -> bool {
    fn pattern_at<'p>(
    fn rows(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'a>> {
    fn rows_of_these_columns(&self, member: Option<usize>, columns: usize) -> Vec<Row<'_, 'a>> {
    fn span(&self) -> Span {
    fn writes_at(&self, row: Row<'_, 'a>, place: &PatPlace<K>) -> Writes {
    for step in place.path.iter() {
    found
    held
    id: ast::BinderId,
    k: usize,
    LeftOpen,
    let mut all = slots_of(label);
    let mut all = wholes_of(label);
    let mut all: Vec<PatPlace<K>> = (places_of(label).into_iter())
    let mut found = Vec::new();
    let mut held = Vec::new();
    let mut slot = *label.columns.get(place.column)?;
    let mut to_read: Vec<(Slot, PatPlace<K>)> = (label.columns.iter().enumerate())
    let mut to_read: Vec<(Slot, PatPlace<K>)> = (label.columns.iter().enumerate())
    let mut to_read: Vec<(Slot, PatPlace<K>)> = (label.columns.iter().enumerate())
    let position = |place: &PatPlace<K>| match place.path.last() {
    match fields.get(k).and_then(|f| f.implicit.as_ref()) {
    Name(TokIx),
    NameAbove(TokIx),
    NameAbove(TokIx),
    None
    Nothing,
    PatPlace {
    pats: &'p [ArgPat],
    pub(super) bound: bool,
    pub(super) bound_again: Vec<(MVar, MVar)>,
    pub(super) decided: Vec<(TokIx, Slot)>,
    pub(super) fn as_the_text_names_them(
    pub(super) fn body_of_the_case(
    pub(super) fn constructor_pattern_at(
    pub(super) fn decided_and_matched(&self, member: Option<usize>, label: &Label<K>) -> Vec<Slot> {
    pub(super) fn elim_of_no_case(&self, at: Span) -> Option<Span> {
    pub(super) fn field_written_with(&self, h: TokIx) -> Option<TokIx> {
    pub(super) fn member_at(&self, at: Span) -> Option<usize> {
    pub(super) fn name_of_the_whole(
    pub(super) fn names_the_place(
    pub(super) fn pattern_of_the_case(
    pub(super) fn split_with_no_case(
    pub(super) fn with_what_was_decided(
    pub(super) fn with_what_was_opened(
    pub(super) here: Cx,
    pub(super) matched: Vec<(MVar, u32)>,
    pub(super) name: Name,
    pub(super) opened: Vec<Opened>,
    pub(super) stands: Vec<(MVar, m::Stands)>,
    pub(super) tuples: Vec<reads::WrittenApart>,
    Some(slot)
    while let Some((slot, place)) = to_read.pop() {
    while let Some((slot, place)) = to_read.pop() {
    while let Some((slot, place)) = to_read.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
) -> Option<&'p ast::Pat> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! argument it is, or of which argument it is a part. The cases of an `elim` expression are read as clauses are ([`Row`]). No verdict reads anything here.
//! first the clause in which the refusal lies, then the function's other clauses, in the text's order. What no clause names keeps the crate's name, and its [`m::Stands`] says so, and says which
//! The crate names a binder after a hint: the signature's binder, a constructor's declared field, the pattern of some clause that was alive at a split, or nothing. A refusal is read by
//! The names that the text gives to what a refusal speaks of, and where each stands in the text's patterns.
//! whoever wrote the clauses, and mends them by it. So, before anything is printed, each live variable that stands at a pattern place (11.1) takes the name that the text writes at that place:
/// A live component for which the text has no name: the whole's name, the component's place, and how many of that place's steps lead to the whole.
/// A row of the text's patterns: a clause of a function, or a case of an `elim` expression.
/// An opened variable, as a refusal names it.
/// and no state in hand tells of no places (`Failed::placed`); and a label can be older than the refusal, and hold the old binder of an entry that has been bound again since.
/// Each constructor that `label` holds, with its place.
/// otherwise than a step of `place` says (another constructor, or a tuple for a constructor).
/// The pattern place of each slot of `label` that holds a variable of its own, read off the label: a column, then a step for each constructor or tuple on the way (11.1). A refusal that is made with a label
/// The pattern place of the slot `wanted` of `label`, whatever it holds.
/// The pattern that a constructor pattern's arguments `pats` write for field `k` of the constructor, a path constructor's dimensions counting as its last fields (11.1).
/// The place to which the first `steps` steps of `place` lead.
/// The slot of `label` that stands at `place`; none where the label has no such column, has not been taken apart so far down, or takes a slot apart
/// The slots of `label` that are not taken apart and hold no variable of their own, each with its place.
/// The slots of `label` that are not taken apart, each with its place.
/// The slots of `label`, each with its place.
/// What a clause writes at a pattern place.
/// Where the dimensions of a path constructor's cube stand in `label`: the places of the dimensions of each pattern of `c` that it holds, the outermost first.
/// Where the variables of a refusal stand, and the refusal's context with the text's names in it.
/// Why a clause writes no pattern at a place.
enum NoPattern {
enum Row<'p, 'a> {
enum Writes {
fn at_the_field<'p>(
fn decided_in(label: &Label<K>) -> Vec<(Slot, PatPlace<K>)> {
fn held_by(label: &Label<K>) -> Vec<(ConRef, PatPlace<K>)> {
fn slots_of(label: &Label<K>) -> Vec<(Slot, PatPlace<K>)> {
fn up_to(place: &PatPlace<K>, steps: usize) -> PatPlace<K> {
fn wholes_of(label: &Label<K>) -> Vec<(Slot, PatPlace<K>)> {
impl Row<'_, '_> {
impl<'a, 'g, 'v> Judge<'_, 'a, 'g, 'v> {
pub(super) fn dimensions_of(label: &Label<K>, c: ConRef) -> Vec<PatPlace<K>> {
pub(super) fn place_of_the_slot(label: &Label<K>, wanted: Slot) -> Option<PatPlace<K>> {
pub(super) fn places_of(label: &Label<K>) -> Vec<(MVar, PatPlace<K>)> {
pub(super) fn same_place(a: &PatPlace<K>, b: &PatPlace<K>) -> bool {
pub(super) fn slot_at(label: &Label<K>, place: &PatPlace<K>) -> Option<Slot> {
pub(super) struct Named {
pub(super) struct Whole {
pub(super) type Opened = (Whole, PatPlace<K>, usize);
use antt_matches::text::Body;
use antt_terms::syntax::{Ix, Tm};
use crate::ast::{self, ArgPat, PatHead, TmRef};
use crate::elab::shows::{WrittenAs, kept_from_an_unwritable_binder};
use crate::scope::{self, ClauseLhs};
use crate::token::TokIx;
use super::*;
use super::super::Member;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
