
































                            label: field,
                            named_by: FieldNamedBy::PatternOfARecord,
                            of: self.show(cx, ty),
                        ..Goal::part(ty)
                        .1
                        .at(label.at));
                        ahead,
                        binds = binds.or(Some(label));
                        Err(TypeMismatch::PatternBindsAFieldWithImplicits { field }.at(it.at))
                        expected,
                        expected,
                        fields: fields.collect(),
                        let field = Thing::Text(it.name);
                        let record = self.thing_of_type(head);
                        let record = self.thing_of_type(head);
                        record,
                        return Err(OutOfScope::PrivateField { field, record }.at(label.at));
                        return Err(TypeMismatch::FieldTwiceInAPattern { field }.at(label.at));
                        return Err(TypeMismatch::HasNoField {
                        TypeMismatch::TuplePatternAtADeclaredRecord { record }.at(at)
                        want,
                        wanted,
                        wanted: s.tele.len() as u32,
                        written,
                        written: parts.len() as u32,
                        }
                    .at(at)
                    .at(at)
                    .at(at),
                    .map(|()| new)
                    actual,
                    asked,
                    break;
                    el.given_anew((cx, e), (kept, was), inside, &under)?
                    expected,
                    ExpectedRecord::TupleAtADeclaredRecord { expected }.at(at)
                    ExpectedRecord::TupleAtALabeledRecord { expected }.at(at)
                    false => (label.at, label.at),
                    field,
                    field,
                    field: bare(s.names[k]),
                    found.push(part(self, s, pat, k));
                    Goal {
                    if hidden {
                    if skeleton != 0 && !matches!(self.tree[pat], Pat::Blank) {
                    if std::mem::replace(&mut met[k], true) {
                    in_part,
                    k,
                    kept
                    lent.fixity,
                    lent.way.iter().map(|l| self.m.name(l)).collect(),
                    let (field, of) = (bare(s.names[k]), el.show(cx, goal.ty));
                    let (hidden, skeleton) = self.field_row(s, k);
                    let (label, of) = (Thing::Text(written.name), el.show(cx, goal.ty));
                    let (name, field) = (self.name(label.name), Thing::Text(label.name));
                    let (record, fields) = (el.thing_of_type(head), left.map(|it| bare(*it.0)));
                    let (written, wanted) = (parts.len() as u32, s.tele.len() as u32);
                    let field = Thing::Text(label.name);
                    let left = s.names.iter().zip(&given).filter(|it| it.1.is_none());
                    let record = self.thing_of_type(head);
                    let refuse = |it: Label| {
                    let Some(k) = s.names.iter().position(|&l| l == name) else {
                    let under = path(el, k) + ".";
                    names,
                    None => ExpectedRecord::TuplePatternAtNoProduct { expected }.at(at),
                    not_a_field(label, of, declared, None).at(written.at)
                    of: self.show(cx, ty),
                    Ok(el.check(cx, el.tree[parts][order[k]], goal))
                    reason,
                    return binds.map_or(Ok(found), refuse);
                    return Err(OutOfScope::PatternOfARecordWithPrivateFields { record }.at(at));
                    return Err(TypeMismatch::FieldGivenTwice { field }.at(label.at));
                    return Ok(new);
                    return Ok(open);
                    self,
                    self.blank(cx, ty, self.tree.at(e), BlankOrigin::StandIn, Role::StandIn)
                    self.hover_field(cx, Hovered::Token(label.at), s.declared, k, false);
                    Some(_) => ExpectedRecord::TuplePatternAtALabeledRecord { expected }.at(at),
                    Some(s) if s.declared.is_some() => {
                    Some(s) if self.is_product(s) => TypeMismatch::TuplePatternOfAnotherLength {
                    true => (Place { end, ..label.at }, Place { start, end }),
                    TypeMismatch::MissingField { field, of }.at(at)
                    TypeMismatch::MissingFieldsOfARecord {
                    TypeMismatch::TupleOfAnotherLength {
                    undetermined,
                    undetermined,
                    wrong.extend(no.and_then(Result::err));
                    wrong.extend(wrong.is_empty().then_some(no));
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    },
                    };
                    };
                "a binder has a pattern that can fail; match on the variable in the body",
                && way.is_empty()
                (
                (None, None) => ProjectionAtNoRecord { field, actual },
                (None, None, _) => return None,
                (None, Some(_), Some(_)) => {
                (None, Some(asked)) => PositionAtNoProduct { asked, actual },
                (None, Some(k), None) => {
                (Some(r), it.labels, &*it.fields)
                (Some(undetermined), None) => ProjectionAtAnOpenType {
                (Some(undetermined), Some(asked)) => PositionAtAnOpenType {
                (Some(written), _, declared) => {
                )
                )?),
                .and_then(|r| self.looks.field(self.m.outer_id(r.0).1, k as u32));
                .at(at))
                .expect("a field of the record");
                .filter(|_| skeleton != 0 || self.wording)
                .iter()
                .lends;
                .looks
                .map(|l| self.m.name(l));
                .name(label.name)
                .names
                .position(|&l| l == first[0])
                .row(self.looks.field(wire, k as u32).filter(|_| opened)?)
                .split('.')
                .tree
                // (what names an item that is not admitted is no fault of the text)
                _ => s.names.iter().position(|&l| l == name),
                at = (out, ty);
                at,
                build(el)
                changed[j] && el.m.terms.mentions(s.tele[k], ix, ix + 1)
                el.guarded(cx, goal.ty, at, build)
                el.hover(cx, || Noted::Label(label, goal.ty));
                el.hover(cx, || Noted::Label(label.at, goal.ty));
                el.hover_field(cx, Hovered::Token(label.at), s.declared, k, true);
                el.same_types(cx, at, [was, goal.ty], !in_part, kept)
                Err(expected) => ExpectedRecord::TupleAtNoProduct { expected }.at(at),
                Err(ExpectedRecord::PatternOfARecordAtNoRecord { expected }.at(at))
                Err(if self.is_product(s) || s.declared.is_some() && numbered {
                Err(match shape {
                Err(TypeMismatch::PatternOfARecordLeavesOutAField {
                false => None,
                for &(label, pat) in &self.tree[parts] {
                if !rest && self.has_private(s) {
                if let open @ Some(_) = self.m.blocker(head) {
                Kernel::Sort(antt_tree::ids::Sort { data, sort })
                label: field,
                last.2 = fixity.or(last.2);
                let (field, part) = (bare(self.m.name(&field)), Thing::Text(part.name));
                let (inner, ty) = self.field(cx, s, record, k);
                let (mut found, mut met) = (Vec::new(), vec![false; s.tele.len()]);
                let (of, updated) = (self.show(cx, ty), self.show_tm(cx, old.tm));
                let (out, found) = self.synth_update(cx, e, r, fields, false)?;
                let (out, ty) = self.synth_former(cx, e)?;
                let (out, ty, _) = self.project_label(cx, (label.at, label.at), at, step, by)?;
                let (start, end) = (next, next.wrapping_add(step.len() as u32));
                let (term, ty) = (self.show_tm(cx, out.tm), self.show(cx, head));
                let [field, names] = [field, names].map(|it| bare(el.m.name(&it)));
                let [field, names] = [k, j].map(|it| path(el, it));
                let all = self.product_labels(s.tele.len());
                let at = match plain {
                let data = self.m.outer_id(d.0).1;
                let each = |(k, &pat)| part(self, s, pat, k);
                let expected = self.show(cx, goal.ty);
                let expected = self.show(cx, ty);
                let expected = self.show(cx, ty);
                let field = format!("{under}{}", self.m.text_of(first[0]));
                let further = self.shape(ty)?;
                let head = self.m.former(at.1);
                let it = self.m.record(r);
                let ix = (k - 1 - j) as u32;
                let kept = |expected, actual, reason| TypeMismatch::KeptFieldHasAnotherType {
                let lent = lends.iter().find(|it| it.name == text)?;
                let mut binds = None;
                let new = if in_part {
                let numbered = s.tele.len() >= 2 && s.names.iter().all(|l| numbers.contains(l));
                let numbers = self.m.terms.labels(all);
                let part = if rest.is_empty() { other.1 } else { label };
                let path = |el: &Self, k| format!("{under}{}", el.m.text_of(s.names[k]));
                let record = self.thing_of_type(head);
                let record = self.valued(cx, record);
                let row = |r: RecId| self.looks.field(self.m.outer_id(r.0).1, k as u32);
                let Some(j) = names else {
                let Some(k) = met.iter().position(|&it| !it && !rest) else {
                let step = (self.m.name(step), None);
                let tree = self.tree;
                let ty = self.m.former(ty);
                named_by,
                next = end.wrapping_add(1);
                no => {
                None => extra = extra.or(Some(label)),
                of,
                Ok(el.check(cx, text, goal))
                Ok(tree[parts].iter().enumerate().map(each).collect())
                Ok(undetermined) => ExpectedRecord::TupleAtAnOpenType { undetermined }.at(at),
                return Err(not_a_field(field, of, s.declared, Some(updated)).at(label.at));
                return Err(OutOfScope::PrivateField { field, record }.at(written));
                return Err(TypeMismatch::FieldGivenWholeAndInPart { field, part }.at(label.at));
                return Ok(el.check(cx, *text, goal));
                return Ok(new);
                return self.check_box(cx, e, parts, head);
                return self.meet(cx, e, out, ty, goal);
                self.fields((cx, e), s, |el, k, goal| {
                self.may_be_built(s, at)?;
                self.meet(cx, e, out, found, goal)
                self.project_label(cx, (at, written), (out, ty), (l, None), named_by)
                self.project_label(cx, at, (out, ty), (l, None), by)
                self.way(cx, further, inner, wanted)?
                Some(&l) if l == name => Some(j),
                Some(Err(no)) if !self.wording || no.is_declined() => return Ok(Err(no)),
                Some(Err(no)) if no.kind() == Refused::DependsOnUnadmitted => {
                Some(k) => self.hover_field(cx, Hovered::Token(label.at), s.declared, k, true),
                Some(k) if given[k].replace((label.at, text)).is_some() => {
                Some(Ok(out)) => out,
                steps.push((label, s.declared.and_then(row), None));
                true => Some(one(
                TypeMismatch::FieldNameAtAProduct { field, of }.at(written)
                TypeMismatch::RecordHasNoField { field, term, ty }.at(written)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if s.declared.is_some() {
                } else {
                } else {
                })
                })
                })?
                },
                },
                };
                };
                };
                };
                };
            (_, true, None) if named_by != FieldNamedBy::Open => {
            (_, true, Some(asked)) => TypeMismatch::ProductHasFewerComponents { asked, of }.at(at),
            (Pat::Record { .. }, None) => {
            (Pat::Record { parts, rest }, Some(s)) => {
            (Pat::Tuple(parts), _) => {
            (Pat::Tuple(parts), Some(s)) if self.is_product(s) && s.tele.len() == parts.len() => {
            (Some(_), ..) => {
            (way.collect(), label, text)
            )),
            ..old
            .at(at));
            .at(written),
            _ => Err(Finding::internal(
            _ => return None,
            _ => return Thing::None,
            _ => TypeMismatch::HasNoField {
            _ => unreachable!(),
            _ => {
            at = self.m.push_on(at, if want { out.val } else { Val::DEAD });
            declared,
            each[k].push((rest, label, text));
            el.record_value(cx, e, fields, goal)
            el.told.hovers.truncate(noted);
            el.update(cx, e, (old, ty), fields)
            el.update_now(cx, e, (old, ty), fields)
            Err(expected) => ExpectedRecord::RecordValueAtNoRecordType { expected }.at(at),
            expected: of,
            false => go(self),
            false => s.declared.and_then(|_| s.names.iter().map(place).collect()),
            for step in self.tree.name(label.name).split('.') {
            if !states {
            if fields.is_empty() && matches!(self.m.view(head), View::Type(_)) {
            if hidden {
            if let [(way, label, text)] = &inside[..]
            if let Some(last) = self.lifts.steps.as_mut().and_then(|it| it.last_mut()) {
            if let Some(other) = each[k].iter().find(|it| it.0.is_empty() != rest.is_empty()) {
            if let Some(steps) = &mut self.lifts.steps {
            if self.m.kind_of(head) == Some(Kind::HComType) {
            label,
            labels,
            let ((kept, was), in_part) = (el.field(cx, s, old, k), !inside.is_empty());
            let (by, text) = (FieldNamedBy::Projection, self.tree.name(label.name));
            let (hidden, skeleton) = self.field_row(s, k);
            let (mut at, by) = ((old, ty), FieldNamedBy::Projection);
            let (open, actual) = (self.m.blocker(head), self.show(cx, ty));
            let (out, ty) = self.field(cx, s, out, k);
            let (rest, fixity) = if lends.is_empty() {
            let (ty, ahead) = (self.m.eval_in(at, a), self.field_row(s, k).1);
            let (whole, ty) = el.field(cx, s, whole, k);
            let build = |el: &mut Self| {
            let field = Thing::Text(it.name);
            let field = Thing::Text(label.name);
            let found = match read {
            let found = way.iter().try_fold((out, ty, 0), step)?;
            let inside = std::mem::take(&mut each[k]);
            let k = match s.names.get(j) {
            let k = s
            let lends = &self
            let mut next = label.at.start;
            let mut steps = way.iter().zip(text.split('.'));
            let name = self.name(label.name);
            let names = (0..k).find(names);
            let names = |&j: &usize| {
            let new = el.update(cx, e, (old, ty), fields)?;
            let noted = el.told.hovers.len();
            let old = el.check(cx, r, Goal::wanted(ty))?;
            let open = el.paths_lead((cx, old, ty), fields);
            let opened = self.looks.field_is_opened(wire, k as u32) == Some(true);
            let out = match found {
            let plain = label.at.end.checked_sub(label.at.start) == Some(text.len() as u32);
            let read = wrong.is_empty() || self.first_open(ty).is_none();
            let rest = [&first[1..], &way[1..]].concat();
            let Some((first, _)) = self.way(cx, s, old, way[0]) else {
            let stated = el.quote(cx, ty);
            let step = |(out, ty, _), &l| {
            let way = self
            match k {
            names,
            None => Err(wrong(el, Some(k)).expect("a refusal")),
            None => Ok(Out::term(self.mk(Node::Rec(s.labels, &terms)))),
            Ok(if goal.want || el.each_part_is_read() {
            Ok(Out::term(el.mk(Node::The(stated, new.tm))))
            Ok(undetermined) => ExpectedRecord::RecordValueAtAnOpenType { undetermined }.at(at),
            open.ok()?.map(On::Blank)
            Part { pat, whole, cx, ty }
            record
            return (false, 0);
            return Err(match (open.map(told::blank), asked) {
            return Err(match self.open_or_shown(cx, goal.ty) {
            return Err(refusal);
            return Err(self.no_record_type(cx, at, goal.ty));
            return Err(self.no_record_type(cx, at, ty));
            return Err(TypeMismatch::FieldGivenTwice { field }.at(it.at));
            return known;
            return Ok(());
            return Ok((out, ty, skeleton));
            return Ok(found);
            return self.given_anew((cx, e), (old, ty), given, "");
            return Some((vec![wanted], None));
            root = inner;
            self.hover_field(cx, Hovered::Token(written), s.declared, k, false);
            self.m.field_type(s.ty, record.val, k),
            self.mk(Node::Proj(record.tm, s.names[k])),
            self.told.field = (s.declared)
            self.valued(cx, record)
            Some(([vec![s.names[k]], rest].concat(), fixity))
            Some((label, text)) => {
            Some(first) => Err(first.and_also(wrong)),
            Some(match (extra, missing, s.declared) {
            Some(order) => {
            steps.try_fold((old, ty, 0), |(out, ty, _), (&l, step)| {
            tele,
            terms.push(out.tm);
            Text::Proj(_, label) => (self.name(label.name), None, label.at),
            Text::ProjN(_, k, written) => (self.number(k as usize), Some(k), written),
            tm: self.m.out().var(0),
            true => self.at_its_head(cx, e, ty, go),
            true => Some(Vec::from_iter(0..parts.len())),
            true if self.infers(r) != Infers::No => {
            ty,
            updated,
            use ExpectedRecord::*;
            View::Data(d, sort, ..) => {
            View::Record(r, ..) => Kernel::Record(self.m.outer_id(r.0).1),
            View::Record(r, ..) => {
            View::RecTy(labels, tele) => (None, labels, tele),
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
            } else {
            } else {
            })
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
        (0..s.tele.len()).find_map(|k| {
        (at, written): (Place, Place),
        (cx, e): (Cx, TmId),
        (cx, e): (Cx, TmId),
        (cx, old, ty): (Cx, Out, Val),
        (label, asked): (Name, Option<u32>),
        (old, ty): (Out, Val),
        (old, ty): (Out, Val),
        (old, ty): (Out, Val),
        (Out { tm, val }, ty)
        (out, ty): (Out, Val),
        );
        // a path is one that can be projected
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        Err(match (s.declared, self.is_product(s), asked) {
        Err(OutOfScope::RecordValueWithPrivateFields { record }.at(at))
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        fields: List<(Label, TmId)>,
        for &(label, _) in &self.tree[fields] {
        for (j, &(label, text)) in self.tree[fields].iter().enumerate() {
        for (k, (&a, want)) in s.tele.iter().zip(named).enumerate() {
        for (way, label, _) in given.iter().filter(|it| it.0.len() > 1) {
        for (way, label, text) in given {
        found
        found
        given: Vec<Given>,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        if !self.has_private(s) {
        if let Node::Var(_) = self.m.node(root) {
        if let Some(&known) = self.records.fields.get(&(r, k)) {
        if let Some((way, fixity)) = s.declared.and_then(|_| self.way(cx, s, out, label)) {
        if let Some(it) = each.iter().find_map(again) {
        if let Some(k) = s.names.iter().position(|&l| l == label) {
        if let Some(refusal) = s.declared.and_then(|_| wrong(self, missing)) {
        if s.names.contains(&wanted) {
        let (at, head) = (self.tree.at(e), self.m.former(goal.ty));
        let (at, head) = (self.tree.at(e), self.m.former(goal.ty));
        let (at, head) = (self.tree.at(e), self.m.former(ty));
        let (at, until) = (self.tree.at(e), Until::Asked(Box::new(open)));
        let (by, noted) = (FieldNamedBy::Projection, self.told.hovers.len());
        let (declared, labels, tele) = match self.m.view(ty) {
        let (head, field) = (self.m.former(ty), bare(label));
        let (head, ty) = (self.m.former(goal.ty), goal.ty);
        let (label, asked, written) = match self.tree[e] {
        let (mut given, mut extra) = (vec![None; s.tele.len()], None);
        let (name, stated) = (Name(0), self.quote(cx, ty));
        let (old, ty) = self.synth(cx, r, true)?;
        let (old, ty) = self.unwrapped(cx, self.tree.at(r), old, ty)?;
        let (out, ty) = self.unwrapped(cx, at, out, ty)?;
        let (tm, ty) = (
        let (wire, params) = (self.m.outer_id(r.0).1, self.m.record(r).params.len() as u32);
        let (wire, text) = (self.m.outer_id(s.declared?.0).1, self.m.text_of(wanted));
        let again = |all: &Vec<Given>| Some(all.get(1).filter(|it| it.0.is_empty())?.1);
        let at = self.tree.at(e);
        let changed = Vec::from_iter(each.iter().map(|it| !it.is_empty()));
        let each = |&(label, text): &(Label, TmId)| {
        let found = (self.looks.field_is_hidden(wire, k as u32), skeleton);
        let found = self.project_label(cx, (at, written), (out, ty), (label, asked), by);
        let given: Vec<Given> = self.tree[fields].iter().map(each).collect();
        let go = move |el: &mut El| {
        let head = self.m.former(ty);
        let inner = self.define(cx, Called::Hint(name), ty, old.val);
        let it = match self.m.view(ty) {
        let labels = self.product_labels(parts.len());
        let missing = given.iter().position(Option::is_none);
        let mut at = self.m.record_fields(s.ty).expect("a record type").0;
        let mut each: Vec<Vec<Given>> = vec![Vec::new(); s.tele.len()];
        let mut root = old.tm;
        let mut terms = Vec::with_capacity(s.tele.len());
        let mut wrong = Vec::new();
        let mut wrong = wrong.into_iter();
        let named = self.m.named_later(s.tele);
        let named = self.m.names_inner(s.tele[k], k);
        let names = self.m.terms.labels(labels);
        let new = self.given_anew((inner, e), (x, ty), given, "")?;
        let noted = self.told.hovers.len();
        let numbered = self.m.terms.labels(labels);
        let of = self.show(cx, ty);
        let open = move |el: &mut El| {
        let order = match s.labels == labels {
        let out = self.at_its_head(cx, e, ty, move |el| {
        let out = self.fields((cx, e), s, |el, k, goal| match given[k] {
        let part = |el: &mut Self, s, pat, k| {
        let place = |l| numbered.iter().position(|it| it == l);
        let record = if named {
        let record = self.thing_of_type(s.ty);
        let row = self.looks.field(wire, k as u32);
        let shape = self.shape(head);
        let skeleton = row.map_or(0, |row| self.skeleton_of_row(row, params + 1));
        let Some(r) = s.declared else {
        let Some(s) = self.shape(head) else {
        let Some(s) = self.shape(head) else {
        let Some(s) = self.shape(head) else {
        let Some(s) = self.shape(head) else {
        let val = (record.val.some()).map_or(Val::NONE, |r| self.m.proj(r, s.names[k]));
        let wrong = |el: &mut Self, missing: Option<usize>| {
        let x = Out {
        match (pat, shape) {
        match order.filter(|it| it.len() == parts.len()) {
        match self.headed_by_a_blank(head) {
        match self.open_or_shown(cx, ty) {
        mut one: impl FnMut(&mut Self, usize, Goal) -> Res<Res<Out>>,
        named_by: FieldNamedBy,
        None => TypeMismatch::NotAField { label, of },
        Ok((out, ty))
        Ok(match wrong.next() {
        Ok(None)
        Ok(Out::term(self.m.out().let_in(name, stated, old.tm, new.tm)))
        r: TmId,
        r: TmId,
        s.declared.is_none() && s.tele.len() >= 2 && s.labels == self.product_labels(s.tele.len())
        s.declared.is_some() && (0..s.tele.len()).any(|k| self.field_row(s, k).0)
        s: Shape<'h>,
        self.at_its_head(cx, e, goal.ty, move |el| el.tuple(cx, e, parts, goal))
        self.at_its_head(cx, e, goal.ty, move |el| {
        self.fields((cx, e), s, |el, k, goal| {
        self.looks.row_of(it).map_or(Thing::None, Thing::Item)
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.out().position(k)
        self.m.out().positions(n)
        self.may_be_built(s, at)?;
        self.may_be_built(s, at)?;
        self.records.fields.insert((r, k), found);
        self.the_last_field_counts(noted, Some(e));
        self.told.hovers.truncate(noted);
        self.wait(cx, ty, at, until, Speaks::Refuses, move |el, _| {
        Some(_) => TypeMismatch::NotAFieldOfTheRecord {
        Some(Shape {
        states: bool,
        under: &str,
        while let Node::Proj(inner, _) = self.m.node(root) {
        wrong(self, None).map_or(out, Err)
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })
        })
        })
        })
        })?
        })?;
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
        };
        };
    ) -> Res<(Out, Val)> {
    ) -> Res<(Out, Val, u32)> {
    ) -> Res<Option<BlankId>> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Res<Out>> {
    /// (s4 §4.6); an outer `Err` ends it.
    /// `record r { f = e }` against a type (s4 §4.6).
    /// `under`: the labels on the way here, each with its dot.
    /// A record value against a type (s4 §4.6).
    /// A tuple against a type (s4 §4.6).
    /// An update and the type of `r`; `states`: no type is expected, so the term states it.
    /// Builds the fields in the type's order, field k by `one`. A run that words a refusal reads on past a wrong part
    /// Field `k` of a record in hand, and its type.
    /// How a finding names a declared record or data type.
    /// of a declared record's field: whether it is hidden here, and its skeleton
    /// Projects by a label, which may be a number; the places are those of the whole and of the label.
    /// The blank on which the type of a field is stuck, through which a label leads.
    /// the data declarations that have literals (literal.rs)
    /// The label that is this number.
    /// The labels that lead to what `record.wanted` means, through the fields that a declared record opens; and the fixity that the line which lists it gives.
    /// the numerals that are written out in constructors, by the successor (literal.rs)
    /// The parts of a tuple's or a record's pattern, at a type that is not open.
    /// The projection `e` from a term in hand (s4 §4.5): the term, its type, and its skeleton. It does not wait.
    /// the types of binder groups, each in its context (former.rs)
    BlankOrigin, ExpectedRecord, Kind as Refused, Scope as OutOfScope, Shown, Thing, TypeMismatch,
    declared: Option<RecId>,
    declared: Option<RecId>,
    fields: antt_values::hash::Map<(RecId, usize), (bool, u32)>,
    fn field(&mut self, cx: Cx, s: Shape, record: Out, k: usize) -> (Out, Val) {
    fn field_row(&mut self, s: Shape, k: usize) -> (bool, u32) {
    fn fields(
    fn given_anew(
    fn has_private(&mut self, s: Shape) -> bool {
    fn is_product(&mut self, s: Shape) -> bool {
    fn may_be_built(&mut self, s: Shape, at: Place) -> Res {
    fn no_record_type(&mut self, cx: Cx, at: Place, ty: Val) -> Finding {
    fn number(&mut self, k: usize) -> Name {
    fn paths_lead(
    fn record_value(
    fn shape(&mut self, ty: Val) -> Option<Shape<'h>> {
    fn tuple(&mut self, cx: Cx, e: TmId, parts: List<TmId>, goal: Goal) -> Res<Out> {
    fn update(
    fn update_now(
    fn way(&mut self, cx: Cx, s: Shape, record: Out, wanted: Name) -> Option<Way> {
    label: Thing,
    labels: Labels,
    match declared {
    names: &'h [Name],
    of: Shown,
    pub bound: [Option<Option<u32>>; 3],
    pub fn check_record(
    pub fn check_tuple(&mut self, cx: Cx, e: TmId, parts: List<TmId>, goal: Goal) -> Res<Out> {
    pub fn check_update(
    pub fn parts_of(&mut self, cx: Cx, pat: Pat, whole: Out, ty: Val, at: Place) -> Res<Vec<Part>> {
    pub fn product_labels(&mut self, n: usize) -> Labels {
    pub fn project(&mut self, cx: Cx, e: TmId, out: Out, ty: Val) -> Res<(Out, Val, u32)> {
    pub fn project_label(
    pub fn synth_update(
    pub fn thing_of_type(&mut self, ty: Val) -> Thing {
    pub groups: Vec<(Out, crate::Sort, Cx)>,
    pub unary: antt_values::hash::Map<ConId, Vec<Tm>>,
    tele: &'h [Tm],
    Thing::Bare(told::sym(name))
    ty: Val,
    updated: Option<Shown>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Default)]
) -> TypeMismatch {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Tuples, records, projections and updates (s4 §4.5, §4.6).
/// A field that an update gives: the labels that lead to it, and where they are written.
/// A record type in head form.
fn bare(name: Name) -> Thing {
fn not_a_field(
impl<'h> El<'_, 'h> {
pub struct State {
struct Shape<'h> {
type Given = (Vec<Name>, Label, TmId);
type Way = (Vec<Name>, Option<Fixity>);
use antt_tree::finding::parts::FieldNamedBy;
use antt_tree::finding::{
use antt_tree::made::Hovered;
use antt_tree::rows::{Fixity, Kernel};
use antt_tree::syntax::{Label, List, Pat, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{BlankId, ConId, Kind, Labels, Name, Node, RecId, Tm, Val, View};
use crate::call::Infers;
use crate::hover::Noted;
use crate::lam::Part;
use crate::wait::{On, Role, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, told};
}
}
}
}
}
};
